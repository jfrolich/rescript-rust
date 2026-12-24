"""Check actual directory entries, including on case-insensitive filesystems."""

import json
import os
from pathlib import Path
import subprocess
import tempfile
import unittest

ROOT = Path(__file__).resolve().parent.parent


class PackageOutputFilenames(unittest.TestCase):
    def test_package_filenames_match_native_in_normal_and_dump_modes(self):
        compilers = [Path(os.environ.get("OCAML_BSC", ROOT / "_build/install/default/bin/bsc")),
                     Path(os.environ.get("RUST_BSC", ROOT / "rewatch/target/release/bsc"))]
        for stem in ("lower_case", "mixedCase", "UpperCase"):
            for dump in (False, True):
                with self.subTest(stem=stem, dump=dump), tempfile.TemporaryDirectory() as tmp:
                    root = Path(tmp)
                    for index, compiler in enumerate(compilers):
                        directory = root / str(index)
                        directory.mkdir()
                        source = directory / f"{stem}.res"
                        source.write_text("let value = 1\n")
                        output = directory / "output"
                        output.mkdir()
                        args = [str(compiler), "-nopervasives", "-bs-project-root", str(directory),
                                "-bs-package-name", "filename-test",
                                "-bs-package-output", "esmodule:output:.mjs"]
                        if dump:
                            args.append("-dlambda-sexp")
                        args.append(str(source))
                        env = dict(os.environ, RESCRIPT_RUNTIME=str(ROOT / "packages/@rescript/runtime"))
                        result = subprocess.run(args, cwd=directory, env=env,
                                                capture_output=True, text=True, timeout=10)
                        self.assertEqual(result.returncode, 0, result.stderr)
                        self.assertEqual(sorted(p.name for p in output.iterdir()), [f"{stem}.mjs"])
                    self.assertEqual((root / "0/output" / f"{stem}.mjs").read_bytes(),
                                     (root / "1/output" / f"{stem}.mjs").read_bytes())

    def test_a_linked_or_hidden_source_map_is_a_file_beside_the_output(self):
        compilers = [Path(os.environ.get("OCAML_BSC", ROOT / "_build/install/default/bin/bsc")),
                     Path(os.environ.get("RUST_BSC", ROOT / "rewatch/target/release/bsc"))]
        env = dict(os.environ, RESCRIPT_RUNTIME=str(ROOT / "packages/@rescript/runtime"))
        for compiler in compilers:
            tmp = tempfile.TemporaryDirectory()
            self.addCleanup(tmp.cleanup)
            directory = Path(tmp.name)
            (directory / "output").mkdir()
            # In this order: `inline` removes the file `hidden` left.
            for mode, written in (("linked", True), ("hidden", True), ("inline", False)):
                with self.subTest(compiler=compiler, mode=mode):
                    (directory / "A.res").write_text("let f = x => x\n")
                    subprocess.run([str(compiler), "-nopervasives", "-bs-project-root", str(directory),
                                    "-bs-package-name", "map-test", "-bs-source-map", mode,
                                    "-bs-package-output", "esmodule:output:.mjs", "A.res"],
                                   cwd=directory, env=env, check=True, capture_output=True, timeout=10)
                    source_map = directory / "output/A.mjs.map"
                    self.assertEqual(source_map.exists(), written)
                    if written:
                        self.assertEqual(json.loads(source_map.read_text())["sources"], ["../A.res"])


if __name__ == "__main__":
    unittest.main()
