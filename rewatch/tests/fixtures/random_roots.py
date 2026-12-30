#!/usr/bin/env python3
"""Random edits of one package between the builds of several projects.

usage: random_roots.py EXECUTABLE FOLDER SEED...

Three projects compile the package `shared` to files of their own. After every
build of a project:
- it succeeds or fails, and has the files, like a build in a fresh copy;
- the files of the other projects are as their last build left them;
- each file belongs to a source that is there and to a project;
- a second build compiles nothing.
A seed gives the same steps each time. Nothing depends on the clock.
"""

import json
import os
import random
import re
import subprocess
import sys

LAYOUTS = [
    ("esmodule", ".mjs"),
    ("commonjs", ".cjs"),
    ("commonjs", ".js"),
    ("esmodule", ".res.mjs"),
    ("commonjs", ".res.js"),
]
SYNTAX_ERROR, TYPE_ERROR = "let = (\n", 'let wrong: int = "no"\n'


def write(path, text):
    os.makedirs(os.path.dirname(path), exist_ok=True)
    with open(path, "w") as file:
        file.write(text)


def read(path):
    with open(path) as file:
        return file.read()


class Failure(Exception):
    pass


class Module:
    def __init__(self, folder, imports):
        self.folder = folder
        self.imports = imports
        self.value = 1
        self.is_string = False
        self.has_interface = False
        self.exports_more = False
        self.error = ""

    def implementation(self):
        lines = [f"let use{i} = {name}.value" for i, name in enumerate(self.imports)]
        value = f'"text {self.value}"' if self.is_string else self.value
        return "\n".join(lines + [f"let value = {value}", "let more = 7", self.error])

    def interface(self):
        text = f"let value: {'string' if self.is_string else 'int'}\n"
        return text + ("let more: int\n" if self.exports_more else "")


class Project:
    def __init__(self, layout):
        self.layout = layout
        self.spaces = 0
        self.away = False
        # The layouts whose files may be there, and what the last build left.
        self.written = set()
        self.files = {}


class World:
    def __init__(self, folder, seed):
        self.folder = folder
        self.random = random.Random(seed)
        self.modules = {}
        self.next_module = 0
        self.package_spaces = 0
        self.history = []
        self.former = set()
        layouts = self.random.sample(LAYOUTS, 3)
        self.projects = {f"r{i}": Project(layout) for i, layout in enumerate(layouts)}
        for _ in range(4):
            self.add_module()
        self.on_disk = {}

    def add_module(self):
        earlier = sorted(self.modules)
        imports = self.random.sample(earlier, min(len(earlier), self.random.randint(0, 2)))
        folder = self.random.choice(["src", "src/deep"])
        self.modules[f"M{self.next_module}"] = Module(folder, imports)
        self.next_module += 1

    def sources(self):
        """The files a person writes, by path."""
        shared = {"name": "shared", "sources": {"dir": "src", "subdirs": True}}
        files = {
            "shared/rescript.json": json.dumps(shared) + " " * self.package_spaces,
            "shared/src/README": "",
        }
        for name, module in self.modules.items():
            path = f"shared/{module.folder}/{name}.res"
            files[path] = module.implementation()
            if module.has_interface:
                files[path + "i"] = module.interface()
        used = sorted(self.modules)[:3]
        for name, project in self.projects.items():
            if project.away:
                continue
            module, suffix = project.layout
            config = {
                "name": name,
                "sources": "src",
                "dependencies": ["shared"],
                "package-specs": {"module": module, "in-source": True},
                "suffix": suffix,
            }
            files[f"{name}/rescript.json"] = json.dumps(config) + " " * project.spaces
            files[f"{name}/src/{name.upper()}.res"] = "".join(
                f"let use{i} = {used_module}.value\n" for i, used_module in enumerate(used)
            )
        return files

    def save(self, folder, before):
        """Write the sources that differ from `before`, and only those."""
        files = self.sources()
        for path in before:
            if path not in files and os.path.exists(f"{folder}/{path}"):
                os.remove(f"{folder}/{path}")
        for path, text in files.items():
            if before.get(path) != text:
                write(f"{folder}/{path}", text)
        for name, project in self.projects.items():
            link = f"{folder}/{name}/node_modules/shared"
            if not project.away and not os.path.islink(link):
                os.makedirs(os.path.dirname(link), exist_ok=True)
                os.symlink("../../shared", link)
        return files

    def change(self):
        r = self.random
        kind = r.choice(
            ["value", "value", "type", "type", "import", "add", "delete", "move", "syntax error"]
            + ["type error", "repair", "repair", "interface", "interface", "exports"]
            + ["package configuration", "configuration", "layout", "layout", "away", "back"]
        )
        name = r.choice(sorted(self.modules))
        module = self.modules[name]
        project_name = r.choice(sorted(self.projects))
        project = self.projects[project_name]
        what = name
        if kind == "value":
            module.value += 1
        elif kind == "type":
            module.is_string = not module.is_string
        elif kind == "import":
            earlier = [other for other in sorted(self.modules) if int(other[1:]) < int(name[1:])]
            module.imports = r.sample(earlier, min(len(earlier), r.randint(0, 2)))
        elif kind == "add":
            self.add_module()
        elif kind == "delete" and len(self.modules) > 3:
            del self.modules[name]
            for other in self.modules.values():
                other.imports = [imported for imported in other.imports if imported != name]
        elif kind == "move":
            module.folder = "src/deep" if module.folder == "src" else "src"
        elif kind == "syntax error":
            module.error = SYNTAX_ERROR
        elif kind == "type error":
            module.error = TYPE_ERROR
        elif kind == "repair":
            for other in self.modules.values():
                other.error = ""
        elif kind == "interface":
            module.has_interface = not module.has_interface
        elif kind == "exports":
            module.exports_more = not module.exports_more
        elif kind == "package configuration":
            self.package_spaces += 1
            what = ""
        elif kind == "configuration" and not project.away:
            project.spaces += 1
            what = project_name
        elif kind == "layout" and not project.away:
            free = [
                layout
                for layout in LAYOUTS
                if layout not in self.former
                and not any(layout == p.layout or layout in p.written for p in self.projects.values())
            ]
            if not free:
                return
            project.layout = r.choice(free)
            what = f"{project_name} {project.layout[1]}"
        elif kind == "away" and not any(p.away for p in self.projects.values()):
            os.rename(f"{self.folder}/{project_name}", f"{self.folder}/away-{project_name}")
            project.away = True
            self.on_disk = {
                path: text
                for path, text in self.on_disk.items()
                if not path.startswith(project_name + "/")
            }
            what = project_name
        elif kind == "back" and any(p.away for p in self.projects.values()):
            what = next(n for n, p in sorted(self.projects.items()) if p.away)
            os.rename(f"{self.folder}/away-{what}", f"{self.folder}/{what}")
            self.projects[what].away = False
        else:
            return
        self.history.append(f"{kind} {what}")

    def outputs(self, folder, suffix=None):
        """The JavaScript of the package, and that of `suffix` only."""
        found = {}
        for parent, folders, names in os.walk(f"{folder}/shared/src"):
            for name in names:
                path = os.path.relpath(f"{parent}/{name}", folder)
                stem, dot, extension = name.partition(".")
                if extension.endswith("js") and suffix in (None, dot + extension):
                    found[path] = read(f"{folder}/{path}")
        return found

    def is_source_there(self, output):
        stem = output.split(".")[0]
        return stem in {f"shared/{m.folder}/{name}" for name, m in self.modules.items()}

    def step(self, executable, number):
        for _ in range(self.random.randint(1, 3) if number else 0):
            self.change()
        self.on_disk = self.save(self.folder, self.on_disk)
        name = self.random.choice([n for n, p in sorted(self.projects.items()) if not p.away])
        project = self.projects[name]
        suffix = project.layout[1]
        self.history.append(f"BUILD {name}")
        fresh = f"{self.folder}/fresh{number}"
        self.save(fresh, {})
        expected_code, _, fresh_output = build(executable, f"{fresh}/{name}")
        code, _, output = build(executable, f"{self.folder}/{name}")
        if code != expected_code:
            raise Failure(f"exit code {code}, in a fresh copy {expected_code}\n{output}\n{fresh_output}")

        # A build that stops at a syntax error is not recorded: files that have
        # no source any more can stay until one is.
        stopped = any(module.error == SYNTAX_ERROR for module in self.modules.values())
        if stopped:
            project.written.add(project.layout)
        else:
            for other in self.projects.values():
                if other.away:
                    self.former |= other.written
                    other.written = set()
            project.written = {project.layout}
        there = self.outputs(self.folder)
        if code == 0:
            expected = self.outputs(fresh, suffix)
            project.files = {path: there.get(path) for path in expected}
            for path, text in expected.items():
                if there.get(path) != text:
                    raise Failure(f"{path} is not that of a fresh copy:\n{there.get(path)}\n--\n{text}")
            main = f"{name}/src/{name.upper()}{suffix}"
            if read(f"{self.folder}/{main}") != read(f"{fresh}/{main}"):
                raise Failure(f"{main} is not that of a fresh copy")
        else:
            project.files = {}
        for other_name, other in self.projects.items():
            for path, text in other.files.items():
                if self.is_source_there(path) and there.get(path) != text:
                    raise Failure(f"{path} of {other_name} is not as its last build left it")
            other.files = {p: t for p, t in other.files.items() if self.is_source_there(p)}
        suffixes = {s for p in self.projects.values() for _, s in p.written} | {
            s for _, s in self.former
        }
        for path in there if not stopped else ():
            if not self.is_source_there(path) or path[path.index(".") :] not in suffixes:
                raise Failure(f"{path} belongs to nothing")
        if code == 0:
            _, compiled, output = build(executable, f"{self.folder}/{name}")
            if compiled != "0":
                raise Failure(f"a second build compiles {compiled} modules\n{output}")


def build(executable, folder):
    result = subprocess.run(
        [executable, "build"], cwd=folder, capture_output=True, text=True, timeout=60
    )
    output = result.stdout + result.stderr
    if "panicked" in output or result.returncode < 0:
        raise Failure("the build crashed\n" + output)
    return result.returncode, (re.findall(r"Compiled (\d+)", output) or ["0"])[-1], output


def main():
    executable, folder, seeds = os.path.abspath(sys.argv[1]), sys.argv[2], sys.argv[3:]
    failed = 0
    for seed in seeds:
        world = World(f"{folder}/{seed}", int(seed))
        try:
            for number in range(12):
                world.step(executable, number)
        except Failure as failure:
            failed += 1
            print(f"seed {seed}: {failure}\nafter: {'; '.join(world.history)}")
    print(f"{len(seeds)} sequences, {failed} failed")
    sys.exit(1 if failed else 0)


main()
