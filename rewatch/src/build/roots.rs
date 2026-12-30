//! What the root packages that built a package compile it to.
//!
//! The root's configuration says which files a package compiles to, so a
//! package that several projects use holds the outputs of each. The record has
//! a row for each root ([`Root`]), and a build writes only its own: what it may
//! remove is what no row gives any more (see `clean::remove_obsolete_outputs`
//! and `BUILD_RECORD.md`).

use super::packages::Package;
use super::state_db::PackageState;
use crate::config::{Config, PackageSpec, SourceMapCommand};
use crate::helpers::{self, StrippedVerbatimPath};
use ahash::AHashSet;
use std::collections::{BTreeMap, BTreeSet};
use std::path::{Component, Path, PathBuf};

/// The start of the keys of the former roots' rows; the layout follows. No path
/// has a tab in it, so no root is called that.
const FORMER: &str = "former\t";

/// Where the JavaScript of a source goes: next to it, or into a folder of the
/// package.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct OutputLayout {
    folder: Option<String>,
    suffix: String,
}

impl OutputLayout {
    pub fn of(root: &Config, spec: &PackageSpec) -> Self {
        Self {
            folder: (!spec.in_source).then(|| format!("lib/{}", spec.get_out_of_source_dir())),
            suffix: root.get_suffix(spec),
        }
    }

    /// The JavaScript file of `source`, a path relative to the package.
    pub fn output(&self, package_path: &Path, source: &Path) -> PathBuf {
        match &self.folder {
            None => helpers::get_source_file_from_rescript_file(
                &helpers::ocaml_absname(&package_path.join(source)),
                &self.suffix,
            ),
            Some(folder) => package_path
                .join(folder)
                .join(helpers::get_source_file_from_rescript_file(source, &self.suffix)),
        }
    }

    fn encode(&self) -> String {
        format!("{}\t{}", self.folder.as_deref().unwrap_or_default(), self.suffix)
    }

    /// `None` for a line no build wrote.
    fn decode(line: &str) -> Option<Self> {
        let (folder, suffix) = line.split_once('\t')?;
        suffix.starts_with('.').then(|| Self {
            folder: (!folder.is_empty()).then(|| folder.to_string()),
            suffix: suffix.to_string(),
        })
    }
}

/// The root of a build, as the packages record it. Made once for a build.
pub struct BuildRoot {
    /// The path of its configuration, with the real path of its folder: a
    /// project that is built through a link, or with its name in other case, is
    /// the same root. The file itself can be a link to one that several
    /// projects share, and each of them is a root.
    path: PathBuf,
    /// See [`Root::hash`].
    hash: String,
    /// Its output layouts, one a line.
    layouts: String,
}

/// A digest of the arguments that a root has all packages compiled with, but
/// for the warnings: two roots with the same outputs and other arguments write
/// other text to them. Cost: O(package specs).
fn arguments_digest(config: &Config, command: SourceMapCommand) -> String {
    let mut arguments: Vec<String> = Vec::new();
    for spec in config.get_package_specs() {
        arguments.push(spec.module.as_str().to_string());
        arguments.push(OutputLayout::of(config, &spec).encode());
    }
    arguments.extend(config.get_jsx_args());
    arguments.extend(config.get_jsx_module_args());
    arguments.extend(config.get_jsx_preserve_args());
    arguments.extend(config.get_experimental_features_args());
    arguments.extend(config.get_source_map_args(command));
    blake3::hash(arguments.join("\n").as_bytes()).to_hex()[..16].to_string()
}

impl BuildRoot {
    /// Cost: O(package specs), and one look for the real path of the folder.
    pub fn of(config: &Config, command: SourceMapCommand) -> Self {
        let layouts: Vec<String> = config
            .get_package_specs()
            .iter()
            .map(|spec| OutputLayout::of(config, spec).encode())
            .collect();
        Self {
            path: real_folder(&config.path),
            hash: config
                .content_hash
                .map(|hash| format!("{} {}", hash.to_hex(), arguments_digest(config, command)))
                .unwrap_or_default(),
            layouts: layouts.join("\n"),
        }
    }
}

/// `file` in the real path of its folder, or `file` itself without one.
fn real_folder(file: &Path) -> PathBuf {
    file.parent()
        .and_then(|folder| folder.canonicalize().ok())
        .map(StrippedVerbatimPath::to_stripped_verbatim_path)
        .zip(file.file_name())
        .map_or_else(|| file.to_path_buf(), |(folder, name)| folder.join(name))
}

/// What one root compiles the package to, as recorded.
#[derive(Debug, Default, Clone, PartialEq, Eq)]
pub struct Root {
    /// What it was at its last build: the hash of the text of its
    /// configuration, a space, and the digest of the arguments it gave
    /// ([`arguments_digest`]: a watch can have others than a build). Empty when
    /// its files may not be of that any more, and for former roots.
    pub hash: String,
    /// Its output layouts, one a line.
    pub layouts: String,
    /// The implementation files it compiled, relative to the package, one a line.
    pub sources: String,
    /// Which text of each module this root compiled last, when another root
    /// compiled in the package since: one module a line after its digest
    /// (`PackageState::texts`). `None` while the record is as this
    /// root left it.
    pub texts: Option<String>,
}

impl Root {
    /// Whether `root` writes other text to a file of this one. Which of the
    /// files it wrote is not recorded, so this root compiles them all again.
    /// Cost: O(layouts of both).
    fn is_overwritten_by(&self, root: &BuildRoot) -> bool {
        let arguments = |hash: &str| {
            hash.rsplit_once(' ')
                .map(|(_, arguments)| arguments.to_string())
        };
        !crate::helpers::wrong(63) && arguments(&self.hash) != arguments(&root.hash)
            && self
                .layouts
                .lines()
                .any(|layout| root.layouts.lines().any(|other| other == layout))
    }
}

/// The roots that built a package.
#[derive(Debug, Default, Clone, PartialEq, Eq)]
pub struct Roots {
    /// By the path of the root's configuration relative to the package. Roots
    /// that are gone share a row for each layout ([`FORMER`]).
    pub rows: BTreeMap<String, Root>,
    /// The extension of the files genType writes next to the sources.
    pub gentype: Option<String>,
}

impl Roots {
    /// Whether the last build of the package from `root` had the configuration
    /// `root` has now.
    pub fn configured_as(&self, package: &Package, root: &BuildRoot) -> bool {
        self.rows
            .get(&key(package, root))
            .is_some_and(|row| !row.hash.is_empty() && row.hash == root.hash)
    }

    /// The modules that another root compiled since `root` did, from a text
    /// that `root` has not compiled: all of them for a root that never built
    /// the package as it is configured now, or that was away and is a new one.
    /// Cost: nothing when `root` was the last to compile in the package, else
    /// O(modules of the package).
    pub fn compiled_elsewhere<'a>(
        &self,
        package: &Package,
        root: &BuildRoot,
        record: &'a PackageState,
    ) -> AHashSet<&'a String> {
        if !self.configured_as(package, root) {
            // The JavaScript of a prebuilt package does not come from a build.
            return if package.prebuilt {
                AHashSet::new()
            } else {
                record.modules.keys().collect()
            };
        }
        let Some(texts) = self.rows[&key(package, root)].texts.as_ref() else {
            return AHashSet::new();
        };
        let texts: AHashSet<&str> = texts.lines().collect();
        record
            .texts()
            .filter(|(_, text)| !texts.contains(text.as_str()))
            .map(|(module, _)| module)
            .collect()
    }

    /// Note that the last build compiled in the package from `root`: the root
    /// whose compiles `record` holds, as it was before that build, keeps which
    /// texts they were of.
    pub fn taken_over(&mut self, package: &Package, root: &BuildRoot, record: &PackageState) {
        let own = key(package, root);
        for (key, row) in &mut self.rows {
            if *key == own {
                row.texts = None;
            } else if !row.hash.is_empty() && row.is_overwritten_by(root) {
                row.hash.clear();
                row.texts = None;
            } else if !row.hash.is_empty() && row.texts.is_none() {
                let texts: Vec<String> = record.texts().map(|(_, text)| text).collect();
                row.texts = Some(texts.join("\n"));
            }
        }
    }

    /// The files of `modules` may not be of the text that a root compiled last.
    /// `root` has compiled them now, and the next build of each other root does.
    /// `record` is the one before this build. Cost: O(roots * modules of the
    /// package), after a build that did not end only.
    pub fn not_compiled(
        &mut self,
        package: &Package,
        root: &BuildRoot,
        record: &PackageState,
        modules: &AHashSet<String>,
    ) {
        let own = key(package, root);
        for (key, row) in &mut self.rows {
            if *key == own || row.hash.is_empty() {
                continue;
            }
            let texts = row.texts.take().unwrap_or_else(|| {
                let texts: Vec<String> = record.texts().map(|(_, text)| text).collect();
                texts.join("\n")
            });
            let kept: Vec<&str> = texts
                .lines()
                .filter(|line| {
                    line.split_once(' ')
                        .is_none_or(|(_, module)| !modules.contains(module))
                })
                .collect();
            row.texts = Some(kept.join("\n"));
        }
    }

    /// The rows for a package whose record is cleaned: the files are still
    /// there, and every root compiles again.
    pub fn without_hashes(mut self) -> Self {
        for row in self.rows.values_mut() {
            row.hash.clear();
            row.texts = None;
        }
        self
    }

    /// The rows without the sources that are gone from the disk. Those in
    /// `sources`, which are built now, are not looked up.
    /// Cost: O(rows); for a row with other sources than `sources` O(its sources),
    /// and one lookup on disk for each that `sources` lacks.
    pub fn without_gone_sources(&self, package: &Package, sources: &[&Path]) -> Self {
        let text = lines(sources);
        let mut present: Option<AHashSet<&str>> = None;
        let mut rows = BTreeMap::new();
        for (key, row) in &self.rows {
            let mut row = row.clone();
            if row.sources != text {
                let present = present.get_or_insert_with(|| text.lines().collect());
                let kept: Vec<&str> = row
                    .sources
                    .lines()
                    .filter(|source| present.contains(source) || package.path.join(source).exists())
                    .collect();
                row.sources = kept.join("\n");
            }
            if !(key.starts_with(FORMER) && row.sources.is_empty()) {
                rows.insert(key.clone(), row);
            }
        }
        Self {
            rows,
            gentype: self.gentype.clone(),
        }
    }

    /// The rows of the other roots.
    pub fn without(&self, package: &Package, root: &BuildRoot) -> Self {
        let mut roots = self.clone();
        roots.rows.remove(&key(package, root));
        roots
    }

    /// The row of `root` with the layouts it had at its last build and has no
    /// more; no row when there are none. Cost: O(layouts).
    pub fn earlier_layouts(&self, package: &Package, root: &BuildRoot) -> Self {
        let mut earlier = Self::default();
        let key = key(package, root);
        if let Some(row) = self.rows.get(&key) {
            let layouts: Vec<&str> = row
                .layouts
                .lines()
                .filter(|layout| root.layouts.lines().all(|current| current != *layout))
                .collect();
            if !layouts.is_empty() {
                let row = Root {
                    layouts: layouts.join("\n"),
                    sources: row.sources.clone(),
                    ..Root::default()
                };
                earlier.rows.insert(key, row);
            }
        }
        earlier
    }

    /// The rows after a build of `sources` from `root`.
    /// Cost: that of [`Self::without_gone_sources`], and one lookup on disk for
    /// each other root.
    pub fn after_build(&self, package: &Package, root: &BuildRoot, sources: &[&Path]) -> Self {
        let mut roots = self.without_gone_sources(package, sources);
        let own = key(package, root);
        let gone: Vec<String> = roots
            .rows
            .keys()
            .filter(|key| **key != own && !key.starts_with(FORMER) && is_gone(package, key))
            .cloned()
            .collect();
        for key in gone {
            if let Some(row) = roots.rows.remove(&key) {
                roots.add_former(&row);
            }
        }
        let row = roots.rows.entry(own).or_default();
        row.hash.clone_from(&root.hash);
        row.layouts.clone_from(&root.layouts);
        row.sources = lines(sources);
        roots.gentype = package.config.gentype_config.as_ref().map(|gentype| {
            let extension = gentype.generated_file_extension.as_deref();
            extension.unwrap_or(".gen.tsx").to_string()
        });
        roots
    }

    /// Each layout keeps the sources that were compiled to it, so that no file
    /// is taken for an output that never was one.
    fn add_former(&mut self, gone: &Root) {
        if gone.sources.is_empty() {
            return;
        }
        for layout in gone.layouts.lines() {
            let row = self.rows.entry(format!("{FORMER}{layout}")).or_default();
            row.layouts = layout.to_string();
            if row.sources != gone.sources {
                let sources: BTreeSet<&str> = row.sources.lines().chain(gone.sources.lines()).collect();
                row.sources = sources.into_iter().collect::<Vec<_>>().join("\n");
            }
        }
    }

    /// The files the package holds for these roots, relative to the package:
    /// the JavaScript of every layout and, with genType on, the generated
    /// TypeScript.
    pub fn outputs(&self, package: &Package) -> AHashSet<PathBuf> {
        let mut outputs = AHashSet::new();
        for row in self.rows.values() {
            let layouts: Vec<OutputLayout> = row.layouts.lines().filter_map(OutputLayout::decode).collect();
            for source in row.sources.lines().map(Path::new) {
                for layout in &layouts {
                    if let Ok(output) = layout.output(&package.path, source).strip_prefix(&package.path) {
                        outputs.insert(output.to_path_buf());
                    }
                }
                if let (Some(extension), Some(stem)) = (&self.gentype, source.file_stem()) {
                    outputs.insert(source.with_file_name(format!("{}{extension}", stem.to_string_lossy())));
                }
            }
        }
        outputs
    }
}

/// The implementation files among `sources`.
pub fn implementations<'a>(sources: impl IntoIterator<Item = &'a PathBuf>) -> Vec<&'a Path> {
    sources
        .into_iter()
        .map(PathBuf::as_path)
        .filter(|source| {
            source
                .extension()
                .and_then(|extension| extension.to_str())
                .is_some_and(helpers::is_implementation_file)
        })
        .collect()
}

fn lines(sources: &[&Path]) -> String {
    let sources: Vec<_> = sources.iter().map(|source| source.to_string_lossy()).collect();
    sources.join("\n")
}

/// The path of `root`'s configuration relative to the package, or as it is when
/// the two have no folder in common (another drive).
fn key(package: &Package, root: &BuildRoot) -> String {
    let from: Vec<Component> = package.path.components().collect();
    let to: Vec<Component> = root.path.components().collect();
    let common = from.iter().zip(&to).take_while(|(a, b)| a == b).count();
    let relative: PathBuf = if common == 0 {
        root.path.clone()
    } else {
        std::iter::repeat_n(Component::ParentDir, from.len() - common)
            .chain(to[common..].iter().copied())
            .collect()
    };
    relative.to_string_lossy().into_owned()
}

/// Whether there is nothing at the path of a root's configuration. A file that
/// cannot be read and a broken link are something.
fn is_gone(package: &Package, key: &str) -> bool {
    std::fs::symlink_metadata(helpers::ocaml_absname(&package.path.join(key)))
        .is_err_and(|error| error.kind() == std::io::ErrorKind::NotFound)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::build::packages::Namespace;
    use std::fs;
    use tempfile::TempDir;

    /// A temporary folder with its real path, which a package has too.
    fn folder() -> (TempDir, PathBuf) {
        let temp = TempDir::new().unwrap();
        let path = temp.path().canonicalize().unwrap().to_stripped_verbatim_path();
        (temp, path)
    }

    fn config(folder: &Path, text: &str) -> Config {
        fs::create_dir_all(folder).unwrap();
        fs::write(folder.join("rescript.json"), text).unwrap();
        Config::new(&folder.join("rescript.json")).unwrap()
    }

    fn package(folder: &Path, more: &str) -> Package {
        Package {
            prebuilt: false,
            check_only: false,
            import_name: "p".to_string(),
            name: "p".to_string(),
            config: config(folder, &format!(r#"{{"name": "p"{more}}}"#)),
            source_folders: AHashSet::new(),
            source_files: None,
            namespace: Namespace::NoNamespace,
            modules: None,
            path: folder.to_path_buf(),
            dirs: None,
            gentype_dirs: None,
            gentype_outputs: None,
            is_local_dep: true,
            is_root: false,
        }
    }

    fn root(folder: &Path, module: &str, in_source: bool, suffix: &str) -> BuildRoot {
        root_with(folder, module, in_source, suffix, "")
    }

    fn root_with(
        folder: &Path,
        module: &str,
        in_source: bool,
        suffix: &str,
        more: &str,
    ) -> BuildRoot {
        let text = format!(
            r#"{{"name": "r", "suffix": "{suffix}",
                "package-specs": {{"module": "{module}", "in-source": {in_source}}}{more}}}"#
        );
        BuildRoot::of(&config(folder, &text), SourceMapCommand::Build)
    }

    fn source(package: &Package, name: &str) -> PathBuf {
        let path = PathBuf::from("src").join(name);
        fs::create_dir_all(package.path.join("src")).unwrap();
        fs::write(package.path.join(&path), "").unwrap();
        path
    }

    fn outputs(roots: &Roots, package: &Package) -> Vec<String> {
        let mut outputs: Vec<String> = roots
            .outputs(package)
            .iter()
            .map(|path| path.to_string_lossy().replace('\\', "/"))
            .collect();
        outputs.sort();
        outputs
    }

    #[test]
    fn a_root_replaces_its_own_outputs_only() {
        let (_temp, dir) = folder();
        let p = package(&dir.join("p"), "");
        let (a, b) = (source(&p, "A.res"), source(&p, "B.res"));
        let first = dir.join("first");
        let second = root(&dir.join("second"), "commonjs", false, ".cjs");
        let roots = Roots::default()
            .after_build(&p, &root(&first, "esmodule", true, ".mjs"), &[&a])
            .after_build(&p, &second, &[&a, &b]);
        assert_eq!(
            outputs(&roots, &p),
            ["lib/js/src/A.cjs", "lib/js/src/B.cjs", "src/A.mjs"]
        );
        assert!(roots.configured_as(&p, &second));
        assert!(!roots.clone().without_hashes().configured_as(&p, &second));

        let changed = root(&first, "esmodule", true, ".js");
        assert!(!roots.configured_as(&p, &changed));
        let roots = roots.after_build(&p, &changed, &[&a]);
        assert_eq!(
            outputs(&roots, &p),
            ["lib/js/src/A.cjs", "lib/js/src/B.cjs", "src/A.js"]
        );

        // `B` is no source of `first`, but it is there.
        let same = roots.without_gone_sources(&p, &[&a]);
        assert_eq!(same, roots);
        fs::remove_file(p.path.join(&b)).unwrap();
        let roots = roots.after_build(&p, &changed, &[&a]);
        assert_eq!(outputs(&roots, &p), ["lib/js/src/A.cjs", "src/A.js"]);
    }

    #[test]
    fn gentype_is_of_the_package() {
        let (_temp, dir) = folder();
        let p = package(&dir.join("p"), r#", "gentypeconfig": {}"#);
        let a = source(&p, "A.res");
        let first = root(&dir.join("first"), "esmodule", true, ".mjs");
        let second = root(&dir.join("second"), "commonjs", true, ".cjs");
        let roots = Roots::default()
            .after_build(&p, &first, &[&a])
            .after_build(&p, &second, &[&a]);
        assert_eq!(outputs(&roots, &p), ["src/A.cjs", "src/A.gen.tsx", "src/A.mjs"]);
        let without = package(&p.path, "");
        let roots = roots.after_build(&without, &first, &[&a]);
        assert_eq!(outputs(&roots, &p), ["src/A.cjs", "src/A.mjs"]);
    }

    #[test]
    fn a_root_that_is_gone_leaves_its_files_and_not_its_name() {
        let (_temp, dir) = folder();
        let p = package(&dir.join("p"), "");
        let (a, b) = (source(&p, "A.res"), source(&p, "B.res"));
        let living = root(&dir.join("living"), "commonjs", true, ".cjs");
        let mut roots = Roots::default();
        for n in 0..1000 {
            let folder = dir.join(format!("gone{n}"));
            let gone = if n % 2 == 0 {
                root(&folder, "esmodule", true, ".mjs")
            } else {
                root(&folder, "esmodule", false, ".js")
            };
            let sources: &[&Path] = if n % 2 == 0 { &[&a, &b] } else { &[&a] };
            roots = roots.after_build(&p, &gone, sources);
            fs::remove_file(folder.join("rescript.json")).unwrap();
            fs::remove_dir(&folder).unwrap();
        }
        let roots = roots.after_build(&p, &living, &[&a]);
        assert_eq!(roots.rows.len(), 3, "{:?}", roots.rows.keys());
        // No file that never was an output: nothing compiled `B` to `lib/es6`.
        assert_eq!(
            outputs(&roots, &p),
            ["lib/es6/src/A.js", "src/A.cjs", "src/A.mjs", "src/B.mjs"]
        );
        fs::remove_file(p.path.join(&b)).unwrap();
        let roots = roots.after_build(&p, &living, &[&a]);
        assert_eq!(
            outputs(&roots, &p),
            ["lib/es6/src/A.js", "src/A.cjs", "src/A.mjs"]
        );
        fs::remove_file(p.path.join(&a)).unwrap();
        let roots = roots.after_build(&p, &living, &[]);
        assert_eq!(roots.rows.len(), 1, "{:?}", roots.rows.keys());
    }

    /// Two roots with one layout go away, the second with fewer sources: the
    /// files of both are known.
    #[test]
    fn former_roots_of_one_layout_keep_the_sources_of_both() {
        let (_temp, dir) = folder();
        let p = package(&dir.join("p"), "");
        let (a, b) = (source(&p, "A.res"), source(&p, "B.res"));
        let mut roots = Roots::default();
        for (name, sources) in [
            ("first", vec![a.as_path(), &b]),
            ("second", vec![a.as_path()]),
        ] {
            let gone = dir.join(name);
            roots = roots.after_build(&p, &root(&gone, "esmodule", true, ".mjs"), &sources);
            fs::remove_file(gone.join("rescript.json")).unwrap();
            let living = root(&dir.join("third"), "commonjs", true, ".cjs");
            roots = roots.after_build(&p, &living, &[&a]);
        }
        assert_eq!(outputs(&roots, &p), ["src/A.cjs", "src/A.mjs", "src/B.mjs"]);
    }

    /// Two roots with the same files and other arguments: when one compiled,
    /// the files are its own. With other files, or with the same arguments,
    /// each keeps what it knows.
    #[test]
    fn a_root_that_writes_other_text_to_the_same_files_makes_the_other_compile() {
        let (_temp, dir) = folder();
        let p = package(&dir.join("p"), "");
        let a = source(&p, "A.res");
        let first = root(&dir.join("first"), "esmodule", true, ".js");
        let others = [
            (root(&dir.join("same"), "esmodule", true, ".js"), true),
            (root(&dir.join("format"), "commonjs", true, ".js"), false),
            (
                root_with(
                    &dir.join("jsx"),
                    "esmodule",
                    true,
                    ".js",
                    r#", "jsx": {"version": 4, "preserve": true}"#,
                ),
                false,
            ),
            (
                root_with(
                    &dir.join("maps"),
                    "esmodule",
                    true,
                    ".js",
                    r#", "sourceMap": {"enabled": "always", "mode": "linked"}"#,
                ),
                false,
            ),
            (root(&dir.join("files"), "commonjs", true, ".cjs"), true),
        ];
        let record = PackageState::default();
        for (index, (other, kept)) in others.iter().enumerate() {
            let mut roots =
                Roots::default()
                    .after_build(&p, &first, &[&a])
                    .after_build(&p, other, &[&a]);
            roots.taken_over(&p, other, &record);
            assert_eq!(roots.configured_as(&p, &first), *kept, "root {index}");
            assert!(roots.configured_as(&p, other), "root {index}");
        }
    }

    /// A watch can have source maps that a build does not.
    #[test]
    fn the_arguments_are_those_of_the_command() {
        let (_temp, dir) = folder();
        let p = package(&dir.join("p"), "");
        let a = source(&p, "A.res");
        let text = r#"{"name": "r", "sourceMap": {"enabled": "dev", "mode": "linked"}}"#;
        let config = config(&dir.join("r"), text);
        let build = BuildRoot::of(&config, SourceMapCommand::Build);
        let watch = BuildRoot::of(&config, SourceMapCommand::Watch);
        let roots = Roots::default().after_build(&p, &build, &[&a]);
        assert!(roots.configured_as(&p, &build));
        assert!(!roots.configured_as(&p, &watch));
    }

    #[test]
    fn a_configuration_that_cannot_be_read_is_not_gone() {
        let (_temp, dir) = folder();
        let p = package(&dir.join("p"), "");
        let a = source(&p, "A.res");
        let folder = dir.join("broken");
        let broken = root(&folder, "esmodule", true, ".mjs");
        let living = root(&dir.join("living"), "commonjs", true, ".cjs");
        let before = Roots::default()
            .after_build(&p, &broken, &[&a])
            .after_build(&p, &living, &[&a]);
        fs::write(folder.join("rescript.json"), "{").unwrap();
        assert_eq!(before.after_build(&p, &living, &[&a]), before);
        #[cfg(unix)]
        {
            fs::remove_file(folder.join("rescript.json")).unwrap();
            std::os::unix::fs::symlink("nowhere", folder.join("rescript.json")).unwrap();
            assert_eq!(before.after_build(&p, &living, &[&a]), before);
        }
    }

    #[test]
    fn a_project_that_is_moved_is_the_same_root() {
        let (_temp, dir) = folder();
        let built = |folder: &str| {
            let p = package(&dir.join(folder).join("node_modules/p"), "");
            let a = source(&p, "A.res");
            let root = root(&dir.join(folder), "esmodule", true, ".mjs");
            let roots = Roots::default().after_build(&p, &root, &[&a]);
            (roots, p, root)
        };
        let (roots, ..) = built("here");
        let (moved, p, root) = built("there");
        assert_eq!(roots, moved);
        assert!(roots.configured_as(&p, &root));
        assert_eq!(
            roots.rows.keys().next().unwrap().replace('\\', "/"),
            "../../rescript.json"
        );
    }

    #[cfg(unix)]
    #[test]
    fn a_root_behind_a_link_is_the_root_itself() {
        use std::os::unix::fs::symlink;
        let (_temp, dir) = folder();
        let p = package(&dir.join("p"), "");
        let a = source(&p, "A.res");
        let first = root(&dir.join("first"), "esmodule", true, ".mjs");
        symlink(dir.join("first"), dir.join("link")).unwrap();
        let linked = BuildRoot::of(
            &Config::new(&dir.join("link/rescript.json")).unwrap(),
            SourceMapCommand::Build,
        );
        let roots = Roots::default().after_build(&p, &first, &[&a]);
        assert!(roots.configured_as(&p, &linked));
        assert_eq!(roots.after_build(&p, &linked, &[&a]), roots);

        // Two roots with one configuration file between them are two.
        fs::create_dir(dir.join("second")).unwrap();
        symlink(
            dir.join("first/rescript.json"),
            dir.join("second/rescript.json"),
        )
        .unwrap();
        let second = BuildRoot::of(
            &Config::new(&dir.join("second/rescript.json")).unwrap(),
            SourceMapCommand::Build,
        );
        assert_eq!(roots.after_build(&p, &second, &[&a]).rows.len(), 2);
    }
}
