// Port of compiler/gentype/ModuleResolver.ml:1-201.

use std::collections::BTreeMap;
use std::fs;
use std::path::Path;
use std::sync::OnceLock;

use crate::gentype::paths::concat;

type ModuleNameMap = BTreeMap<crate::gentype::module_name::T, String>;

/// The compiled modules of one of the package's dependencies.
pub struct Dependency {
    /// The package's name, as an import writes it.
    pub package: String,
    /// Its modules in the order of their names, and its namespace.
    pub modules: Vec<DependencyModule>,
}

/// One compiled module of a dependency.
pub struct DependencyModule {
    /// The base name of its compiled files: `shape`, or `shape-Ns` in a
    /// package with the namespace `Ns`. A namespace itself is `Ns`.
    pub compiled_name: String,
    /// The directory of its source, relative to the package's root.
    pub dir: String,
}

/// Lists the dependencies of the package, in the order its configuration
/// names them. The build that compiles them answers; it is asked once, when
/// the first import has to be resolved.
pub type ListDependencies = Box<dyn Fn() -> Vec<Dependency> + Send + Sync>;

/// The directory of each module of `dependencies`, as an import writes it.
///
/// OCaml reads the names of the `.cmt` files in each dependency's
/// `lib/rescript` and the source each `.ast` there records
/// (compiler/gentype/module_resolver.ml `dependency_module_dirs`). A build in
/// process writes neither, and knows both. As there, a name ends at its first
/// dot (`Shape.test` is `Shape`) and the first dependency with a module of a
/// name has it. Which file a name with several has depends in OCaml on the
/// order of the directory; here the one without a dot comes first.
///
/// Cost: one map entry a module, once for a package with GenType.
fn dependencies_to_map(dependencies: Vec<Dependency>) -> ModuleNameMap {
    let mut map = ModuleNameMap::new();
    for Dependency { package, modules } in dependencies {
        let (dotted, plain): (Vec<_>, Vec<_>) = modules
            .into_iter()
            .partition(|module| module.compiled_name.contains('.'));
        for DependencyModule { compiled_name, dir } in plain.into_iter().chain(dotted) {
            let name = chop_extensions(&compiled_name);
            map.entry(crate::gentype::module_name::from_string_unsafe(&name))
                .or_insert_with(|| concat(&package, &dir));
        }
    }
    map
}

/// `fname` up to its first dot that does not start it.
fn chop_extensions(fname: &str) -> String {
    let mut current = fname.to_string();
    while let Some(idx) = current.rfind('.') {
        if idx == 0 {
            break;
        }
        current.truncate(idx);
    }
    current
}

/// The module map of the project's source directories: each module name, from
/// a file with one of `extensions` that `exclude_file` does not reject, mapped
/// to its directory.
pub fn sourcedirs_to_map(
    config: &crate::gentype::config::T,
    extensions: &[String],
    exclude_file: &impl Fn(&str) -> bool,
) -> ModuleNameMap {
    // Mirrors compiler/gentype/module_resolver.ml `sourcedirs_to_map`.
    fn add_dir(
        dir_on_disk: &str,
        dir_emitted: &str,
        filter: &impl Fn(&str) -> bool,
        map: &mut ModuleNameMap,
    ) {
        if let Ok(entries) = fs::read_dir(dir_on_disk) {
            for entry in entries.flatten() {
                let fname = entry.file_name().to_string_lossy().to_string();
                if filter(&fname) {
                    map.insert(
                        crate::gentype::module_name::from_string_unsafe(&chop_extensions(&fname)),
                        dir_emitted.to_string(),
                    );
                }
            }
        }
    }

    let mut file_map = ModuleNameMap::new();

    let filter_given_extension = |file_name: &str| {
        extensions.iter().any(|ext| file_name.ends_with(ext)) && !exclude_file(file_name)
    };

    for dir in &config.sources {
        let dir_on_disk = concat(&config.project_root, dir);
        if Path::new(&dir_on_disk).exists() && Path::new(&dir_on_disk).is_dir() {
            add_dir(&dir_on_disk, dir, &filter_given_extension, &mut file_map);
        }
    }

    file_map
}

/// The case a module was found in.
#[derive(Debug, Clone, Copy, PartialEq, Eq, serde::Serialize, serde::Deserialize)]
pub enum Case {
    /// The file name starts with a lowercase letter.
    Lowercase,
    /// The file name is capitalized like the module.
    Uppercase,
}

/// Finds the directory of a module among the package's sources and its
/// `bs-dependencies`.
pub struct Resolver {
    config: crate::gentype::config::T,
    extensions: Vec<String>,
    exclude_file: Box<dyn Fn(&str) -> bool + Send + Sync>,
    list_dependencies: ListDependencies,
    /// The source and bs-dependency module maps, built on first use.
    maps: OnceLock<(ModuleNameMap, ModuleNameMap)>,
}

/// A resolver over the files with one of `extensions` that `exclude_file`
/// does not reject, and over the modules `list_dependencies` gives. The source
/// directories are scanned, and the dependencies asked for, on first use.
pub fn create_lazy_resolver(
    config: &crate::gentype::config::T,
    extensions: &[String],
    exclude_file: impl Fn(&str) -> bool + Send + Sync + 'static,
    list_dependencies: ListDependencies,
) -> Resolver {
    // Mirrors compiler/gentype/ModuleResolver.ml:79-106.
    Resolver {
        config: config.clone(),
        extensions: extensions.to_vec(),
        exclude_file: Box::new(exclude_file),
        list_dependencies,
        maps: OnceLock::new(),
    }
}

/// The resolver of a package's imports, over its ReScript sources and shims.
pub fn package_resolver(
    config: &crate::gentype::config::T,
    list_dependencies: ListDependencies,
) -> Resolver {
    create_lazy_resolver(
        config,
        &[".res".to_string(), ".shim.ts".to_string()],
        |fname| fname == "React.res",
        list_dependencies,
    )
}

fn find(
    bs_dependencies: bool,
    map: &ModuleNameMap,
    module_name: &crate::gentype::module_name::T,
) -> Option<(String, Case, bool)> {
    match map.get(module_name) {
        Some(resolved_module_dir) => Some((
            resolved_module_dir.clone(),
            Case::Uppercase,
            bs_dependencies,
        )),
        None => {
            let uncapitalized = crate::gentype::module_name::uncapitalize(module_name);
            map.get(&uncapitalized).map(|resolved_module_dir| {
                (
                    resolved_module_dir.clone(),
                    Case::Lowercase,
                    bs_dependencies,
                )
            })
        }
    }
}

/// The directory of `module_name`, the case its file name has, and whether
/// it is in a dependency; dependencies are searched when
/// `use_bs_dependencies` is set.
pub fn apply(
    resolver: &Resolver,
    use_bs_dependencies: bool,
    module_name: &crate::gentype::module_name::T,
) -> Option<(String, Case, bool)> {
    // Mirrors compiler/gentype/ModuleResolver.ml:108-109.
    let (module_name_map, bs_dependencies_file_map) = resolver.maps.get_or_init(|| {
        (
            sourcedirs_to_map(&resolver.config, &resolver.extensions, &|file_name| {
                (resolver.exclude_file)(file_name)
            }),
            dependencies_to_map((resolver.list_dependencies)()),
        )
    });
    match find(false, module_name_map, module_name) {
        None if use_bs_dependencies => find(true, bs_dependencies_file_map, module_name),
        res => res,
    }
}

thread_local! {
    /// [`source_file_exists`]'s answers on this thread, for one build.
    static SOURCE_EXISTS: std::cell::RefCell<(u64, crate::fast_hash::AHashMap<String, bool>)> =
        std::cell::RefCell::new((0, crate::fast_hash::AHashMap::new()));
}

/// Drop this thread's file-existence answers.
pub fn release_thread_cache() {
    SOURCE_EXISTS.with(|cache| *cache.borrow_mut() = (0, crate::fast_hash::AHashMap::new()));
}

/// Whether a source file exists. Sources do not change during a build, so
/// in-process builds remember the answer per worker until the next build.
fn source_file_exists(path: &str) -> bool {
    let generation = crate::types::thread_store::build_generation();
    if generation == 0 {
        return Path::new(path).exists();
    }
    SOURCE_EXISTS.with(|cache| {
        let mut cache = cache.borrow_mut();
        if cache.0 != generation {
            *cache = (generation, crate::fast_hash::AHashMap::new());
        }
        if let Some(&exists) = cache.1.get(path) {
            return exists;
        }
        let exists = Path::new(path).exists();
        cache.1.insert(path.to_string(), exists);
        exists
    })
}

/// The path a generated file at `output_file_relative` imports
/// `module_name` from: next to it when that module's `.res` file is there,
/// else wherever the resolver finds it.
pub fn resolve_module(
    config: &crate::gentype::config::T,
    import_extension: &str,
    output_file_relative: &str,
    resolver: &Resolver,
    use_bs_dependencies: bool,
    module_name: &crate::gentype::module_name::T,
) -> crate::gentype::import_path::T {
    // Mirrors compiler/gentype/ModuleResolver.ml:111-164.
    let output_file_relative_dir = dirname(output_file_relative);
    let output_file_absolute_dir = concat(&config.project_root, &output_file_relative_dir);
    let module_name_res_file = concat(
        &output_file_absolute_dir,
        &format!(
            "{}.res",
            crate::gentype::module_name::to_string(module_name)
        ),
    );
    let candidate = crate::gentype::import_path::from_module(".", import_extension, module_name);

    if source_file_exists(&module_name_res_file) {
        candidate
    } else {
        match apply(resolver, use_bs_dependencies, module_name) {
            None => candidate,
            Some((resolved_module_dir, case, bs_dependencies)) => {
                let l = path_to_list(&output_file_relative_dir)
                    .into_iter()
                    .map(|_| "..".to_string())
                    .collect::<Vec<_>>();
                let walk_up_output_dir = match l.as_slice() {
                    [] => String::new(),
                    [_first, rest @ ..] => rest
                        .iter()
                        .fold("..".to_string(), |acc, segment| concat(&acc, segment)),
                };
                let from_output_dir_to_module_dir = match bs_dependencies {
                    true => resolved_module_dir,
                    false => concat(&walk_up_output_dir, &resolved_module_dir),
                };
                let module_name = match case == Case::Uppercase {
                    true => module_name.clone(),
                    false => crate::gentype::module_name::uncapitalize(module_name),
                };
                crate::gentype::import_path::from_module(
                    &from_output_dir_to_module_dir,
                    import_extension,
                    &module_name,
                )
            }
        }
    }
}

/// The path a generated file imports the generated file of `module_name`
/// from.
pub fn resolve_generated_module(
    config: &crate::gentype::config::T,
    output_file_relative: &str,
    resolver: &Resolver,
    module_name: &crate::gentype::module_name::T,
) -> crate::gentype::import_path::T {
    // Mirrors compiler/gentype/ModuleResolver.ml:166-178.
    if crate::gentype::debug::module_resolution.load(std::sync::atomic::Ordering::Relaxed) {
        crate::gentype::log_::item(&format!(
            "Resolve Generated Module: {}\n",
            crate::gentype::module_name::to_string(module_name)
        ));
    }
    let import_path = resolve_module(
        config,
        &crate::gentype::module_extension::generated_module_extension(config),
        output_file_relative,
        resolver,
        true,
        module_name,
    );
    if crate::gentype::debug::module_resolution.load(std::sync::atomic::Ordering::Relaxed) {
        crate::gentype::log_::item(&format!(
            "Import Path: {}\n",
            crate::gentype::import_path::dump(&import_path)
        ));
    }
    import_path
}

/// The path a generated file imports the TypeScript of ReScript module
/// `module_name` from: its shim when one is configured, else its generated
/// file.
pub fn import_path_for_reason_module_name(
    config: &crate::gentype::config::T,
    output_file_relative: &str,
    resolver: &Resolver,
    module_name: &crate::gentype::module_name::T,
) -> crate::gentype::import_path::T {
    // Mirrors compiler/gentype/ModuleResolver.ml:180-201.
    if crate::gentype::debug::module_resolution.load(std::sync::atomic::Ordering::Relaxed) {
        crate::gentype::log_::item(&format!(
            "Resolve Reason Module: {}\n",
            crate::gentype::module_name::to_string(module_name)
        ));
    }
    match config.shims_map.get(module_name) {
        Some(shim_module_name) => {
            if crate::gentype::debug::module_resolution.load(std::sync::atomic::Ordering::Relaxed) {
                crate::gentype::log_::item(&format!(
                    "ShimModuleName: {}\n",
                    crate::gentype::module_name::to_string(shim_module_name)
                ));
            }
            let import_extension =
                crate::gentype::module_extension::shim_ts_output_file_extension(config);
            let import_path = resolve_module(
                config,
                &import_extension,
                output_file_relative,
                resolver,
                false,
                shim_module_name,
            );
            if crate::gentype::debug::module_resolution.load(std::sync::atomic::Ordering::Relaxed) {
                crate::gentype::log_::item(&format!(
                    "Import Path: {}\n",
                    crate::gentype::import_path::dump(&import_path)
                ));
            }
            import_path
        }
        None => resolve_generated_module(config, output_file_relative, resolver, module_name),
    }
}

fn dirname(path: &str) -> String {
    match Path::new(path).parent().and_then(|p| p.to_str()) {
        Some("") | None => ".".to_string(),
        Some(parent) => parent.to_string(),
    }
}

fn basename(path: &str) -> String {
    Path::new(path)
        .file_name()
        .and_then(|p| p.to_str())
        .unwrap_or(path)
        .to_string()
}

fn path_to_list(path: &str) -> Vec<String> {
    // Mirrors compiler/gentype/module_resolver.ml `path_to_list`. On Windows,
    // the basename of a drive root omits the drive prefix, so a path whose
    // parent is itself is a root too.
    let base = basename(path);
    let parent = dirname(path);
    if base == path || parent == path {
        vec![path.to_string()]
    } else {
        let mut out = vec![base];
        out.extend(path_to_list(&parent));
        out
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn dependency(package: &str, modules: &[(&str, &str)]) -> Dependency {
        Dependency {
            package: package.to_string(),
            modules: modules
                .iter()
                .map(|(compiled_name, dir)| DependencyModule {
                    compiled_name: compiled_name.to_string(),
                    dir: dir.to_string(),
                })
                .collect(),
        }
    }

    fn dirs(dependencies: Vec<Dependency>) -> Vec<(String, String)> {
        dependencies_to_map(dependencies)
            .into_iter()
            .map(|(name, dir)| (crate::gentype::module_name::to_string(&name), dir))
            .collect()
    }

    fn pairs(expected: &[(&str, &str)]) -> Vec<(String, String)> {
        let owned = |(name, dir): &(&str, &str)| (name.to_string(), dir.to_string());
        expected.iter().map(owned).collect()
    }

    #[test]
    fn a_dependency_module_is_in_its_package_and_source_directory() {
        let modules = [("A-Ns", "src/nested"), ("Ns", ""), ("b-Ns", "")];
        assert_eq!(
            dirs(vec![dependency("@my/dep", &modules)]),
            pairs(&[
                ("A-Ns", "@my/dep/src/nested"),
                ("Ns", "@my/dep/"),
                ("b-Ns", "@my/dep/")
            ])
        );
    }

    #[test]
    fn the_first_dependency_and_the_name_without_a_dot_come_first() {
        let first = dependency(
            "one",
            &[("A.test", "tests"), ("A", "src"), ("B.test", "tests")],
        );
        let second = dependency("two", &[("A", "src"), ("C", "lib")]);
        assert_eq!(
            dirs(vec![first, second]),
            pairs(&[("A", "one/src"), ("B", "one/tests"), ("C", "two/lib")])
        );
    }

    #[test]
    fn dependencies_are_listed_once_and_only_for_an_import() {
        use std::sync::Arc;
        use std::sync::atomic::{AtomicUsize, Ordering};
        let asked = Arc::new(AtomicUsize::new(0));
        let count = asked.clone();
        let list: ListDependencies = Box::new(move || {
            count.fetch_add(1, Ordering::Relaxed);
            vec![dependency("dep", &[("A", "src"), ("b", "src")])]
        });
        let config = crate::gentype::config::default();
        let resolver = create_lazy_resolver(&config, &[], |_| false, list);
        assert_eq!(asked.load(Ordering::Relaxed), 0);
        let find = |bs_dependencies, name| {
            let name = crate::gentype::module_name::from_string_unsafe(name);
            apply(&resolver, bs_dependencies, &name)
        };
        let dir = "dep/src".to_string();
        assert_eq!(find(true, "A"), Some((dir.clone(), Case::Uppercase, true)));
        assert_eq!(find(true, "B"), Some((dir, Case::Lowercase, true)));
        assert_eq!(find(false, "A"), None);
        assert_eq!(find(true, "C"), None);
        assert_eq!(asked.load(Ordering::Relaxed), 1);
    }
}
