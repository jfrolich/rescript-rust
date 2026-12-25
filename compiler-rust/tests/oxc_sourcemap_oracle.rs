#[path = "support/mapping_sequence.rs"]
mod mapping_sequence;
#[path = "../src/emit/sourcemap_compare.rs"]
mod sourcemap_compare;
#[path = "support/text_oracle.rs"]
mod text_oracle;
// Source-map sequence oracle. Requires the OCaml reference artifacts used by the existing
// compiler integration tests (build-reference for runtime and tests/tests).
use js_reformat::ReformatOptions;
use rescript_compiler::{
    driver::{CompilerOptions, compile_file_to_js_with_options},
    emit::{PrinterMode, PrinterStats},
    js_ir::ModuleFormat,
};
use std::{
    collections::BTreeMap,
    path::{Path, PathBuf},
    sync::Arc,
};

/// The mappings joined per corpus: positions that only parentheses kept apart
/// which `oxc_codegen` leaves out are one, the outermost (THREE_TREES 11.4,
/// "T6y"). An exact figure, so that none is lost unseen: when a source of a
/// corpus is added or changed, look at what the test prints and put it here.
const JOINED: [(&str, usize); 3] = [("runtime", 12), ("source_map", 0), ("tests/tests", 20)];

/// The outputs per corpus that hold raw JavaScript, of which the text is
/// compared by the rule for raw pieces (`text_oracle`) and the mappings as those
/// of any other. An exact figure, so that no other file gets that rule unseen.
const RAW: [(&str, usize); 3] = [("runtime", 20), ("source_map", 0), ("tests/tests", 81)];

fn sources(dir: &Path, out: &mut Vec<PathBuf>) {
    for entry in std::fs::read_dir(dir).unwrap() {
        let path = entry.unwrap().path();
        if path.is_dir() {
            sources(&path, out);
        } else if path.extension().is_some_and(|e| e == "res") {
            out.push(path);
        }
    }
}

#[test]
fn in_repository_corpora() {
    std::thread::Builder::new()
        .stack_size(32 * 1024 * 1024)
        .spawn(run)
        .unwrap()
        .join()
        .unwrap();
}

fn run() {
    let root = Path::new(env!("CARGO_MANIFEST_DIR")).parent().unwrap();
    let runtime = root.join("packages/@rescript/runtime");
    let mut files = Vec::new();
    sources(&root.join("tests/tests/src"), &mut files);
    // Runtime sources are at the package root; lib contains generated copies.
    for entry in std::fs::read_dir(&runtime).unwrap() {
        let path = entry.unwrap().path();
        if path.extension().is_some_and(|e| e == "res") {
            files.push(path);
        }
    }
    sources(&root.join("tests/build_tests/source_map/src"), &mut files);
    files.sort();
    let output = tempfile::tempdir().unwrap();
    // Alias-bearing interfaces may need their source fallback. build-reference
    // writes artifacts, not the flat source copies an in-process build leaves.
    let source_dirs: std::collections::BTreeSet<_> = files
        .iter()
        .map(|path| path.parent().unwrap().to_path_buf())
        .collect();
    assert!(
        files.len() > 700,
        "expected full corpora, not a filtered sample"
    );
    let mode = ReformatOptions {
        split_file: true,
        drop_decoration_comments: true,
        ..Default::default()
    };
    let mut supported = 0;
    let mut mapped_outputs = 0;
    let mut fallback = BTreeMap::new();
    let mut failures = Vec::new();
    let mut mappings = 0;
    let mut joined = BTreeMap::new();
    let mut raw_outputs = BTreeMap::new();
    for path in &files {
        let is_runtime = path.parent() == Some(runtime.as_path());
        // tests/tests publishes only ESM dependency metadata. Runtime publishes
        // both formats; CommonJS core shapes also run in the source unit oracle.
        let formats: &[ModuleFormat] = if is_runtime || path.starts_with(root.join("tests/build_tests/source_map")) {
            &[ModuleFormat::EsModule, ModuleFormat::CommonJs]
        } else {
            &[ModuleFormat::EsModule]
        };
        for &format in formats {
            let module = path.file_stem().unwrap().to_str().unwrap();
            let mut options = CompilerOptions {
                js_printer: PrinterMode::Legacy,
                runtime_path: Some(runtime.clone()),
                include_paths: [
                    root.join("tests/tests/lib/rescript"),
                    root.join("tests/build_tests/source_map/lib/rescript"),
                    root.join("tests/dependencies/rescript-react/lib/rescript"),
                    runtime.join("lib/rescript"),
                ]
                .into_iter()
                .chain(source_dirs.iter().cloned())
                .collect(),
                source_filename: Some(path.to_string_lossy().into_owned()),
                source_map: rescript_compiler::js_ir::source_map::SourceMapMode::Hidden,
                output_path: Some(output.path().join(path.file_name().unwrap()).with_extension(if format == ModuleFormat::EsModule {
                    "mjs"
                } else {
                    "cjs"
                })),
                output_module_format: Some(format),
                module_name: Some(format!(
                    "{}{}",
                    module[..1].to_ascii_uppercase(),
                    &module[1..]
                )),
                warning_specs: vec!["-a".into()],
                make_runtime: is_runtime,
                nopervasives: is_runtime,
                open_modules: if is_runtime {
                    vec!["Pervasives".into()]
                } else {
                    vec![]
                },
                no_version_header: is_runtime,
                experimental_let_unwrap: true,
                check_div_by_zero: !is_runtime,
                ..CompilerOptions::default()
            };
            let legacy = compile_file_to_js_with_options(path, &options)
                .unwrap_or_else(|e| panic!("legacy {}: {e:#}", path.display()));
            let map_path = format!("{}.map", options.output_path.as_ref().unwrap().display());
            let legacy_map = std::fs::read_to_string(&map_path).unwrap();
            let stats = Arc::new(PrinterStats::with_raw_audit());
            options.js_printer = PrinterMode::Oxc(stats.clone());
            let actual = compile_file_to_js_with_options(path, &options)
                .unwrap_or_else(|e| panic!("oxc {}: {e:#}", path.display()));
            let actual_map = std::fs::read_to_string(&map_path).unwrap();
            let corpus = if is_runtime {
                "runtime"
            } else if path.starts_with(root.join("tests/tests")) {
                "tests/tests"
            } else {
                "source_map"
            };
            match sourcemap_compare::compare([&legacy, &legacy_map], [&actual, &actual_map]) {
                Ok(found) => {
                    mappings += found.mappings;
                    let (joined, on_two_lines) = joined.entry(corpus).or_insert((0, 0));
                    *joined += found.joined.len();
                    for two in found
                        .joined
                        .iter()
                        .filter(|joined| joined.is_on_two_lines())
                    {
                        *on_two_lines += 1;
                        println!("two lines: {}: {two:?}", path.display());
                    }
                    failures.extend(
                        found
                            .wrong
                            .into_iter()
                            .map(|line| format!("{} {format:?}: {line}", path.display())),
                    );
                }
                // `directives.res`: neither is JavaScript, so there are no tokens.
                Err(_) if module == "directives" => {
                    assert_eq!(
                        mapping_sequence::sequence(&legacy_map),
                        mapping_sequence::sequence(&actual_map),
                        "{}",
                        path.display()
                    );
                }
                Err(error) => failures.push(format!(
                    "{} {format:?}: no JavaScript: {error}",
                    path.display()
                )),
            }
            let coverage = stats.snapshot();
            assert_eq!(
                coverage.supported + coverage.unsupported.values().sum::<usize>(),
                1
            );
            if coverage.supported == 0 {
                assert_eq!(legacy_map, actual_map, "fallback maps: {}", path.display());
                assert_eq!(
                    actual,
                    legacy,
                    "fallback must be byte-identical: {}",
                    path.display()
                );
                for (reason, count) in coverage.unsupported {
                    let entry = fallback
                        .entry(reason)
                        .or_insert((0, path.strip_prefix(root).unwrap().to_path_buf()));
                    entry.0 += count;
                }
            } else {
                supported += 1;
                mapped_outputs += usize::from(!mapping_sequence::sequence(&actual_map).is_empty());
                let raw = stats.take_raw_segments();
                *raw_outputs.entry(corpus).or_insert(0) += usize::from(!raw.is_empty());
                failures.extend(text_oracle::differences(
                    &format!("{} {format:?}", path.strip_prefix(root).unwrap().display()),
                    &legacy,
                    &actual,
                    &raw,
                    mode,
                ));
            }
        }
    }
    println!(
        "OXC SOURCE MAP ORACLE: {} source files; {supported} supported outputs; {} fallbacks; {} differences",
        files.len(),
        fallback.values().map(|(n, _)| n).sum::<usize>(),
        failures.len()
    );
    println!("Supported outputs with nonempty mappings: {mapped_outputs}");
    assert!(mapped_outputs > 0);
    for (reason, (count, example)) in fallback {
        println!("{count}\t{reason}\t{}", example.display());
    }
    assert!(supported > 0, "oracle must exercise the AST emitter");
    println!(
        "{mappings} mappings; joined and of those on two source lines, per corpus: {joined:?}"
    );
    println!("Outputs with raw JavaScript, per corpus: {raw_outputs:?}");
    assert!(failures.is_empty(), "{}", failures.join("\n\n"));
    assert_eq!(
        raw_outputs.into_iter().collect::<Vec<_>>(),
        RAW,
        "outputs with raw JavaScript per corpus, left what is and right what `RAW` says"
    );
    let joined: Vec<_> = joined
        .into_iter()
        .map(|(corpus, (joined, _))| (corpus, joined))
        .collect();
    assert_eq!(
        joined, JOINED,
        "mappings joined per corpus, left what is and right what `JOINED` says"
    );
}

#[test]
fn attachment_modes_keep_metadata_and_nonempty_sequences() {
    use rescript_compiler::js_ir::source_map::{SourceMapMode, inline_comment};
    let temp = tempfile::tempdir().unwrap();
    let source = temp.path().join("Mapped.res");
    let output = temp.path().join("Mapped.mjs");
    std::fs::write(&source, "let text = \"😀\"\nlet identity = x => x\n").unwrap();
    let stats = Arc::new(PrinterStats::default());
    let mut options = CompilerOptions {
        source_filename: Some(source.to_string_lossy().into_owned()),
        output_path: Some(output.clone()),
        source_map: SourceMapMode::Hidden,
        source_map_sources_content: true,
        source_map_root: "rescript://sources/".into(),
        ..CompilerOptions::default()
    };
    compile_file_to_js_with_options(&source, &options).unwrap();
    let map_path = output.with_extension("mjs.map");
    let legacy = std::fs::read_to_string(&map_path).unwrap();
    options.js_printer = PrinterMode::Oxc(stats.clone());
    let hidden = compile_file_to_js_with_options(&source, &options).unwrap();
    let actual = std::fs::read_to_string(&map_path).unwrap();
    assert!(!mapping_sequence::sequence(&actual).is_empty());
    assert_eq!(mapping_sequence::sequence(&legacy), mapping_sequence::sequence(&actual));
    let metadata: serde_json::Value = serde_json::from_str(&actual).unwrap();
    assert_eq!(metadata["sources"], serde_json::json!(["Mapped.res"]));
    assert_eq!(metadata["sourceRoot"], "rescript://sources/");
    assert_eq!(metadata["sourcesContent"][0], std::fs::read_to_string(&source).unwrap());
    assert_eq!(metadata["names"], serde_json::json!([]));
    options.source_map = SourceMapMode::Linked;
    let linked = compile_file_to_js_with_options(&source, &options).unwrap();
    assert_eq!(linked, format!("{hidden}//# sourceMappingURL=Mapped.mjs.map\n"));
    assert_eq!(std::fs::read_to_string(&map_path).unwrap(), actual);
    options.source_map = SourceMapMode::Inline;
    let inline = compile_file_to_js_with_options(&source, &options).unwrap();
    assert_eq!(inline, format!("{hidden}{}", inline_comment(&actual)));
    assert!(!map_path.exists());
    assert_eq!(stats.snapshot().supported, 3);
}

/// The rule for raw JavaScript is no looser than it has to be: another byte in
/// a raw piece is a difference, and so is one outside of it.
#[test]
fn a_changed_byte_in_or_outside_raw_javascript_is_a_difference() {
    let temp = tempfile::tempdir().unwrap();
    let source = temp.path().join("Raw.res");
    std::fs::write(
        &source,
        "let raw = %raw(`function (a,b) { return a  +  b }`)\nlet other = 41\n",
    )
    .unwrap();
    let stats = Arc::new(PrinterStats::with_raw_audit());
    let mut options = CompilerOptions {
        source_filename: Some(source.to_string_lossy().into_owned()),
        ..CompilerOptions::default()
    };
    let legacy = compile_file_to_js_with_options(&source, &options).unwrap();
    options.js_printer = PrinterMode::Oxc(stats.clone());
    let actual = compile_file_to_js_with_options(&source, &options).unwrap();
    let raw = stats.take_raw_segments();
    assert_eq!(raw.len(), 1);
    let mode = ReformatOptions {
        split_file: true,
        drop_decoration_comments: true,
        ..Default::default()
    };
    let differences = |text: &str| text_oracle::differences("Raw", &legacy, text, &raw, mode);
    assert_eq!(differences(&actual), Vec::<String>::new());
    // Of the same length, so that the ranges of the piece stay. The second is
    // a space only, which `reformat` does not see.
    for (from, to) in [("a  +  b", "a  -  b"), ("a  +  b", "a +   b"), ("41", "42")] {
        assert_eq!(actual.matches(from).count(), 1, "{from}");
        assert_ne!(differences(&actual.replace(from, to)), Vec::<String>::new(), "{to}");
    }
}
