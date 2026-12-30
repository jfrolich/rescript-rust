//! What a build that did not end may have written.
//!
//! A build writes JavaScript while it compiles and its record when it is done.
//! One that is killed in between leaves files the record knows nothing of, and
//! when the edit it compiled is undone, every input is again as recorded. So
//! before a build writes the first file of a round, it adds the names of the
//! modules of that round to a file next to the record of their package, and
//! removes that file when the record is written. The next build compiles the
//! modules it finds there.

use super::packages::Package;
use super::state_db;
use ahash::{AHashMap, AHashSet};
use std::io::Write;
use std::path::PathBuf;

const FILE: &str = "unfinished";

fn path(package: &Package) -> PathBuf {
    package.get_build_path().join(FILE)
}

/// The packages that have such a file, with the modules that builds before this
/// one left in it, whichever root they had: roots can share output files.
#[derive(Debug, Default)]
pub struct Unfinished {
    packages: AHashMap<String, AHashSet<String>>,
}

/// Whether a build that did not end left a file in the package. Under the lock
/// of the package no other build is still at work on it.
/// Cost: one look for a file.
pub fn is_left(package: &Package) -> bool {
    path(package).exists()
}

impl Unfinished {
    /// What builds that did not end left in the packages.
    /// Cost: one file that is not there for each package.
    pub fn read<'a>(packages: impl Iterator<Item = &'a Package>) -> Self {
        let packages = packages
            .filter_map(|package| {
                let text = std::fs::read_to_string(path(package)).ok()?;
                let found = text.lines().map(str::to_string).collect();
                Some((package.name.clone(), found))
            })
            .collect();
        Self { packages }
    }

    /// Whether an earlier build may have written the JavaScript of `module`
    /// without recording it. Cost: O(1).
    pub fn contains(&self, package_name: &str, module: &str) -> bool {
        self.packages
            .get(package_name)
            .is_some_and(|found| found.contains(module))
    }

    /// The modules an earlier build left in the package. Cost: O(1).
    pub fn found(&self, package_name: &str) -> Option<&AHashSet<String>> {
        self.packages
            .get(package_name)
            .filter(|found| !found.is_empty())
    }

    /// Add the modules of `package` that are compiled now. Nothing for a
    /// package without a record: the next build compiles all of it.
    /// Cost: O(modules), one file written.
    pub fn add(&mut self, package: &Package, modules: &[&str]) {
        if !state_db::path(package).exists() {
            return;
        }
        let mut lines = modules.join("\n");
        lines.push('\n');
        let file = path(package);
        let added = std::fs::OpenOptions::new()
            .create(true)
            .append(true)
            .open(&file)
            .and_then(|mut file| file.write_all(lines.as_bytes()));
        if let Err(err) = added {
            // As on a full disk. A record that may be wrong is worse than none.
            log::error!("Could not write {}: {err}", file.display());
            let _ = std::fs::remove_file(state_db::path(package));
            return;
        }
        self.packages.entry(package.name.clone()).or_default();
    }

    /// The record of the package is written. The build holds the lock of the
    /// package, so the file names nothing it has not compiled or found.
    /// Cost: nothing for a package that has no file.
    pub fn recorded(&self, package: &Package) {
        if self.packages.contains_key(&package.name) {
            let _ = std::fs::remove_file(path(package));
        }
    }
}
