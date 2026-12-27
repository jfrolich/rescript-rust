//! Generated units of modules (R5b-5): opens that hide each other, modules and types
//! bound again further in, aliases, local modules, `%%private` as the frontend leaves
//! it, and variables left weak and filled later. [`super::structure_tests`] puts them
//! to both checkers. A name is mostly one in scope and sometimes any, and items are
//! shuffled in one structure of twelve, so units are refused too.

use super::decl_oracle::Rng;
use std::collections::BTreeMap;
use std::rc::Rc;

const VALUES: [&str; 3] = ["v0", "v1", "v2"];
const TYPES: [&str; 3] = ["t0", "t1", "t2"];
const MODULES: [&str; 4] = ["M0", "M1", "M2", "M3"];
const CONSTRUCTORS: [&str; 4] = ["A", "B", "D", "E"];

/// What the units with a cell start with.
const CELL: &str = "type cell<'a> = {mutable contents: 'a}\nexternal ref: 'a => cell<'a> = \"%makeref\"\ntype opt<'a> = N | S('a)\n";

/// The unit `Dep` of the generated units that name another one: types, constructors with
/// the names of the unit's own, values that name them, and an alias.
pub(super) const LIBRARY: &str = "type t0 = A | B\ntype t1 = int\ntype d<'a> = L | K('a)\ntype ab = d<t0>\nlet v0 = A\nlet v1: ab = L\nmodule M1 = {type t2 = D | E\nlet v2 = D}\nmodule M2 = M1";

/// [`LIBRARY`] as the generator knows it, its types numbered from 1,000 on.
fn library() -> Names {
    fn named(pairs: &[(&str, u32)]) -> BTreeMap<String, u32> {
        let pairs = pairs.iter();
        pairs.map(|&(name, id)| (name.to_string(), id)).collect()
    }
    let inner = Rc::new(Names {
        values: named(&[("v2", 1)]),
        types: named(&[("t2", 1_002)]),
        constructors: named(&[("D", 1_002), ("E", 1_002)]),
        ..Names::default()
    });
    // The type of a value read through an alias in another unit is named by that alias in
    // OCaml and here (`M2.t2`), and by the module itself in today's checker.
    let alias = Rc::new(Names {
        values: BTreeMap::new(),
        ..Names::clone(&inner)
    });
    Names {
        values: named(&[("v0", 1), ("v1", 1)]),
        types: named(&[("t0", 1_000), ("t1", 1_001), ("ab", 1_003)]),
        constructors: named(&[("A", 1_000), ("B", 1_000), ("L", 1_003)]),
        modules: [("M1", &inner), ("M2", &alias)]
            .map(|(name, module)| (name.to_string(), module.clone()))
            .into(),
        ..Names::default()
    }
}

/// What is in scope, or in a module. A type is told from others by a number, which its
/// constructors have too.
#[derive(Clone, Default)]
struct Names {
    values: BTreeMap<String, u32>,
    types: BTreeMap<String, u32>,
    constructors: BTreeMap<String, u32>,
    cells: BTreeMap<String, u32>,
    modules: BTreeMap<String, Rc<Names>>,
}

#[derive(Clone, Copy)]
enum Kind {
    Value,
    Type,
    Constructor,
    Cell,
}

impl Names {
    fn of(&self, kind: Kind) -> &BTreeMap<String, u32> {
        match kind {
            Kind::Value => &self.values,
            Kind::Type => &self.types,
            Kind::Constructor => &self.constructors,
            Kind::Cell => &self.cells,
        }
    }

    fn open(&mut self, other: &Names) {
        let copy = |to: &mut BTreeMap<String, u32>, from: &BTreeMap<String, u32>| {
            to.extend(from.iter().map(|(name, &id)| (name.clone(), id)));
        };
        copy(&mut self.values, &other.values);
        copy(&mut self.types, &other.types);
        copy(&mut self.constructors, &other.constructors);
        copy(&mut self.cells, &other.cells);
        let modules = other.modules.iter();
        self.modules
            .extend(modules.map(|(name, own)| (name.clone(), own.clone())));
    }
}

struct Generator {
    rng: Rng,
    /// Every type has a name of its own.
    unique: bool,
    cell: bool,
    types: u32,
    privates: u32,
    /// The items the unit may still have.
    left: u32,
}

impl Generator {
    fn one(&mut self, n: u64) -> bool {
        self.rng.below(n) == 0
    }

    fn choice<'a, T>(&mut self, of: &'a [T]) -> &'a T {
        &of[self.rng.below(of.len() as u64) as usize]
    }

    fn key<T>(&mut self, of: &BTreeMap<String, T>) -> String {
        let at = self.rng.below(of.len() as u64) as usize;
        of.keys().nth(at).expect("below the length").clone()
    }

    /// A path of a module, and what is in it when it is one.
    fn module(&mut self, scope: &Names) -> (String, Option<Rc<Names>>) {
        if scope.modules.is_empty() || self.one(300) {
            return (self.choice(&MODULES).to_string(), None);
        }
        let mut path = self.key(&scope.modules);
        let mut module = scope.modules[&path].clone();
        for _ in 0..3 {
            if module.modules.is_empty() || !self.one(2) {
                break;
            }
            let name = self.key(&module.modules);
            path = format!("{path}.{name}");
            let inner = module.modules[&name].clone();
            module = inner;
        }
        (path, Some(module))
    }

    /// A path of a member, and its type when that has a number.
    fn pick(&mut self, scope: &Names, kind: Kind) -> (String, u32) {
        if self.one(3) && !scope.modules.is_empty() {
            let (path, module) = self.module(scope);
            if let Some(module) = module
                && !module.of(kind).is_empty()
            {
                let name = self.key(module.of(kind));
                return (format!("{path}.{name}"), module.of(kind)[&name]);
            }
        }
        if !scope.of(kind).is_empty() && !self.one(300) {
            let name = self.key(scope.of(kind));
            let id = scope.of(kind)[&name];
            return (name, id);
        }
        let (known, any): (&str, &[&str]) = match kind {
            Kind::Value => ("1", &VALUES),
            Kind::Type => ("int", &TYPES),
            Kind::Constructor => ("true", &CONSTRUCTORS[..2]),
            Kind::Cell => ("ref(N)", &["w0"]),
        };
        match self.one(60) {
            true => (self.choice(any).to_string(), 0),
            false => (known.to_string(), 0),
        }
    }

    fn ty(&mut self, scope: &Names, depth: u32) -> String {
        match self.rng.below(8) {
            0 => "int".to_string(),
            1 => "string".to_string(),
            2 if depth > 0 => {
                let (left, right) = (self.ty(scope, depth - 1), self.ty(scope, depth - 1));
                format!("({left}, {right})")
            }
            3 if depth > 0 => {
                let (from, to) = (self.ty(scope, depth - 1), self.ty(scope, depth - 1));
                format!("{from} => {to}")
            }
            _ => self.pick(scope, Kind::Type).0,
        }
    }

    /// The names of the type `id` that are in scope, or in a module that is.
    fn names_of(scope: &Names, id: u32) -> Vec<String> {
        let named = |types: &BTreeMap<String, u32>, prefix: &str| {
            let own = types.iter().filter(|&(_, &own)| own == id);
            own.map(|(name, _)| format!("{prefix}{name}"))
                .collect::<Vec<_>>()
        };
        let mut names = named(&scope.types, "");
        for (module, inner) in &scope.modules {
            names.extend(named(&inner.types, &format!("{module}.")));
        }
        names
    }

    fn expression(&mut self, scope: &Names, depth: u32) -> String {
        let below = depth.saturating_sub(1);
        match self.rng.below(16) {
            0 => self.rng.below(5).to_string(),
            1 => "\"s\"".to_string(),
            2..=4 => self.pick(scope, Kind::Value).0,
            _ if depth == 0 => self.pick(scope, Kind::Value).0,
            5 | 6 => self.pick(scope, Kind::Constructor).0,
            7 => {
                let (constructor, id) = self.pick(scope, Kind::Constructor);
                let mut names = Generator::names_of(scope, id);
                if id == 0 || names.is_empty() || self.one(12) {
                    names = vec![self.pick(scope, Kind::Type).0];
                }
                format!("({constructor}: {})", self.choice(&names))
            }
            8 => {
                let left = self.expression(scope, below);
                format!("({left}, {})", self.expression(scope, below))
            }
            9 => format!("((x: {}) => x)", self.pick(scope, Kind::Type).0),
            10 => format!("[{}]", self.expression(scope, below)),
            11 | 12 => {
                if scope.modules.is_empty() {
                    return "1".to_string();
                }
                let (path, module) = self.module(scope);
                let mut inside = scope.clone();
                if let Some(module) = module {
                    inside.open(&module);
                }
                let body = self.expression(&inside, below);
                match self.one(2) {
                    true => {
                        let after = self.expression(scope, below);
                        format!("({{open {path}\n{body}}}, {after})")
                    }
                    false => format!("{{open {path}\n{body}}}"),
                }
            }
            13 => {
                let (mut module, count) = (Names::default(), 1 + self.rng.below(3));
                let items = self.items(scope, &mut module, 1, count);
                let name = self.choice(&MODULES).to_string();
                let mut inside = scope.clone();
                inside.modules.insert(name.clone(), Rc::new(module));
                let body = self.expression(&inside, below);
                format!("{{module {name} = {{{items}}}\n{body}}}")
            }
            14 => {
                let (constructor, id) = self.pick(scope, Kind::Constructor);
                if id == 0 {
                    return "1".to_string();
                }
                format!("((x) => switch x {{| {constructor} => 1 | _ => 2}})")
            }
            _ => {
                let name = self.choice(&VALUES).to_string();
                let bound = self.expression(scope, below);
                let mut inside = scope.clone();
                inside.values.insert(name.clone(), 1);
                let body = self.expression(&inside, below);
                format!("{{let {name} = {bound}\n{body}}}")
            }
        }
    }

    /// A name of `all` that the structure has not, or, rarely, one it has.
    fn fresh(&mut self, all: &[&str], seen: &mut Vec<String>) -> Option<String> {
        let free = all
            .iter()
            .filter(|&&name| seen.iter().all(|had| had != name));
        let free: Vec<&str> = free.copied().collect();
        let name = match free.is_empty() {
            true if !self.one(10) => return None,
            true => self.choice(all).to_string(),
            false => self.choice(&free).to_string(),
        };
        seen.push(name.clone());
        Some(name)
    }

    /// The items of a structure around which `outer` is in scope; `own` gets its members.
    fn items(&mut self, outer: &Names, own: &mut Names, depth: u32, count: u64) -> String {
        let mut scope = outer.clone();
        let mut out: Vec<String> = Vec::new();
        let (mut types, mut modules) = (Vec::new(), Vec::new());
        for _ in 0..count {
            if self.left == 0 {
                break;
            }
            self.left -= 1;
            match self.rng.below(14) {
                0..=3 => {
                    let name = self.choice(&VALUES).to_string();
                    let mut body = self.expression(&scope, 3);
                    if self.one(25) {
                        body = format!("({body}: {})", self.ty(&scope, 2));
                    }
                    out.push(format!("let {name} = {body}"));
                    scope.values.insert(name.clone(), 1);
                    own.values.insert(name, 1);
                }
                4 | 5 => {
                    let Some(mut name) = self.fresh(&TYPES, &mut types) else {
                        continue;
                    };
                    self.types += 1;
                    let id = self.types;
                    if self.unique {
                        name = format!("{name}u{id}");
                    }
                    if self.one(3) {
                        out.push(format!("type {name} = {}", self.ty(&scope, 2)));
                    } else {
                        let first = self.rng.below(4) as usize;
                        let mut constructors = vec![CONSTRUCTORS[first]];
                        if self.one(2) {
                            let second = first + 1 + self.rng.below(3) as usize;
                            constructors.push(CONSTRUCTORS[second % 4]);
                        }
                        out.push(format!("type {name} = | {}", constructors.join(" | ")));
                        for constructor in constructors {
                            scope.constructors.insert(constructor.to_string(), id);
                            own.constructors.insert(constructor.to_string(), id);
                        }
                    }
                    scope.types.insert(name.clone(), id);
                    own.types.insert(name, id);
                }
                6 | 7 if depth < 4 => {
                    let Some(name) = self.fresh(&MODULES, &mut modules) else {
                        continue;
                    };
                    let (mut module, count) = (Names::default(), self.rng.below(6));
                    let items = self.items(&scope, &mut module, depth + 1, count);
                    out.push(format!("module {name} = {{{items}}}"));
                    let module = Rc::new(module);
                    scope.modules.insert(name.clone(), module.clone());
                    own.modules.insert(name, module);
                }
                6..=8 => {
                    if scope.modules.is_empty() {
                        continue;
                    }
                    let Some(name) = self.fresh(&MODULES, &mut modules) else {
                        continue;
                    };
                    let (path, module) = self.module(&scope);
                    out.push(format!("module {name} = {path}"));
                    if let Some(module) = module {
                        scope.modules.insert(name.clone(), module.clone());
                        own.modules.insert(name, module);
                    }
                }
                9 | 10 => {
                    if scope.modules.is_empty() {
                        continue;
                    }
                    let (path, module) = self.module(&scope);
                    let hides = if self.one(3) { "!" } else { "" };
                    out.push(format!("open{hides} {path}"));
                    if let Some(module) = module {
                        scope.open(&module);
                    }
                }
                11 => {
                    self.privates += 1;
                    let name = self.choice(&VALUES).to_string();
                    let module = format!("P{}", self.privates);
                    let body = self.expression(&scope, 1);
                    out.push(format!(
                        "@internal.local module {module} = {{let {name} = {body}}}\nopen! {module}"
                    ));
                    scope.values.insert(name, 1);
                }
                _ if !self.cell => {}
                _ if scope.cells.is_empty() || self.one(2) => {
                    let name = format!("w{}", self.rng.below(2));
                    out.push(format!("let {name} = ref(N)"));
                    scope.cells.insert(name.clone(), 1);
                    own.cells.insert(name, 1);
                }
                _ => {
                    let cell = self.pick(&scope, Kind::Cell).0;
                    let value = match self.one(5) {
                        true => "1".to_string(),
                        false => self.pick(&scope, Kind::Constructor).0,
                    };
                    out.push(format!("let () = {cell}.contents = S({value})"));
                }
            }
        }
        if self.one(12) {
            for at in (1..out.len()).rev() {
                let other = self.rng.below(at as u64 + 1) as usize;
                out.swap(at, other);
            }
        }
        out.join("\n")
    }
}

/// The unit of `seed`.
pub(super) fn generate(seed: u64) -> String {
    let mut rng = Rng(seed);
    // The first numbers of near seeds are near.
    for _ in 0..4 {
        rng.below(2);
    }
    let mut generator = Generator {
        unique: rng.below(10) < 6,
        cell: rng.below(2) == 0,
        types: 0,
        privates: 0,
        left: 26,
        rng,
    };
    let mut own = Names::default();
    let count = 4 + generator.rng.below(8);
    let mut outer = Names::default();
    if generator.one(2) {
        let library = Rc::new(library());
        outer.modules.insert("Dep".to_string(), library);
    }
    let items = generator.items(&outer, &mut own, 0, count);
    let before = if generator.cell { CELL } else { "" };
    format!("{before}{items}")
}
