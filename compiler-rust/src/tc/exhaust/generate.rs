//! Matches for a run of today's checker, the new checks and OCaml: every kind
//! of pattern, over types of the unit and of another one.

/// Xorshift.
pub(super) struct Random(u64);

impl Random {
    pub fn new(seed: u64) -> Random {
        Random(seed.wrapping_mul(0x9E37_79B9_7F4A_7C15) | 1)
    }

    pub fn below(&mut self, bound: usize) -> usize {
        self.0 ^= self.0 << 13;
        self.0 ^= self.0 >> 7;
        self.0 ^= self.0 << 17;
        (self.0 >> 20) as usize % bound
    }

    fn pick<'a>(&mut self, from: &[&'a str]) -> &'a str {
        from[self.below(from.len())]
    }
}

/// The unit the others open.
pub(super) const TYPES: &str = r#"type v = A | B(bool) | C(int, string) | D | E({x: bool, y: int})
type rec w = P(v) | Q | R(w2) and w2 = S | T(w)
type rec many = M0 | M1 | M2 | M3 | M4(bool) | M5 | M6(many)
type r = {a: bool, b: option<int>, c?: v, d?: option<bool>}
type wide = {p: option<int>, q: int, s: bool, t: int}
type num = int
type flag = bool
type pair = (flag, v)
type rv = v = A | B(bool) | C(int, string) | D | E({x: bool, y: int})
@unboxed type u = | @as("a") Ua | @as(1) Uone | @as(null) Unull | Us(string) | Un(float)
@unboxed type t = | @as(true) Yes | Ans(bool) | Text(string)
@unboxed type n = | @as("b") Nb | Nest(u)
type rec g<_> = Gi(int): g<int> | Gb(bool): g<bool> | Gt(g<int>, g<bool>): g<int> | Ga: g<'a>
type gi = g<int>
type rec h<_> = Hi(int): h<int> | Hb(bool): h<bool> | Hs(string): h<bool>
type hi = h<int>
type hb = h<bool>
type gb = g<bool>
type e = ..
type e += X | Y(bool)
type tags = [#a | #c]
type sub = S0 | S1(bool)
type sup = | ...sub | S2(int)
"#;

#[derive(Clone, Debug)]
enum Type {
    Bool,
    Int,
    Char,
    String,
    Float,
    Bigint,
    Unit,
    Option(Box<Type>),
    List(Box<Type>),
    Array(Box<Type>),
    Dict(Box<Type>),
    Tuple(Vec<Type>),
    /// A name, and what it stands for.
    Named(&'static str),
    /// How the type is written.
    Tags(&'static str),
    OpenTags,
}

/// A polymorphic variant: closed, with tags that may be there, with some that
/// must, and open.
const TAGS: [&str; 4] = [
    "[#a | #b(int) | #c | #1 | #d(bool)]",
    "[< #a | #b(int) | #c | #1 | #d(bool)]",
    "[< #a | #b(int) | #c | #1 | #d(bool) > #a #c]",
    "[> #a | #b(int) | #c | #1 | #d(bool)]",
];

/// A constructor and its arguments; `{`: an inline record.
fn constructors(name: &str) -> Vec<(&'static str, Vec<Type>)> {
    use Type::*;
    match name {
        "v" | "rv" => vec![
            ("A", vec![]),
            ("B", vec![Bool]),
            ("C", vec![Int, String]),
            ("D", vec![]),
            ("E{", vec![Bool, Int]),
        ],
        "w" => vec![
            ("P", vec![Named("v")]),
            ("Q", vec![]),
            ("R", vec![Named("w2")]),
        ],
        "w2" => vec![("S", vec![]), ("T", vec![Named("w")])],
        "many" => vec![
            ("M0", vec![]),
            ("M1", vec![]),
            ("M2", vec![]),
            ("M3", vec![]),
            ("M4", vec![Bool]),
            ("M5", vec![]),
            ("M6", vec![Named("many")]),
        ],
        "u" => vec![
            ("Ua", vec![]),
            ("Uone", vec![]),
            ("Unull", vec![]),
            ("Us", vec![String]),
            ("Un", vec![Float]),
        ],
        "t" => vec![("Yes", vec![]), ("Ans", vec![Bool]), ("Text", vec![String])],
        "n" => vec![("Nb", vec![]), ("Nest", vec![Named("u")])],
        "gi" => vec![
            ("Gi", vec![Int]),
            ("Gt", vec![Named("gi"), Named("gb")]),
            ("Ga", vec![]),
        ],
        "hi" => vec![("Hi", vec![Int])],
        "hb" => vec![("Hb", vec![Bool]), ("Hs", vec![String])],
        "gb" => vec![("Gb", vec![Bool]), ("Ga", vec![])],
        "e" => vec![("X", vec![]), ("Y", vec![Bool])],
        "sup" => vec![
            ("S0", vec![]),
            ("S1", vec![Bool]),
            ("S2", vec![Int]),
            ("...sub", vec![]),
        ],
        _ => vec![],
    }
}

/// The fields of `wide`.
fn wide() -> [(&'static str, Type); 4] {
    [
        ("p", Type::Option(Box::new(Type::Int))),
        ("q", Type::Int),
        ("s", Type::Bool),
        ("t", Type::Int),
    ]
}

struct Gen {
    random: Random,
    names: u32,
    /// Inside a dict pattern, where a spread of a variant is refused.
    in_dict: bool,
    /// Only what the walk of the new checker types.
    plain: bool,
    /// The variables of the case being written.
    bound: Vec<String>,
}

impl Gen {
    fn ty(&mut self, depth: u32) -> Type {
        use Type::*;
        let tags = Tags(self.random.pick(&TAGS));
        let flat = [Bool, Int, Char, String, Float, Bigint, Unit, tags];
        if depth > 2 || self.random.below(4) == 0 {
            return flat[self.random.below(flat.len())].clone();
        }
        let maybe = |ty| Option(Box::new(ty));
        match self.random.below(28) {
            22 => Named("wide"),
            23 => Tuple(vec![Named("wide"), Int]),
            24 => Tuple(vec![maybe(Named("wide")), Dict(Box::new(Int)), Int]),
            25 => Dict(Box::new(Int)),
            26 => Tuple(vec![Named("gi"), Dict(Box::new(Int))]),
            27 => Tuple(vec![Dict(Box::new(Named("num"))), Named("gb")]),
            20 => Dict(Box::new(self.ty(2))),
            21 => Tuple(vec![Dict(Box::new(Int)), Named("flag")]),
            16 | 17 => Tuple(vec![maybe(Int), maybe(Int)]),
            18 => Tuple(vec![Named("v"), maybe(Named("v")), Int]),
            0 | 1 => Option(Box::new(self.ty(depth + 1))),
            2 => List(Box::new(self.ty(depth + 1))),
            3 => Array(Box::new(self.ty(depth + 1))),
            4 => Dict(Box::new(self.ty(depth + 1))),
            5..=7 => Tuple(
                (0..2 + self.random.below(2))
                    .map(|_| self.ty(depth + 1))
                    .collect(),
            ),
            8 if depth == 0 => OpenTags,
            _ => Named(self.random.pick(&[
                "v", "w", "many", "r", "num", "flag", "pair", "rv", "u", "t", "n", "e", "v", "gi",
                "gb", "hi", "hb", "sup",
            ])),
        }
    }

    fn list(&mut self, types: &[Type], depth: u32) -> Vec<String> {
        types
            .iter()
            .map(|ty| {
                let part = self.pattern(ty, depth + 1);
                // `...sub` in an array or a list would be the spread of one.
                if part.starts_with("...") {
                    format!("({part})")
                } else {
                    part
                }
            })
            .collect()
    }

    /// A pattern of the type, that binds nothing but by an alias.
    fn pattern(&mut self, ty: &Type, depth: u32) -> String {
        match if depth == 0 {
            1 + self.random.below(20)
        } else {
            self.random.below(12)
        } {
            0 | 1 => return "_".to_string(),
            2 if depth < 5 => {
                let bound = self.bound.len();
                let sides = [self.pattern(ty, depth + 2), self.pattern(ty, depth + 2)];
                // A name must be bound on both sides.
                if self.bound.len() == bound {
                    return format!("({} | {})", sides[0], sides[1]);
                }
                return sides.into_iter().next().unwrap();
            }
            3 if depth < 2 => {
                let inner = self.pattern(ty, depth + 1);
                self.names += 1;
                let name = format!("x{}", self.names);
                self.bound.push(name.clone());
                return if inner == "_" {
                    name
                } else {
                    format!("({inner} as {name})")
                };
            }
            _ => {}
        }
        if depth > 5 {
            return "_".to_string();
        }
        self.head(ty, depth)
    }

    fn head(&mut self, ty: &Type, depth: u32) -> String {
        match ty {
            Type::Bool => self.random.pick(&["true", "false"]).to_string(),
            Type::Int => self
                .random
                .pick(&[
                    "0",
                    "1",
                    "2",
                    "-1",
                    "3",
                    "1000",
                    "1_000",
                    "0x3e8",
                    "0XF",
                    "0o17",
                    "0b1111",
                    "0 .. 1",
                    "2 .. 5",
                    "0 .. 2",
                    "1 .. 5",
                    "-3 .. 1",
                    "2147483647",
                    "-2147483648",
                ])
                .to_string(),
            Type::Char => self
                .random
                .pick(&[
                    "'a'",
                    "'b'",
                    "'\\x61'",
                    "'a' .. 'c'",
                    "'b' .. 'z'",
                    "'\\x00'",
                    "'\\u{61}'",
                    "'\\n'",
                    "'\\x0A'",
                ])
                .to_string(),
            Type::String => self
                .random
                .pick(&[
                    r#""""#,
                    r#""a""#,
                    r#""\x61""#,
                    r#""\u0061""#,
                    r#""\u{61}""#,
                    r#""*""#,
                    r#""b""#,
                    "\"\u{1F600}\"",
                    r#""\n""#,
                    r#""\x0a""#,
                    "\"\u{e9}\"",
                    r#""\u00e9""#,
                    "`a`",
                ])
                .to_string(),
            Type::Float => self
                .random
                .pick(&[
                    "0.0", "-0.0", "1.0", "1.", "1e0", "1e400", "1e500", "2.5", "2.50", "1_0.5",
                    "10.5", "3.0", "0x10.0", "16.", "0x1p3", "8.0",
                ])
                .to_string(),
            Type::Bigint => self
                .random
                .pick(&[
                    "0n", "-0n", "1n", "-1n", "10n", "1_0n", "010n", "22n", "333n",
                ])
                .to_string(),
            Type::Unit => "()".to_string(),
            Type::Option(ty) => match self.random.below(3) {
                0 => "None".to_string(),
                _ => format!("Some({})", self.pattern(ty, depth + 1)),
            },
            Type::List(ty) => {
                let count = self.random.below(3);
                let mut parts = self.list(&vec![(**ty).clone(); count], depth);
                if self.random.below(2) == 0 {
                    parts.push("..._".to_string());
                }
                format!("list{{{}}}", parts.join(", "))
            }
            Type::Array(ty) => {
                let count = self.random.below(4);
                format!(
                    "[{}]",
                    self.list(&vec![(**ty).clone(); count], depth).join(", ")
                )
            }
            Type::Dict(ty) => {
                let around = std::mem::replace(&mut self.in_dict, true);
                let mut parts = Vec::new();
                for key in ["k", "l", "m"] {
                    match self.random.below(5) {
                        0 => parts.push(format!("\"{key}\": {}", self.pattern(ty, depth + 1))),
                        1 => parts.push(format!("\"{key}\": ?None")),
                        2 => {
                            parts.push(format!("\"{key}\": ?Some({})", self.pattern(ty, depth + 1)))
                        }
                        _ => {}
                    }
                }
                if self.random.below(2) == 0 {
                    parts.reverse();
                }
                self.in_dict = around;
                format!("dict{{{}}}", parts.join(", "))
            }
            Type::Tuple(types) => format!("({})", self.list(types, depth).join(", ")),
            Type::Named("num") => self.pattern(&Type::Int, depth),
            Type::Named("flag") => self.pattern(&Type::Bool, depth),
            Type::Named("pair") => {
                self.pattern(&Type::Tuple(vec![Type::Bool, Type::Named("v")]), depth)
            }
            Type::Named("wide") => {
                let fields = self.some_fields(&wide(), None, depth);
                format!("{{{}}}", fields.join(", "))
            }
            Type::Named("r") => {
                let mut fields = Vec::new();
                if self.random.below(2) == 0 {
                    fields.push(format!("a: {}", self.pattern(&Type::Bool, depth + 1)));
                }
                if self.random.below(2) == 0 {
                    fields.push(format!(
                        "b: {}",
                        self.pattern(&Type::Option(Box::new(Type::Int)), depth + 1)
                    ));
                }
                match self.random.below(4) {
                    0 => fields.push(format!("c: {}", self.pattern(&Type::Named("v"), depth + 1))),
                    1 => fields.push("c: ?None".to_string()),
                    _ => {}
                }
                match self.random.below(5) {
                    0 => fields.push(format!(
                        "d: {}",
                        self.pattern(&Type::Option(Box::new(Type::Bool)), depth + 1)
                    )),
                    1 => fields.push("d: ?None".to_string()),
                    _ => {}
                }
                if self.random.below(3) == 0 {
                    fields.reverse();
                }
                if fields.is_empty() {
                    "{a: _}".to_string()
                } else {
                    format!("{{{}}}", fields.join(", "))
                }
            }
            Type::Named(name) => {
                let mut all = constructors(name);
                all.retain(|(name, _)| !self.in_dict || !name.starts_with("..."));
                let (name, types) = all[self.random.below(all.len())].clone();
                let parts = self.list(&types, depth);
                match name.strip_suffix('{') {
                    Some(name) if !self.plain => {
                        format!("{name}({{x: {}, y: {}}})", parts[0], parts[1])
                    }
                    Some(name) => format!("{name}({}, {})", parts[0], parts[1]),
                    None if parts.is_empty() => name.to_string(),
                    None => format!("{name}({})", parts.join(", ")),
                }
            }
            Type::Tags(_) | Type::OpenTags => match self.random.below(6) {
                5 => "#...tags".to_string(),
                0 => "#a".to_string(),
                1 => format!("#b({})", self.pattern(&Type::Int, depth + 1)),
                2 => "#c".to_string(),
                3 => "#1".to_string(),
                _ => format!("#d({})", self.pattern(&Type::Bool, depth + 1)),
            },
        }
    }

    /// Some of the fields in any order, at least one; with `bound` that one has
    /// the pattern given.
    fn some_fields(
        &mut self,
        fields: &[(&str, Type)],
        bound: Option<(usize, String)>,
        depth: u32,
    ) -> Vec<String> {
        let least = self.random.below(fields.len());
        let mut out = Vec::new();
        for (at, (field, ty)) in fields.iter().enumerate() {
            let pattern = match &bound {
                Some((place, pattern)) if *place == at => pattern.clone(),
                Some(_) if self.random.below(2) == 0 => continue,
                None if at != least && self.random.below(2) == 0 => continue,
                _ => self.pattern(ty, depth + 1),
            };
            let place = self.random.below(out.len() + 1);
            out.insert(place, format!("{field}: {pattern}"));
        }
        out
    }

    /// A pattern that binds `name`, an int, somewhere.
    fn binding(&mut self, ty: &Type, name: &str) -> Option<String> {
        Some(match ty {
            Type::Int => match self.random.below(3) {
                0 => format!("({} as {name})", self.head(&Type::Int, 5)),
                _ => name.to_string(),
            },
            Type::Option(ty) => format!("Some({})", self.binding(ty, name)?),
            Type::List(ty) => format!("list{{{}, ..._}}", self.binding(ty, name)?),
            Type::Array(ty) => format!("[_, {}]", self.binding(ty, name)?),
            Type::Dict(ty) => {
                let around = std::mem::replace(&mut self.in_dict, true);
                let value = self.binding(ty, name);
                let keys = ["\"k\"", "\"l\"", "\"m\""];
                let at = self.random.below(keys.len());
                let bound = value.map(|value| match self.random.below(4) {
                    0 => (at, format!("?Some({value})")),
                    _ => (at, value),
                });
                let entries = keys.map(|key| (key, (**ty).clone()));
                let entries = bound.map(|bound| self.some_fields(&entries, Some(bound), 3));
                self.in_dict = around;
                format!("dict{{{}}}", entries?.join(", "))
            }
            Type::Named("wide") => {
                let at = [0, 1, 3][self.random.below(3)];
                let value = self.binding(&wide()[at].1, name)?;
                let fields = self.some_fields(&wide(), Some((at, value)), 3);
                format!("{{{}}}", fields.join(", "))
            }
            Type::Named("num") => self.binding(&Type::Int, name)?,
            Type::Named("r") => format!(
                "{{b: {}}}",
                self.binding(&Type::Option(Box::new(Type::Int)), name)?
            ),
            Type::Named("v" | "rv") => match self.random.below(2) {
                0 => format!("C({name}, {})", self.pattern(&Type::String, 5)),
                _ if self.plain => format!("E({}, {name})", self.head(&Type::Bool, 5)),
                _ => format!("E({{x: {}, y: {name}}})", self.head(&Type::Bool, 5)),
            },
            Type::Tags(_) | Type::OpenTags => format!("#b({name})"),
            Type::Tuple(types) => {
                let start = self.random.below(types.len());
                let at = (start..types.len()).chain(0..start);
                let (at, bound) = at
                    .into_iter()
                    .find_map(|at| Some((at, self.binding(&types[at], name)?)))?;
                let mut parts = self.list(types, 3);
                parts[at] = bound;
                format!("({})", parts.join(", "))
            }
            _ => return None,
        })
    }

    fn text(ty: &Type) -> String {
        match ty {
            Type::Bool => "bool".to_string(),
            Type::Int => "int".to_string(),
            Type::Char => "char".to_string(),
            Type::String => "string".to_string(),
            Type::Float => "float".to_string(),
            Type::Bigint => "bigint".to_string(),
            Type::Unit => "unit".to_string(),
            Type::Option(ty) => format!("option<{}>", Self::text(ty)),
            Type::List(ty) => format!("list<{}>", Self::text(ty)),
            Type::Array(ty) => format!("array<{}>", Self::text(ty)),
            Type::Dict(ty) => format!("dict<{}>", Self::text(ty)),
            Type::Tuple(types) => format!(
                "({})",
                types.iter().map(Self::text).collect::<Vec<_>>().join(", ")
            ),
            Type::Named(name) => name.to_string(),
            Type::Tags(text) => text.to_string(),
            Type::OpenTags => "_".to_string(),
        }
    }

    fn switch(&mut self, at: usize) -> String {
        let ty = self.ty(0);
        let ty = if self.plain { plain(ty) } else { ty };
        let count = 1 + self.random.below(7);
        let guarded = self.random.below(20) == 0;
        // A dict in the counterexample and a guard: warning 8 without a text.
        let dict = matches!(&ty, Type::Dict(_))
            || matches!(&ty, Type::Tuple(types) if matches!(types[0], Type::Dict(_)));
        let text = Self::text(&ty);
        let mut out = if self.plain {
            // A constraint is not typed yet; a field's type is known too.
            format!("type i{at} = {{v{at}: {text}}}\nlet f{at} = i =>\n  switch i.v{at} {{\n")
        } else {
            format!("let f{at} = (value: {text}) =>\n  switch value {{\n")
        };
        for _ in 0..count {
            self.bound.clear();
            let ambiguous = (self.random.below(3) == 0).then(|| {
                let before = (self.names, self.bound.len());
                let mut sides = Vec::new();
                for _ in 0..2 + self.random.below(3) / 2 {
                    sides.push(self.binding(&ty, "z")?);
                }
                // Nothing else is bound in one side only.
                (before == (self.names, self.bound.len())).then(|| sides.join(" | "))
            });
            let (pattern, variable) = match ambiguous.flatten() {
                Some(pattern) => (pattern, true),
                None => {
                    self.bound.clear();
                    (self.pattern(&ty, 0), false)
                }
            };
            let guard = match self.random.below(if guarded {
                1
            } else if variable || dict {
                2
            } else {
                6
            }) {
                0 if self.plain && variable => " if k(z)".to_string(),
                0 if self.plain && !self.bound.is_empty() => format!(" if k({})", self.bound[0]),
                0 if variable => " if z > 1".to_string(),
                0 if !self.bound.is_empty() => format!(" if Obj.magic({})", self.bound[0]),
                0 => " if g()".to_string(),
                _ => String::new(),
            };
            out += &format!("  | {pattern}{guard} => 0\n");
        }
        if matches!(ty, Type::OpenTags) && self.random.below(2) == 0 {
            out += "  | _ => 0\n";
        }
        out + "  }\n"
    }
}

/// Unit `seed`: `count` matches, over types of its own or of [`TYPES`].
pub(super) fn unit(seed: u64, count: usize) -> String {
    let mut generator = Gen {
        random: Random::new(seed),
        names: 0,
        in_dict: false,
        plain: false,
        bound: Vec::new(),
    };
    let types = if seed % 2 == 0 {
        "open ExhaustTypes\n"
    } else {
        TYPES
    };
    let mut out = format!("{types}@val external g: unit => bool = \"g\"\n");
    for at in 0..count {
        out += &generator.switch(at);
    }
    out
}

/// The types of [`plain_unit`], which can be those of the unit `PlainTypes`.
pub(super) const PLAIN_TYPES: &str = r#"type v = A | B(bool) | C(int, string) | D | E(bool, int)
type rec w = P(v) | Q | R(w2) and w2 = S | T(w)
type rec many = M0 | M1 | M2 | M3 | M4(bool) | M5 | M6(many)
type wide = {p: option<int>, q: int, s: bool, t: int}
type r = {a: bool, b: option<int>, c?: v, d?: option<bool>}
type num = int
type flag = bool
type pair = (flag, v)
@unboxed type u = | @as("a") Ua | @as(1) Uone | @as(null) Unull | Us(string) | Un(float)
@unboxed type t = | @as(true) Yes | Ans(flag) | Text(string)
@unboxed type n = | @as("b") Nb | Nest(u)
@typeOf("boolean") type truth
@unboxed type o = | @as(true) On | Truth(truth)
let g = () => true
let k = _ => true
"#;

/// The type without what the walk does not type yet: dicts, tags, and variants
/// with a spread, an inline record or a type of their own a constructor.
fn plain(ty: Type) -> Type {
    match ty {
        Type::Option(ty) => Type::Option(Box::new(plain(*ty))),
        Type::List(ty) => Type::List(Box::new(plain(*ty))),
        Type::Array(ty) | Type::Dict(ty) => Type::Array(Box::new(plain(*ty))),
        Type::Tuple(types) => Type::Tuple(types.into_iter().map(plain).collect()),
        Type::Tags(_) | Type::OpenTags => Type::Named("w"),
        Type::Named(
            "v" | "w" | "many" | "wide" | "r" | "num" | "flag" | "pair" | "u" | "t" | "n",
        ) => ty,
        Type::Named(_) => Type::Named("many"),
        Type::Bool
        | Type::Int
        | Type::Char
        | Type::String
        | Type::Float
        | Type::Bigint
        | Type::Unit => ty,
    }
}

/// Unit `seed` of `count` matches that the walk of the new checker types, over
/// types of its own or of the unit `PlainTypes`.
pub(super) fn plain_unit(seed: u64, count: usize) -> String {
    let mut generator = Gen {
        random: Random::new(seed),
        names: 0,
        in_dict: false,
        plain: true,
        bound: Vec::new(),
    };
    let mut out = match seed % 2 {
        0 => PLAIN_TYPES.to_string(),
        _ => {
            let names = [
                "v", "w", "many", "wide", "r", "num", "flag", "pair", "u", "t", "n",
            ];
            let types = names.map(|name| format!("type {name} = PlainTypes.{name}\n"));
            types.concat() + "let g = () => true\nlet k = _ => true\n"
        }
    };
    for at in 0..count {
        out += &generator.switch(at);
    }
    out
}
