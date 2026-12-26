//! The names of the types that a pattern makes (CHECKER_REWRITE 10.29, decision 362):
//! an existential of a constructor and a variable that `reify` takes. Only messages
//! show them. (R6c, slice 3b)

use super::graph::NONE;
use super::name_table::{Name, NameTable};

/// `reified_var_counter` (compiler/ml/ctype.ml:896-927): per item the last number of
/// each base name, and the names given. Two tables by [`Name`], 8 bytes a name of the
/// worker up to the last one asked for; empty until a unit makes such a type.
#[derive(Default)]
pub struct AbstractNames {
    /// By base name: the generation it was last used in, and its number there.
    last: Vec<[u32; 2]>,
    /// By name: the generation it was last given in.
    given: Vec<u32>,
    generation: u32,
    /// Scratch: the text of a name.
    text: String,
}

impl AbstractNames {
    /// `reset_reified_var_counter`, a part of `reset_type_variables`
    /// (compiler/ml/typetexp.ml:213-216). O(1); once in 2^32 the tables.
    pub fn reset(&mut self) {
        self.generation = match self.generation.checked_add(1) {
            Some(next) => next,
            None => {
                self.last.fill([0, 0]);
                self.given.fill(0);
                1
            }
        };
    }

    /// The name of an existential (ctype.ml:966-969): `$a` for the variable `'a`,
    /// `$Constructor` for one without a name. As [`AbstractNames::next`].
    pub fn existential(
        &mut self,
        names: &mut NameTable,
        variable: Option<Name>,
        constructor: Name,
    ) -> Name {
        self.next(names, "$", variable.unwrap_or(constructor))
    }

    /// The name of a type that `reify` makes (ctype.ml:1815-1826): `$'a` for the
    /// variable `'a`, `$0`, `$1`, .. for one without a name.
    pub fn reified(&mut self, names: &mut NameTable, variable: Option<Name>) -> Name {
        match variable {
            Some(name) => self.next(names, "$'", name),
            None => self.next(names, "$", Name(NONE)),
        }
    }

    /// `get_new_abstract_name` of `prefix ^ name` (ctype.ml:908-927): the base itself,
    /// then numbered; one that ends in `$` is numbered from 0. A name given already in
    /// this item, as `$a1` for `'a1` before the second `'a`, is passed over.
    ///
    /// The base and each name tried are interned. An item tries a number of a base once.
    fn next(&mut self, names: &mut NameTable, prefix: &str, name: Name) -> Name {
        use std::fmt::Write;
        if self.generation == 0 {
            self.generation = 1;
        }
        self.text.clear();
        self.text.push_str(prefix);
        if name.0 != NONE {
            self.text.push_str(names.text(name));
        }
        let base = names.intern(&self.text);
        let len = self.text.len();
        let bare = !self.text.ends_with('$');
        let at = base.0 as usize;
        if self.last.len() <= at {
            self.last.resize(at + 1, [0, 0]);
        }
        let mut index = match self.last[at] {
            [generation, last] if generation == self.generation => last + 1,
            _ => 0,
        };
        loop {
            #[cfg(test)]
            super::steps::tick();
            self.text.truncate(len);
            if index != 0 || !bare {
                write!(self.text, "{index}").expect("a string takes all");
            }
            let name = names.intern(&self.text);
            let given = name.0 as usize;
            if self.given.len() <= given {
                self.given.resize(given + 1, 0);
            }
            if self.given[given] != self.generation {
                self.given[given] = self.generation;
                self.last[at] = [self.generation, index];
                return name;
            }
            index += 1;
        }
    }
}

#[cfg(test)]
mod tests {
    use super::super::steps;
    use super::*;

    /// The names of `variables`, `Err` for one that `reify` takes, in one item.
    fn named(
        state: &mut AbstractNames,
        names: &mut NameTable,
        asked: &[Result<&str, &str>],
    ) -> Vec<String> {
        state.reset();
        let mut out = Vec::new();
        for ask in asked {
            let mut variable = |text: &str| (!text.is_empty()).then(|| names.intern(text));
            let name = match ask {
                Ok(text) => {
                    let variable = variable(text);
                    let constructor = names.intern("K");
                    state.existential(names, variable, constructor)
                }
                Err(text) => {
                    let variable = variable(text);
                    state.reified(names, variable)
                }
            };
            out.push(names.text(name).to_string());
        }
        out
    }

    /// OCaml's rule, compiler/ml/ctype.ml:897-927, and a new item that begins anew.
    #[test]
    fn a_name_is_given_once_an_item() {
        let (mut state, mut names) = (AbstractNames::default(), NameTable::default());
        for _ in 0..2 {
            let mut named = |asked: &[_]| named(&mut state, &mut names, asked);
            assert_eq!(named(&[Ok("a"), Ok("a"), Ok("b")]), ["$a", "$a1", "$b"]);
            // The numbered name is taken, in both orders.
            assert_eq!(named(&[Ok("a1"), Ok("a"), Ok("a")]), ["$a1", "$a", "$a2"]);
            assert_eq!(named(&[Ok("a"), Ok("a"), Ok("a1")]), ["$a", "$a1", "$a11"]);
            assert_eq!(named(&[Ok(""), Ok(""), Ok("K")]), ["$K", "$K1", "$K2"]);
            let reified = [Err(""), Err(""), Err("a"), Err("a"), Ok("a")];
            assert_eq!(named(&reified), ["$0", "$1", "$'a", "$'a1", "$a"]);
        }
    }

    /// 1,000 and 10,000 of one base, half of whose numbers are taken: linear.
    #[test]
    fn names_at_ten_thousand() {
        let count = |n: u32| {
            let (mut state, mut names) = (AbstractNames::default(), NameTable::default());
            state.reset();
            let constructor = names.intern("K");
            for at in 1..=n / 2 {
                let taken = names.intern(&format!("a{}", 2 * at));
                state.existential(&mut names, Some(taken), constructor);
            }
            let a = names.intern("a");
            steps::scope(|| {
                for _ in 0..n / 2 {
                    state.existential(&mut names, Some(a), constructor);
                }
            })
        };
        let (small, large) = (count(1_000), count(10_000));
        assert!(small >= 900 && large <= 11 * small, "{small} {large}");
    }
}
