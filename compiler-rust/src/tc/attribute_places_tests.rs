//! Every place a warning attribute can stand in, for both checkers against OCaml.
//!
//! The places are those where OCaml calls `Builtin_attributes.warning_scope`
//! (compiler/ml/typemod.ml, typedecl.ml, typecore.ml, typetexp.ml), and a few where it
//! does not, as an `open` in a function. The scopes of the new checker have a longer
//! table in `attribute_tests`.

use super::attribute_tests::rows_of;
use super::decl_oracle::{Library, NewSide, old_options, parsed_for_a_build, unit_of};
use super::unit::Unit;
use crate::diagnostics::WarningConfig;
use crate::driver::{CompilerOptions, compile_source_in_process};

const PRELUDE: &str = "@deprecated(\"d\") type old = int\nmodule D = {@deprecated(\"i\") module I = {let q = 1; type t0 = int}}\nexternal ignore: 'a => unit = \"%ignore\"; external \\\"+\": ('a, 'a) => 'a = \"%add\"";

/// What stands before the program, on the last line of the prelude: nothing, and what sets
/// every warning in a scope that ends there. OCaml's rows are the same after each.
const BEFORE: &[&str] = &[
    "",
    "; module type Before = {@@warning(\"-a\"); let v: old}",
    "; module Before = {@@warning(\"-a\"); let v: old = 1}",
    "; module type Before = {@@warnerror(\"+a\"); let v: int}",
    "; module Before = {@@warnerror(\"+a\"); let v = 1}",
    "; let before = () => {module M: {@@warning(\"-a\"); let v: old} = {let v = 1}; M.v}",
];

/// The attributes written in the place of `§`, or of `§@` as ones that stand alone.
const ATTRIBUTES: [&str; 4] = [
    "@warning(\"-3\")",
    "@warnerror(\"+3\")",
    "@ppwarning(\"p\")",
    "",
];

/// A name, a program, and for each of [`ATTRIBUTES`] what OCaml printed with every
/// warning on but 102: the number, `!` for an error, and the place.
#[rustfmt::skip]
const PLACES: &[(&str, &str, [&str; 4])] = &[
    ("psig_value", "module type S = {\n§ let x: old\n}", ["", "3!@5:25-27", "22@5:12-14 3@5:24-26", "3@5:9-11"]),
    ("psig_module", "module type S = {\n§ module M: {let x: old}\n}", ["", "3!@5:36-38", "22@5:12-14 3@5:35-37", "3@5:20-22"]),
    ("psig_module_alias", "module type S = {\n§ module M = D.I\n}", ["", "3!@-", "22@5:12-14 3@-", "3@-"]),
    ("psig_modtype", "module type S = {\n§ module type M = {let x: old}\n}", ["", "3!@5:42-44", "22@5:12-14 3@5:41-43", "3@5:26-28"]),
    ("psig_include", "module type S = {\n§ include {let x: old}\n}", ["", "3!@5:34-36", "22@5:12-14 3@5:33-35", "3@5:18-20"]),
    ("psig_rec", "module type S = {\n§ module rec M: {let x: old}\n}", ["", "3!@5:40-42", "22@5:12-14 3@5:39-41", "3@5:24-26"]),
    ("psig_open", "module type S = {\n§ open D.I\nlet x: t0\n}", ["", "3!@5:23-25", "22@5:12-14 3@5:22-24", "3@5:7-9"]),
    ("psig_type", "module type S = {\n§ type a = old\n}", ["", "3!@5:27-29", "22@5:12-14 3@5:26-28", "3@5:11-13"]),
    ("psig_exn", "module type S = {\n§ exception E(old)\n}", ["", "3!@5:30-32", "22@5:12-14 3@5:29-31", "3@5:14-16"]),
    ("psig_external", "module type S = {\n§ external e: old = \"e\"\n}", ["", "3!@5:30-32", "22@5:12-14 3@5:29-31", "3@5:14-16"]),
    ("psig_ext", "type t = ..\nmodule type S = {\n§ type t += E(old)\n}", ["", "3!@6:30-32", "22@6:12-14 3@6:29-31", "3@6:14-16"]),
    ("psig_ext_cstr", "type t = ..\nmodule type S = {\ntype t += § E(old)\n}", ["", "3!@6:30-32", "22@6:22-24 3@6:29-31", "3@6:14-16"]),
    ("psig_ext_field", "type t = ..\nmodule type S = {\ntype t += E({§ f: old})\n}", ["", "3!@6:34-36", "22@6:25-27 3@6:33-35", "3@6:18-20"]),
    ("psig_type_cstr", "module type S = {\ntype a = § A(old)\n}", ["", "3!@5:29-31", "22@5:21-23 3@5:28-30", "3@5:13-15"]),
    ("psig_type_field", "module type S = {\ntype a = {§ f: old}\n}", ["", "3!@5:31-33", "22@5:22-24 3@5:30-32", "3@5:15-17"]),
    ("psig_type_field_opt", "module type S = {\ntype a = {§ f?: old}\n}", ["", "3!@5:32-34", "22@5:22-24 3@5:31-33", "3@5:16-18"]),
    ("psig_type_inline", "module type S = {\ntype a = A({§ f: old})\n}", ["", "3!@5:33-35", "22@5:24-26 3@5:32-34", "3@5:17-19"]),
    ("psig_type_and", "module type S = {\ntype rec a = A(b)\n§ and b = old\n}", ["", "3!@6:26-28", "22@6:12-14 3@6:25-27", "3@6:10-12"]),
    ("psig_exn_field", "module type S = {\nexception E({§ f: old})\n}", ["", "3!@5:34-36", "22@5:25-27 3@5:33-35", "3@5:18-20"]),
    ("psig_rec_and", "module type S = {\nmodule rec M: {}\n§ and N: {let x: old}\n}", ["", "3!@6:33-35", "22@6:12-14 3@6:32-34", "3@6:17-19"]),
    ("pmty_sig", "module type S = § {let x: old}", ["", "3!@4:42-44", "22@4:28-30 3@4:41-43", "3@4:26-28"]),
    ("pmty_ident", "module type T0 = {type t}\nmodule D2 = {@deprecated(\"mt\") module type M = {}}\nmodule type S = § T0", ["", "", "22@6:28-30", ""]),
    ("pmty_functor", "module type S = (§ X: {let x: old}) => {}", ["", "3!@4:46-48", "22@4:29-31 3@4:45-47", "3@4:30-32"]),
    ("pmty_functor_res", "module type S = (X: {}) => § {let x: old}", ["", "3!@4:53-55", "22@4:39-41 3@4:52-54", "3@4:37-39"]),
    ("pmty_with", "module type T0 = {type t}\nmodule type S = § (T0 with type t = old)", ["", "3!@5:52-54", "22@5:28-30 3@5:51-53", "3@5:36-38"]),
    ("pmty_typeof", "module type S = § module type of D.I", ["", "3!@4:49-51", "22@4:28-30 3@4:48-50", "3@4:33-35"]),
    ("pmty_typeof_in", "module type S = module type of § D.I", ["", "3!@4:49-51", "22@4:43-45 3@4:48-50", "3@4:33-35"]),
    ("pmty_constraint", "module M: § {let x: old} = {let x = 1}", ["", "3!@4:36-38", "22@4:22-24 3@4:35-37", "3@4:20-22"]),
    ("sig_floating", "module type S = {\n§@\n}\nlet f = (x: old) => x", ["3@7:13-15", "3@7:13-15", "22@5:13-15 3@7:13-15", "3@7:13-15"]),
    ("sig_floating_mod", "module M: {\n§@\n} = {}\nlet f = (x: old) => x", ["3@7:13-15", "3@7:13-15", "22@5:13-15 3@7:13-15", "3@7:13-15"]),
    ("str_floating", "module M = {\n§@\n}\nlet f = (x: old) => x", ["3@7:13-15", "3@7:13-15", "22@5:13-15 3@7:13-15", "3@7:13-15"]),
    ("fun_module", "let g = () => {\nmodule M = {\n§@\n}\n(x: old) => x\n}", ["3@8:5-7", "3@8:5-7", "22@6:13-15 3@8:5-7", "3@8:5-7"]),
    ("pstr_module", "§ module M = {let x: old = 1}", ["", "3!@4:37-39", "22@4:12-14 3@4:36-38", "3@4:21-23"]),
    ("pstr_module_con", "§ module M: {let x: old} = {let x = 1}", ["", "3!@4:36-38", "22@4:12-14 3@4:35-37", "3@4:20-22"]),
    ("pstr_rec", "§ module rec M: {let x: old} = {let x: old = 1}", ["", "3!@4:40-42 3!@4:55-57", "22@4:12-14 3@4:39-41 22@4:12-14 3@4:54-56", "3@4:24-26 3@4:39-41"]),
    ("rec_and", "module rec M: {} = {}\n§ and N: {let x: old} = {let x = 1}", ["", "3!@5:33-35", "22@5:12-14 3@5:32-34 22@5:12-14", "3@5:17-19"]),
    ("pstr_include", "§ include {let x: old = 1}", ["", "3!@4:34-36", "22@4:12-14 3@4:33-35", "3@4:18-20"]),
    ("pstr_modtype", "§ module type M = {let x: old}", ["", "3!@4:42-44", "22@4:12-14 3@4:41-43", "3@4:26-28"]),
    ("pmod_struct", "module M = § {let x: old = 1}", ["", "3!@4:37-39", "22@4:23-25 3@4:36-38", "3@4:21-23"]),
    ("pmod_apply", "module F0 = (X: {type t}) => {let z = 1}\nmodule M = F0(§ {type t = old})", ["", "3!@5:42-44", "22@5:26-28 3@5:41-43", "3@5:26-28"]),
    ("pmod_functor", "module M = (§ X: {let x: old}) => {}", ["", "3!@4:41-43", "22@4:24-26 3@4:40-42", "3@4:25-27"]),
    ("let_module", "let f = () => {\n§ module M = {let x: old = 1}\nM.x\n}", ["3@5:35-37", "3@5:37-39", "3@5:36-38", "3@5:21-23"]),
    ("let_open", "let f = () => {\n§ open D.I\nq\n}", ["3@5:21-23", "3@5:23-25", "3@5:22-24", "3@5:7-9"]),
    ("let_exn", "let f = () => {\n§ exception E(old)\n1\n}", ["38@5:16-31", "3!@5:30-32 38@5:18-33", "22@5:12-14 3@5:29-31 38@5:17-32", "3@5:14-16 38@5:2-17"]),
    ("pstr_open", "§ open D.I\nlet z = q", ["", "3!@4:23-25", "22@4:12-14 3@4:22-24", "3@4:7-9"]),
    ("pstr_exn", "§ exception E(old)", ["", "3!@4:30-32", "22@4:12-14 3@4:29-31", "3@4:14-16"]),
    ("pstr_ext", "type t = ..\n§ type t += E(old)", ["", "3!@5:30-32", "22@5:12-14 3@5:29-31", "3@5:14-16"]),
    ("pstr_ext_cstr", "type t = ..\ntype t += § E(old)", ["", "3!@5:30-32", "22@5:22-24 3@5:29-31", "3@5:14-16"]),
    ("pstr_exn_rebind", "module D3 = {@deprecated(\"e\") exception X}\n§ exception E = D3.X", ["", "", "22@5:12-14", ""]),
    ("pstr_ext_rebind", "type t = ..\nmodule D3 = {type t += @deprecated(\"e\") X}\ntype t += § E = D3.X", ["", "", "22@6:22-24", ""]),
    ("prim", "§ external e: old = \"e\"", ["", "3!@4:30-32", "22@4:12-14 3@4:29-31", "3@4:14-16"]),
    ("type", "§ type a = old", ["", "3!@4:27-29", "22@4:12-14 3@4:26-28", "3@4:11-13"]),
    ("type_and", "type rec a = A(b)\n§ and b = old", ["", "3!@5:26-28", "22@5:12-14 3@5:25-27", "3@5:10-12"]),
    ("type_cstr", "type a = § A(old)", ["", "3!@4:29-31", "22@4:21-23 3@4:28-30", "3@4:13-15"]),
    ("type_gadt", "type rec a = § A(old): a", ["", "3!@4:33-35", "22@4:25-27 3@4:32-34", "3@4:17-19"]),
    ("type_field", "type a = {§ f: old}", ["", "3!@4:31-33", "22@4:22-24 3@4:30-32", "3@4:15-17"]),
    ("type_field_opt", "type a = {§ f?: old}", ["", "3!@4:32-34", "22@4:22-24 3@4:31-33", "3@4:16-18"]),
    ("type_inline", "type a = A({§ f: old})", ["", "3!@4:33-35", "22@4:24-26 3@4:32-34", "3@4:17-19"]),
    ("exn_field", "exception E({§ f: old})", ["", "3!@4:34-36", "22@4:25-27 3@4:33-35", "3@4:18-20"]),
    ("ext_field", "type t = ..\ntype t += E({§ f: old})", ["", "3!@5:34-36", "22@5:25-27 3@5:33-35", "3@5:18-20"]),
    ("pack", "module type S2 = {let x: int}\nlet f = () => module(§ {let x: old = 1}: S2)", ["", "3!@5:47-49", "22@5:33-35 3@5:46-48", "3@5:31-33"]),
    ("expr", "let f = x => § (x: old)", ["", "3!@4:35-37", "22@4:25-27 3@4:34-36", "3@4:19-21"]),
    ("poly_type", "let f: § old = 1", ["", "3!@4:25-27", "22@4:19-21 3@4:24-26", "3@4:9-11"]),
    ("eval", "§ (1: old)->ignore", ["", "3!@4:22-24", "22@4:12-14 3@4:21-23", "3@4:6-8"]),
    ("poly_row", "type a = [§ #A(old)]", ["", "3!@4:31-33", "22@4:22-24 3@4:30-32", "3@4:15-17"]),
    ("obj_field", "type a = {§ \"f\": old}", ["", "3!@4:33-35", "22@4:22-24 3@4:32-34", "3@4:17-19"]),
    ("arrow_arg", "type a = (§ ~x: old) => int", ["3@4:30-32", "3@4:32-34", "3@4:31-33", "3@4:16-18"]),
    ("let", "§ let x: old = 1", ["", "3!@4:25-27", "3@4:24-26 22@4:12-14", "3@4:9-11"]),
    ("let_in", "let f = () => {\n§ let x: old = 1\nx\n}", ["", "3!@5:25-27", "3@5:24-26 22@5:12-14", "3@5:9-11"]),
    ("let_rec_and", "let rec f = () => g()\n§ and g = () => (1: old)", ["", "3!@5:36-38", "22@5:12-14 3@5:35-37", "3@5:20-22"]),
    ("case", "let f = x => switch x {| § (y: old) => y}", ["", "3!@4:47-49", "22@4:37-39 3@4:46-48", "3@4:31-33"]),
    ("param", "let f = (§ x: old) => x", ["", "3!@4:30-32", "22@4:21-23 3@4:29-31", "3@4:14-16"]),
    ("param_label", "let f = (§ ~x: old) => x", ["", "3!@4:31-33", "22@4:21-23 3@4:30-32", "3@4:15-17"]),
    ("pat_let", "let § (x: old) = 1", ["", "3!@4:26-28", "22@4:16-18 3@4:25-27", "3@4:10-12"]),
    ("pat_tuple", "let f = ((§ (x: old), y)) => x + y", ["", "3!@4:32-34", "22@4:22-24 3@4:31-33", "3@4:16-18"]),
    ("pat_or", "let f = x => switch x {| § (1: old) | 2 => 1 | _ => 2}", ["", "3!@4:47-49", "22@4:37-39 3@4:46-48", "3@4:31-33"]),
    ("pat_field", "type r = {a: int}\nlet f = ({a: § (x: old)}) => x", ["", "3!@5:35-37", "22@5:25-27 3@5:34-36", "3@5:19-21"]),
    ("pat_catch", "let f = () => try 1 catch {| § Failure((_: string)) => (1: old)}", ["3@4:73-75", "3@4:75-77", "22@4:41-43 3@4:74-76", "3@4:59-61"]),
    ("attr_switch", "let f = x => § switch x {| (y: old) => y}", ["", "3!@4:47-49", "22@4:25-27 3@4:46-48", "3@4:31-33"]),
    ("pat_record_field_after", "type rb<'a> = {b: 'a}\nlet f = x => switch x {| ({b: § _}, (_: old)) => 1}", ["3@5:54-56", "3@5:56-58", "22@5:42-44 3@5:55-57", "3@5:40-42"]),
    ("pat_record_field_later", "type r2<'a, 'c> = {b: 'a, c: 'c}\nlet f = x => switch x {| {b: § _, c: (_: old)} => 1}", ["", "3!@5:57-59", "22@5:41-43 3@5:56-58", "3@5:41-43"]),
    ("pat_record_own_after", "type rb<'a> = {b: 'a}\nlet f = x => switch x {| (§ {b: _}, (_: old)) => 1}", ["", "3!@5:56-58", "22@5:38-40 3@5:55-57", "3@5:40-42"]),
    ("pat_record_in_field", "type r2<'a, 'c> = {b: 'a, c: 'c}\nlet f = x => switch x {| {b: {b: § _, c: _}, c: (_: old)} => 1}", ["3@5:66-68", "3@5:68-70", "22@5:45-47 3@5:67-69", "3@5:52-54"]),
    ("let_record_in", "type rb<'a> = {b: 'a}\nlet f = r => {\n§ let {b} = {b: (r: old)}\nb\n}", ["", "3!@6:36-38", "22@6:12-14 3@6:35-37", "3@6:20-22"]),
    ("pat_two_then_after", "let f = x => switch x {| (§ _, @warning(\"-9\") _) => (1: old)}", ["3@4:70-72", "3@4:72-74", "22@4:38-40 3@4:71-73", "3@4:56-58"]),
    ("pat_or_two_then_after", "let f = x => switch x {| ((§ 1, @warning(\"-9\") _) | (2, (_: old))) => 1 | _ => 2}", ["3@4:74-76", "3@4:76-78", "22@4:39-41 3@4:75-77", "3@4:60-62"]),
    ("pat_record_end_of_let", "type rb<'a> = {b: 'a}\nlet f = x => {\nlet {b: § _} = x\n(1: old)\n}", ["3@7:5-7", "3@7:5-7", "22@6:20-22 3@7:5-7", "3@7:5-7"]),
    ("rec_transition", "§ @warning(\"+3\") module rec M: {let x: old} = {let x = 1}", ["", "3!@4:55-57", "22@4:12-14 3@4:54-56 22@4:12-14", "3@4:39-41"]),
    ("rec_transition_after", "@warning(\"+3\") § module rec M: {let x: old} = {let x = 1}", ["3@4:53-55", "3!@4:55-57", "22@4:27-29 3@4:54-56 22@4:27-29", "3@4:39-41"]),
    ("approx_open", "module rec M: {\n§ open D.I\nlet x: t0} = {let x = 1}", ["", "3!@5:23-25", "22@5:12-14 3@5:22-24", "3@5:7-9"]),
    ("approx_open_psig", "module type S = {\nmodule rec M: {\n§ open D.I\nlet x: t0}\n}", ["", "3!@6:23-25", "22@6:12-14 3@6:22-24", "3@6:7-9"]),
    ("approx_open_on", "module rec M: {\n§ @warning(\"+3\") open D.I\nlet x: t0} = {let x = 1}", ["", "3!@5:38-40", "22@5:12-14 3@5:37-39", "3@5:22-24"]),
    ("approx_open_on_psig", "module type S = {\nmodule rec M: {\n§ @warning(\"+3\") open D.I\nlet x: t0}\n}", ["", "3!@6:38-40", "22@6:12-14 3@6:37-39", "3@6:22-24"]),
    ("approx_modtype_open", "module rec M: {module type T = {\n§ @warning(\"+3\") open D.I\nlet x: t0}} = {module type T = {let x: int}}", ["", "3!@5:38-40", "22@5:12-14 3@5:37-39", "3@5:22-24"]),
    ("approx_open_22", "module rec M: {\n§ @warning(\"+22\") open D.I\nlet x: t0} = {let x = 1}", ["", "3!@5:39-41", "22@5:12-14 3@5:38-40", "3@5:23-25"]),
    ("unused_param", "let f = (@warning(\"-27\") x, y) => § (1: old)", ["27@4:29", "3!@4:56-58 27@4:29", "22@4:46-48 3@4:55-57 27@4:29", "3@4:40-42 27@4:29"]),
    ("unused_case", "let f = z => switch z {| @warning(\"-27\") Some(x) => § (1: old) | Some(y) => 2 | None => 3}", ["27@4:84 11@4:79-85", "3!@4:74-76 27@4:86 11@4:81-87", "22@4:64-66 3@4:73-75 27@4:85 11@4:80-86", "3@4:58-60 27@4:70 11@4:65-71"]),
    ("partial_let", "let f = () => {\n@warning(\"-8\") let Some(x) = Some(1)\n§ (x: old)\n}", ["", "3!@6:22-24", "22@6:12-14 3@6:21-23", "3@6:6-8"]),
    ("unused_let_on", "@warning(\"-26-27\") let f = () => {\n@warning(\"+26\") let x = 1\n§ (2: old)\n}", ["26@5:21", "3!@6:22-24 26@5:21", "22@6:12-14 3@6:21-23 26@5:21", "3@6:6-8 26@5:21"]),
    ("unused_let_off", "let f = () => {\n@warning(\"-26\") let x = 1\n§ (2: old)\n}", ["", "3!@6:22-24", "22@6:12-14 3@6:21-23", "3@6:6-8"]),
    ("unused_rec", "let f = () => {\n@warning(\"-39\") let rec g = x => x\n§ (g(1): old)\n}", ["", "3!@6:25-27", "22@6:12-14 3@6:24-26", "3@6:9-11"]),
    ("type_binder", "let f = (§ type a, x: old) => x", ["34@4:9-44", "3!@4:38-40 34@4:9-46", "22@4:21-23 3@4:37-39 34@4:9-45", "3@4:22-24 34@4:9-30"]),
    ("type_binder_after", "let f = (§ type a, @warning(\"+3\") type b, x: old) => x", ["3@4:59-61 34@4:9-67 34@4:9-67", "3!@4:61-63 34@4:9-69 34@4:9-69", "22@4:21-23 3@4:60-62 34@4:9-68 34@4:9-68", "3@4:45-47 34@4:9-53 34@4:9-53"]),
    ("psig_module_alias_path", "module D9 = {@deprecated(\"d\") module I = {module J = {}}}\nmodule type S = {\n§ module M = D9.I.J\n}", ["", "3!@-", "22@6:12-14 3@-", "3@-"]),
    ("psig_modtype_name", "module D9 = {@deprecated(\"d\") module I = {module type J = {}}}\nmodule type S = {\n§ module type M = D9.I.J\n}", ["", "3!@6:34-39", "22@6:12-14 3@6:33-38", "3@6:18-23"]),
    ("psig_modtype_attr", "module type S = {\nmodule type M = § {let x: old}\n}", ["", "3!@5:42-44", "22@5:28-30 3@5:41-43", "3@5:26-28"]),
    ("psig_module_attr", "module type S = {\nmodule M: § {let x: old}\n}", ["", "3!@5:36-38", "22@5:22-24 3@5:35-37", "3@5:20-22"]),
    ("psig_in_module", "module type S = {\nmodule M: {\n§ let x: old\nlet y: old}\n}", ["3@7:8-10", "3!@6:25-27 3@7:8-10", "22@6:12-14 3@6:24-26 3@7:8-10", "3@6:9-11 3@7:8-10"]),
    ("psig_in_modtype_type", "module type S = {\nmodule type M = {\n§ type x = old\ntype y = old}\n}", ["3@7:10-12", "3!@6:27-29 3@7:10-12", "22@6:12-14 3@6:26-28 3@7:10-12", "3@6:11-13 3@7:10-12"]),
    ("psig_floating_in_module", "module type S = {\nmodule M: {\n§@\nlet x: old}\nlet y: old\n}", ["3@8:8-10", "3!@7:8-10 3@8:8-10", "22@6:13-15 3@7:8-10 3@8:8-10", "3@7:8-10 3@8:8-10"]),
];

/// Calls `check` with each text, its name and OCaml's rows; panics with what it says.
fn compare(mut check: impl FnMut(&str, &str) -> Option<String>) {
    let mut wrong = Vec::new();
    for (name, program, expected) in PLACES {
        for (attribute, expected) in ATTRIBUTES.iter().zip(expected) {
            let floating = match *attribute {
                "" => String::new(),
                attribute => format!("@{attribute}"),
            };
            let program = program.replace("§@", &floating).replace('§', attribute);
            for before in BEFORE {
                let text = format!("{PRELUDE}{before}\n{program}\n");
                if let Some(found) = check(name, &text)
                    && found != *expected
                {
                    wrong.push(format!("{name}\n{text}  OCaml {expected}\n  found {found}"));
                }
            }
        }
    }
    let count = wrong.len();
    assert!(
        wrong.is_empty(),
        "{count} differ:\n{}",
        wrong[..count.min(8)].join("\n\n")
    );
}

/// The rows of what today's checker prints.
fn printed_rows(text: &str) -> String {
    let mut parts = text.split('\u{1b}');
    let mut plain = parts.next().unwrap().to_string();
    for part in parts {
        plain.push_str(part.split_once('m').unwrap().1);
    }
    assert!(!plain.contains("found a bug"), "{plain}");
    let rows = plain.split("Warning number ").skip(1).map(|report| {
        let (number, report) = report.split_once('\n').unwrap();
        let (_, place) = report
            .lines()
            .next()
            .unwrap()
            .split_once("Case.res")
            .unwrap();
        let error = if number.contains("error") { "!" } else { "" };
        let number = number.split(' ').next().unwrap();
        let place = match place.trim_start_matches(':') {
            "" => "-",
            place => place,
        };
        format!("{number}{error}@{place}")
    });
    rows.collect::<Vec<_>>().join(" ")
}

#[test]
fn todays_checker_reads_every_place() {
    let library = Library::new(&[]);
    let options = CompilerOptions {
        warning_specs: vec!["+a-102".to_string()],
        warning_error_specs: Vec::new(),
        ..old_options()
    };
    compare(|_, text| {
        let registry = &library.registry;
        let compiled =
            compile_source_in_process(text, "Case.res", "Case", &options, registry, false, None);
        Some(match compiled {
            Ok(compiled) => printed_rows(&compiled.warnings),
            Err(error) => printed_rows(&format!("{error:#}")),
        })
    });
}

/// Programs of the table the new checker does not decline: more is a gain.
const CHECKED: u32 = 1_520;

/// The new checker has OCaml's rows, or it declines the unit.
#[test]
fn the_new_checker_reads_every_place_it_checks() {
    let mut warnings = WarningConfig::new();
    warnings.parse("+a-102").expect("a list");
    let mut side = NewSide::new();
    let (mut checked, mut declined) = (0, Vec::new());
    compare(|name, text| {
        let (arena, structure) = parsed_for_a_build(text);
        let unit = Unit {
            warnings: &warnings,
            ..unit_of(&arena, &structure)
        };
        match rows_of(&mut side, &unit) {
            Err(super::Stop::Declined(reason)) => {
                declined.push(format!("{name}: {reason:?}"));
                None
            }
            Err(stop) => Some(format!("{stop:?}")),
            Ok(rows) => {
                checked += 1;
                Some(rows)
            }
        }
    });
    declined.dedup();
    println!("{checked} checked; declined {declined:#?}");
    assert!(
        checked >= CHECKED,
        "{checked} checked; declined {declined:#?}"
    );
}
