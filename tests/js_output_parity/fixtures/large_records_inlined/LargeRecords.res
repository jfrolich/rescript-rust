@@config({flags: ["-bs-cross-module-opt"]})
// Two branches that build a record are one when the types have the same labels,
// also when a function of another module builds one of them. `o1` and `o2` are
// types of this module, `like1` has the labels of `LargeRecordsLib.t1`.
open LargeRecordsLib
type o1 = {a: int, b: int, r0?: int, r1?: int, r2?: int, r3?: int, r4?: int, r5?: int, r6?: int, r7?: int, r8?: int, r9?: int, r10?: int, r11?: int, r12?: int, r13?: int, r14?: int, r15?: int, r16?: int, r17?: int, r18?: int, r19?: int}
type o2 = {a: int, b: int, s0?: int, s1?: int, s2?: int, s3?: int, s4?: int, s5?: int, s6?: int, s7?: int, s8?: int, s9?: int, s10?: int, s11?: int, s12?: int, s13?: int, s14?: int, s15?: int, s16?: int, s17?: int, s18?: int, s19?: int}
type like1 = {a: int, b: int, p0?: int, p1?: int, p2?: int, p3?: int, p4?: int, p5?: int, p6?: int, p7?: int, p8?: int, p9?: int, p10?: int, p11?: int, p12?: int, p13?: int, p14?: int, p15?: int, p16?: int, p17?: int, p18?: int, p19?: int}
@unboxed type u = Num(float) | Str(string) | Yes | @as(null) Null | Arr(array<int>)
@val external f: int => 'b = "f"
external cast: 'a => 'b = "%identity"

let branch_mk1_mk1 = (c, x) => if c { cast(mk1(x)) } else { cast(mk1(x)) }
let branch_mk1_mk2 = (c, x) => if c { cast(mk1(x)) } else { cast(mk2(x)) }
let branch_mk1_lit1 = (c, x) => if c { cast(mk1(x)) } else { cast(({a: x, b: 1}: t1)) }
let branch_lit1_mk1 = (c, x) => if c { cast(({a: x, b: 1}: t1)) } else { cast(mk1(x)) }
let branch_like1_mk1 = (c, x) => if c { cast(({a: x, b: 1}: like1)) } else { cast(mk1(x)) }
let branch_mk2_lit1 = (c, x) => if c { cast(mk2(x)) } else { cast(({a: x, b: 1}: t1)) }
let branch_o1_mk1 = (c, x) => if c { cast(({a: x, b: 1}: o1)) } else { cast(mk1(x)) }
let branch_o1_mk2 = (c, x) => if c { cast(({a: x, b: 1}: o1)) } else { cast(mk2(x)) }
let branch_o2_mk1 = (c, x) => if c { cast(({a: x, b: 1}: o2)) } else { cast(mk1(x)) }
let branch_o2_mk2 = (c, x) => if c { cast(({a: x, b: 1}: o2)) } else { cast(mk2(x)) }
let branch_o1_o2 = (c, x) => if c { cast(({a: x, b: 1}: o1)) } else { cast(({a: x, b: 1}: o2)) }
let branch_const1_const1 = (c, x) => if c { cast(const1()) } else { cast(const1()) }
let branch_const1_const2 = (c, x) => if c { cast(const1()) } else { cast(const2()) }
let branch_const1_clit1 = (c, x) => if c { cast(const1()) } else { cast(({a: 7, b: 1}: t1)) }
let branch_clike1_const1 = (c, x) => if c { cast(({a: 7, b: 1}: like1)) } else { cast(const1()) }
let branch_const2_clit1 = (c, x) => if c { cast(const2()) } else { cast(({a: 7, b: 1}: t1)) }
let branch_co1_const1 = (c, x) => if c { cast(({a: 7, b: 1}: o1)) } else { cast(const1()) }
let branch_co2_const2 = (c, x) => if c { cast(({a: 7, b: 1}: o2)) } else { cast(const2()) }
let cases_mk1_mk1 = (n, x) => switch n { | 0 => cast(mk1(x)) | 1 => cast(mk1(x)) | _ => f(x) }
let cases_mk1_mk2 = (n, x) => switch n { | 0 => cast(mk1(x)) | 1 => cast(mk2(x)) | _ => f(x) }
let cases_mk1_lit1 = (n, x) => switch n { | 0 => cast(mk1(x)) | 1 => cast(({a: x, b: 1}: t1)) | _ => f(x) }
let cases_lit1_mk1 = (n, x) => switch n { | 0 => cast(({a: x, b: 1}: t1)) | 1 => cast(mk1(x)) | _ => f(x) }
let cases_like1_mk1 = (n, x) => switch n { | 0 => cast(({a: x, b: 1}: like1)) | 1 => cast(mk1(x)) | _ => f(x) }
let cases_mk2_lit1 = (n, x) => switch n { | 0 => cast(mk2(x)) | 1 => cast(({a: x, b: 1}: t1)) | _ => f(x) }
let cases_o1_mk1 = (n, x) => switch n { | 0 => cast(({a: x, b: 1}: o1)) | 1 => cast(mk1(x)) | _ => f(x) }
let cases_o1_mk2 = (n, x) => switch n { | 0 => cast(({a: x, b: 1}: o1)) | 1 => cast(mk2(x)) | _ => f(x) }
let cases_o2_mk1 = (n, x) => switch n { | 0 => cast(({a: x, b: 1}: o2)) | 1 => cast(mk1(x)) | _ => f(x) }
let cases_o2_mk2 = (n, x) => switch n { | 0 => cast(({a: x, b: 1}: o2)) | 1 => cast(mk2(x)) | _ => f(x) }
let cases_o1_o2 = (n, x) => switch n { | 0 => cast(({a: x, b: 1}: o1)) | 1 => cast(({a: x, b: 1}: o2)) | _ => f(x) }
let cases_const1_const1 = (n, x) => switch n { | 0 => cast(const1()) | 1 => cast(const1()) | _ => f(x) }
let cases_const1_const2 = (n, x) => switch n { | 0 => cast(const1()) | 1 => cast(const2()) | _ => f(x) }
let cases_const1_clit1 = (n, x) => switch n { | 0 => cast(const1()) | 1 => cast(({a: 7, b: 1}: t1)) | _ => f(x) }
let cases_clike1_const1 = (n, x) => switch n { | 0 => cast(({a: 7, b: 1}: like1)) | 1 => cast(const1()) | _ => f(x) }
let cases_const2_clit1 = (n, x) => switch n { | 0 => cast(const2()) | 1 => cast(({a: 7, b: 1}: t1)) | _ => f(x) }
let cases_co1_const1 = (n, x) => switch n { | 0 => cast(({a: 7, b: 1}: o1)) | 1 => cast(const1()) | _ => f(x) }
let cases_co2_const2 = (n, x) => switch n { | 0 => cast(({a: 7, b: 1}: o2)) | 1 => cast(const2()) | _ => f(x) }
let default_mk1_mk1 = (n, x) => switch n { | 0 => cast(mk1(x)) | 1 => f(x) | 2 => f(1) | _ => cast(mk1(x)) }
let default_mk1_mk2 = (n, x) => switch n { | 0 => cast(mk1(x)) | 1 => f(x) | 2 => f(1) | _ => cast(mk2(x)) }
let default_mk1_lit1 = (n, x) => switch n { | 0 => cast(mk1(x)) | 1 => f(x) | 2 => f(1) | _ => cast(({a: x, b: 1}: t1)) }
let default_lit1_mk1 = (n, x) => switch n { | 0 => cast(({a: x, b: 1}: t1)) | 1 => f(x) | 2 => f(1) | _ => cast(mk1(x)) }
let default_like1_mk1 = (n, x) => switch n { | 0 => cast(({a: x, b: 1}: like1)) | 1 => f(x) | 2 => f(1) | _ => cast(mk1(x)) }
let default_mk2_lit1 = (n, x) => switch n { | 0 => cast(mk2(x)) | 1 => f(x) | 2 => f(1) | _ => cast(({a: x, b: 1}: t1)) }
let default_o1_mk1 = (n, x) => switch n { | 0 => cast(({a: x, b: 1}: o1)) | 1 => f(x) | 2 => f(1) | _ => cast(mk1(x)) }
let default_o1_mk2 = (n, x) => switch n { | 0 => cast(({a: x, b: 1}: o1)) | 1 => f(x) | 2 => f(1) | _ => cast(mk2(x)) }
let default_o2_mk1 = (n, x) => switch n { | 0 => cast(({a: x, b: 1}: o2)) | 1 => f(x) | 2 => f(1) | _ => cast(mk1(x)) }
let default_o2_mk2 = (n, x) => switch n { | 0 => cast(({a: x, b: 1}: o2)) | 1 => f(x) | 2 => f(1) | _ => cast(mk2(x)) }
let default_o1_o2 = (n, x) => switch n { | 0 => cast(({a: x, b: 1}: o1)) | 1 => f(x) | 2 => f(1) | _ => cast(({a: x, b: 1}: o2)) }
let default_const1_const1 = (n, x) => switch n { | 0 => cast(const1()) | 1 => f(x) | 2 => f(1) | _ => cast(const1()) }
let default_const1_const2 = (n, x) => switch n { | 0 => cast(const1()) | 1 => f(x) | 2 => f(1) | _ => cast(const2()) }
let default_const1_clit1 = (n, x) => switch n { | 0 => cast(const1()) | 1 => f(x) | 2 => f(1) | _ => cast(({a: 7, b: 1}: t1)) }
let default_clike1_const1 = (n, x) => switch n { | 0 => cast(({a: 7, b: 1}: like1)) | 1 => f(x) | 2 => f(1) | _ => cast(const1()) }
let default_const2_clit1 = (n, x) => switch n { | 0 => cast(const2()) | 1 => f(x) | 2 => f(1) | _ => cast(({a: 7, b: 1}: t1)) }
let default_co1_const1 = (n, x) => switch n { | 0 => cast(({a: 7, b: 1}: o1)) | 1 => f(x) | 2 => f(1) | _ => cast(const1()) }
let default_co2_const2 = (n, x) => switch n { | 0 => cast(({a: 7, b: 1}: o2)) | 1 => f(x) | 2 => f(1) | _ => cast(const2()) }
let text_mk1_mk1 = (n, x) => switch n { | "a" => cast(mk1(x)) | "b" => f(x) | "c" => cast(mk1(x)) | _ => f(2) }
let text_mk1_mk2 = (n, x) => switch n { | "a" => cast(mk1(x)) | "b" => f(x) | "c" => cast(mk2(x)) | _ => f(2) }
let text_mk1_lit1 = (n, x) => switch n { | "a" => cast(mk1(x)) | "b" => f(x) | "c" => cast(({a: x, b: 1}: t1)) | _ => f(2) }
let text_lit1_mk1 = (n, x) => switch n { | "a" => cast(({a: x, b: 1}: t1)) | "b" => f(x) | "c" => cast(mk1(x)) | _ => f(2) }
let text_like1_mk1 = (n, x) => switch n { | "a" => cast(({a: x, b: 1}: like1)) | "b" => f(x) | "c" => cast(mk1(x)) | _ => f(2) }
let text_mk2_lit1 = (n, x) => switch n { | "a" => cast(mk2(x)) | "b" => f(x) | "c" => cast(({a: x, b: 1}: t1)) | _ => f(2) }
let text_o1_mk1 = (n, x) => switch n { | "a" => cast(({a: x, b: 1}: o1)) | "b" => f(x) | "c" => cast(mk1(x)) | _ => f(2) }
let text_o1_mk2 = (n, x) => switch n { | "a" => cast(({a: x, b: 1}: o1)) | "b" => f(x) | "c" => cast(mk2(x)) | _ => f(2) }
let text_o2_mk1 = (n, x) => switch n { | "a" => cast(({a: x, b: 1}: o2)) | "b" => f(x) | "c" => cast(mk1(x)) | _ => f(2) }
let text_o2_mk2 = (n, x) => switch n { | "a" => cast(({a: x, b: 1}: o2)) | "b" => f(x) | "c" => cast(mk2(x)) | _ => f(2) }
let text_o1_o2 = (n, x) => switch n { | "a" => cast(({a: x, b: 1}: o1)) | "b" => f(x) | "c" => cast(({a: x, b: 1}: o2)) | _ => f(2) }
let text_const1_const1 = (n, x) => switch n { | "a" => cast(const1()) | "b" => f(x) | "c" => cast(const1()) | _ => f(2) }
let text_const1_const2 = (n, x) => switch n { | "a" => cast(const1()) | "b" => f(x) | "c" => cast(const2()) | _ => f(2) }
let text_const1_clit1 = (n, x) => switch n { | "a" => cast(const1()) | "b" => f(x) | "c" => cast(({a: 7, b: 1}: t1)) | _ => f(2) }
let text_clike1_const1 = (n, x) => switch n { | "a" => cast(({a: 7, b: 1}: like1)) | "b" => f(x) | "c" => cast(const1()) | _ => f(2) }
let text_const2_clit1 = (n, x) => switch n { | "a" => cast(const2()) | "b" => f(x) | "c" => cast(({a: 7, b: 1}: t1)) | _ => f(2) }
let text_co1_const1 = (n, x) => switch n { | "a" => cast(({a: 7, b: 1}: o1)) | "b" => f(x) | "c" => cast(const1()) | _ => f(2) }
let text_co2_const2 = (n, x) => switch n { | "a" => cast(({a: 7, b: 1}: o2)) | "b" => f(x) | "c" => cast(const2()) | _ => f(2) }
let untagged_mk1_mk1 = (v, x) => switch v { | Num(_) => cast(mk1(x)) | Str(_) => cast(mk1(x)) | Yes => f(x) | Null => f(1) | Arr(_) => f(2) }
let untagged_mk1_mk2 = (v, x) => switch v { | Num(_) => cast(mk1(x)) | Str(_) => cast(mk2(x)) | Yes => f(x) | Null => f(1) | Arr(_) => f(2) }
let untagged_mk1_lit1 = (v, x) => switch v { | Num(_) => cast(mk1(x)) | Str(_) => cast(({a: x, b: 1}: t1)) | Yes => f(x) | Null => f(1) | Arr(_) => f(2) }
let untagged_lit1_mk1 = (v, x) => switch v { | Num(_) => cast(({a: x, b: 1}: t1)) | Str(_) => cast(mk1(x)) | Yes => f(x) | Null => f(1) | Arr(_) => f(2) }
let untagged_like1_mk1 = (v, x) => switch v { | Num(_) => cast(({a: x, b: 1}: like1)) | Str(_) => cast(mk1(x)) | Yes => f(x) | Null => f(1) | Arr(_) => f(2) }
let untagged_mk2_lit1 = (v, x) => switch v { | Num(_) => cast(mk2(x)) | Str(_) => cast(({a: x, b: 1}: t1)) | Yes => f(x) | Null => f(1) | Arr(_) => f(2) }
let untagged_o1_mk1 = (v, x) => switch v { | Num(_) => cast(({a: x, b: 1}: o1)) | Str(_) => cast(mk1(x)) | Yes => f(x) | Null => f(1) | Arr(_) => f(2) }
let untagged_o1_mk2 = (v, x) => switch v { | Num(_) => cast(({a: x, b: 1}: o1)) | Str(_) => cast(mk2(x)) | Yes => f(x) | Null => f(1) | Arr(_) => f(2) }
let untagged_o2_mk1 = (v, x) => switch v { | Num(_) => cast(({a: x, b: 1}: o2)) | Str(_) => cast(mk1(x)) | Yes => f(x) | Null => f(1) | Arr(_) => f(2) }
let untagged_o2_mk2 = (v, x) => switch v { | Num(_) => cast(({a: x, b: 1}: o2)) | Str(_) => cast(mk2(x)) | Yes => f(x) | Null => f(1) | Arr(_) => f(2) }
let untagged_o1_o2 = (v, x) => switch v { | Num(_) => cast(({a: x, b: 1}: o1)) | Str(_) => cast(({a: x, b: 1}: o2)) | Yes => f(x) | Null => f(1) | Arr(_) => f(2) }
let untagged_const1_const1 = (v, x) => switch v { | Num(_) => cast(const1()) | Str(_) => cast(const1()) | Yes => f(x) | Null => f(1) | Arr(_) => f(2) }
let untagged_const1_const2 = (v, x) => switch v { | Num(_) => cast(const1()) | Str(_) => cast(const2()) | Yes => f(x) | Null => f(1) | Arr(_) => f(2) }
let untagged_const1_clit1 = (v, x) => switch v { | Num(_) => cast(const1()) | Str(_) => cast(({a: 7, b: 1}: t1)) | Yes => f(x) | Null => f(1) | Arr(_) => f(2) }
let untagged_clike1_const1 = (v, x) => switch v { | Num(_) => cast(({a: 7, b: 1}: like1)) | Str(_) => cast(const1()) | Yes => f(x) | Null => f(1) | Arr(_) => f(2) }
let untagged_const2_clit1 = (v, x) => switch v { | Num(_) => cast(const2()) | Str(_) => cast(({a: 7, b: 1}: t1)) | Yes => f(x) | Null => f(1) | Arr(_) => f(2) }
let untagged_co1_const1 = (v, x) => switch v { | Num(_) => cast(({a: 7, b: 1}: o1)) | Str(_) => cast(const1()) | Yes => f(x) | Null => f(1) | Arr(_) => f(2) }
let untagged_co2_const2 = (v, x) => switch v { | Num(_) => cast(({a: 7, b: 1}: o2)) | Str(_) => cast(const2()) | Yes => f(x) | Null => f(1) | Arr(_) => f(2) }
let untagged_default_mk1_mk1 = (v, x) => switch v { | Yes => cast(mk1(x)) | Str(_) => f(x) | _ => cast(mk1(x)) }
let untagged_default_mk1_mk2 = (v, x) => switch v { | Yes => cast(mk1(x)) | Str(_) => f(x) | _ => cast(mk2(x)) }
let untagged_default_mk1_lit1 = (v, x) => switch v { | Yes => cast(mk1(x)) | Str(_) => f(x) | _ => cast(({a: x, b: 1}: t1)) }
let untagged_default_lit1_mk1 = (v, x) => switch v { | Yes => cast(({a: x, b: 1}: t1)) | Str(_) => f(x) | _ => cast(mk1(x)) }
let untagged_default_like1_mk1 = (v, x) => switch v { | Yes => cast(({a: x, b: 1}: like1)) | Str(_) => f(x) | _ => cast(mk1(x)) }
let untagged_default_mk2_lit1 = (v, x) => switch v { | Yes => cast(mk2(x)) | Str(_) => f(x) | _ => cast(({a: x, b: 1}: t1)) }
let untagged_default_o1_mk1 = (v, x) => switch v { | Yes => cast(({a: x, b: 1}: o1)) | Str(_) => f(x) | _ => cast(mk1(x)) }
let untagged_default_o1_mk2 = (v, x) => switch v { | Yes => cast(({a: x, b: 1}: o1)) | Str(_) => f(x) | _ => cast(mk2(x)) }
let untagged_default_o2_mk1 = (v, x) => switch v { | Yes => cast(({a: x, b: 1}: o2)) | Str(_) => f(x) | _ => cast(mk1(x)) }
let untagged_default_o2_mk2 = (v, x) => switch v { | Yes => cast(({a: x, b: 1}: o2)) | Str(_) => f(x) | _ => cast(mk2(x)) }
let untagged_default_o1_o2 = (v, x) => switch v { | Yes => cast(({a: x, b: 1}: o1)) | Str(_) => f(x) | _ => cast(({a: x, b: 1}: o2)) }
let untagged_default_const1_const1 = (v, x) => switch v { | Yes => cast(const1()) | Str(_) => f(x) | _ => cast(const1()) }
let untagged_default_const1_const2 = (v, x) => switch v { | Yes => cast(const1()) | Str(_) => f(x) | _ => cast(const2()) }
let untagged_default_const1_clit1 = (v, x) => switch v { | Yes => cast(const1()) | Str(_) => f(x) | _ => cast(({a: 7, b: 1}: t1)) }
let untagged_default_clike1_const1 = (v, x) => switch v { | Yes => cast(({a: 7, b: 1}: like1)) | Str(_) => f(x) | _ => cast(const1()) }
let untagged_default_const2_clit1 = (v, x) => switch v { | Yes => cast(const2()) | Str(_) => f(x) | _ => cast(({a: 7, b: 1}: t1)) }
let untagged_default_co1_const1 = (v, x) => switch v { | Yes => cast(({a: 7, b: 1}: o1)) | Str(_) => f(x) | _ => cast(const1()) }
let untagged_default_co2_const2 = (v, x) => switch v { | Yes => cast(({a: 7, b: 1}: o2)) | Str(_) => f(x) | _ => cast(const2()) }
