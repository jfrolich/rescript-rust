// Cases that build records with 20 or more labels, most of them left out. Two
// are one case when the types have the same labels, `t1` and `t3`, and stay
// apart when they do not, `t1` and `t2`, though the objects are the same.
type t1 = {a: int, p0?: int, p1?: int, p2?: int, p3?: int, p4?: int, p5?: int, p6?: int, p7?: int, p8?: int, p9?: int, p10?: int, p11?: int, p12?: int, p13?: int, p14?: int, p15?: int, p16?: int, p17?: int, p18?: int, p19?: int}
type t2 = {a: int, q0?: int, q1?: int, q2?: int, q3?: int, q4?: int, q5?: int, q6?: int, q7?: int, q8?: int, q9?: int, q10?: int, q11?: int, q12?: int, q13?: int, q14?: int, q15?: int, q16?: int, q17?: int, q18?: int, q19?: int}
type t3 = {a: int, p0?: int, p1?: int, p2?: int, p3?: int, p4?: int, p5?: int, p6?: int, p7?: int, p8?: int, p9?: int, p10?: int, p11?: int, p12?: int, p13?: int, p14?: int, p15?: int, p16?: int, p17?: int, p18?: int, p19?: int}
@val external show: 'a => string = "show"

let f = (k, n) => switch k {
  | "a" => show(({a: n}: t1))
  | "b" => "no"
  | "c" => show(({a: n}: t2))
  | _ => ""
}

let g = (k, n) => switch k {
  | "a" => show(({a: n}: t1))
  | "b" => "no"
  | "c" => show(({a: n}: t3))
  | _ => ""
}
