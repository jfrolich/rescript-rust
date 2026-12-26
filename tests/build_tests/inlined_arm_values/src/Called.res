open ArmsCalled
module F = ArmsCalled
@val external ext: 'a => int = "ext"
@val external same: t => t = "same"
let n0 = (p, q, r, s) => {let c = ext(0) > 1; let p1 = same(p); let q1 = same(q); switch (F.f0(true, p, p1, 20, true, (u, v) => F.f1(false, q1, C(4, 1), 20, false, (u, v) => F.f1(true, C(1, 4), q1, 20, p == q, F.zero))), F.f0(c, D, D, 200, false, F.zero)) { | (1, z) | (z, 1) => z + F.f0(c, q1, p1, 20, p == q, F.zero) | (z, _) => z }}
let n1 = (p, q, r, s) => {let c = ext(0) > 1; let p1 = same(p); let q1 = same(q); let u = F.f1(c, q1, p1, 20, true, F.h0); let w = F.f0(c, q, p, 20, true, (u, v) => F.f1(false, B(3), v, 2, c, F.h0)); u * w}
let n2 = (p, q, r, s) => {let c = ext(0) > 1; let p1 = same(p); let q1 = same(q); switch (F.f0(true, C(1, 4), r, 20, c, (u, v) => F.f0(c, C(4, 1), q, 200, false, (_, _) => F.f1(true, B(3), C(4, 1), 200, p == q, F.h0) + F.f0(true, p, p, 2, p == q, F.h0))), F.f1(false, q1, q, 2, p == q, (_, _) => F.f1(true, q1, p1, 20, true, F.zero) + F.f1(false, q, D, 2, p == q, F.zero))) { | (1, z) | (z, 1) => z + F.f1(true, q1, q, 2, false, F.h0) | (z, _) => z }}
