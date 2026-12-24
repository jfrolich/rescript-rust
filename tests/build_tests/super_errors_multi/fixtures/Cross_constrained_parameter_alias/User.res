type rec ok = {
  x: Constrained.t2<bool>,
  y: Constrained.t2<Constrained.t0>,
  z: Constrained.t4<list<int>>,
}
and bad = {w: Constrained.t2<int>}

let v: ok = {x: [true], y: [false], z: 1}
