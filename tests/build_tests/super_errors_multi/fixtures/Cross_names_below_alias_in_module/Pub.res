module N = {
  module T = Sv.T
}

let one = (
  N.T.Add.val,
  N.T.Add.fn(),
  N.T.Add.rec_(),
  N.T.Add.rec_().o,
  N.T.Add.lab.f,
  switch N.T.Add.con {
  | N.T.Add.C(x) => x
  },
  (e: exn) =>
    switch e {
    | N.T.Add.E(x) => x
    | _ => assert(false)
    },
  N.T.Add.abb,
)

let two = (
  N.T.Add.In.val,
  N.T.Add.In.fn(),
  N.T.Add.In.rec_(),
  N.T.Add.In.rec_().o,
  N.T.Add.In.lab.f,
  switch N.T.Add.In.con {
  | N.T.Add.In.C(x) => x
  },
  (e: exn) =>
    switch e {
    | N.T.Add.In.E(x) => x
    | _ => assert(false)
    },
  N.T.Add.In.abb,
)

let three = (
  N.T.Add.In.Deep.val,
  N.T.Add.In.Deep.fn(),
  N.T.Add.In.Deep.rec_(),
  N.T.Add.In.Deep.rec_().o,
  N.T.Add.In.Deep.lab.f,
  switch N.T.Add.In.Deep.con {
  | N.T.Add.In.Deep.C(x) => x
  },
  (e: exn) =>
    switch e {
    | N.T.Add.In.Deep.E(x) => x
    | _ => assert(false)
    },
  N.T.Add.In.Deep.abb,
)

let all = (one, two, three)
