module T = Sv.T

let one = (
  T.Add.val,
  T.Add.fn(),
  T.Add.rec_(),
  T.Add.rec_().o,
  T.Add.lab.f,
  switch T.Add.con {
  | T.Add.C(x) => x
  },
  (e: exn) =>
    switch e {
    | T.Add.E(x) => x
    | _ => assert(false)
    },
  T.Add.abb,
)

let two = (
  T.Add.In.val,
  T.Add.In.fn(),
  T.Add.In.rec_(),
  T.Add.In.rec_().o,
  T.Add.In.lab.f,
  switch T.Add.In.con {
  | T.Add.In.C(x) => x
  },
  (e: exn) =>
    switch e {
    | T.Add.In.E(x) => x
    | _ => assert(false)
    },
  T.Add.In.abb,
)

let three = (
  T.Add.In.Deep.val,
  T.Add.In.Deep.fn(),
  T.Add.In.Deep.rec_(),
  T.Add.In.Deep.rec_().o,
  T.Add.In.Deep.lab.f,
  switch T.Add.In.Deep.con {
  | T.Add.In.Deep.C(x) => x
  },
  (e: exn) =>
    switch e {
    | T.Add.In.Deep.E(x) => x
    | _ => assert(false)
    },
  T.Add.In.Deep.abb,
)

let all = (one, two, three)
