let one = (
  Mid.T.Add.val,
  Mid.T.Add.fn(),
  Mid.T.Add.rec_(),
  Mid.T.Add.rec_().o,
  Mid.T.Add.lab.f,
  switch Mid.T.Add.con {
  | Mid.T.Add.C(x) => x
  },
  (e: exn) =>
    switch e {
    | Mid.T.Add.E(x) => x
    | _ => assert(false)
    },
  Mid.T.Add.abb,
)

let two = (
  Mid.T.Add.In.val,
  Mid.T.Add.In.fn(),
  Mid.T.Add.In.rec_(),
  Mid.T.Add.In.rec_().o,
  Mid.T.Add.In.lab.f,
  switch Mid.T.Add.In.con {
  | Mid.T.Add.In.C(x) => x
  },
  (e: exn) =>
    switch e {
    | Mid.T.Add.In.E(x) => x
    | _ => assert(false)
    },
  Mid.T.Add.In.abb,
)

let three = (
  Mid.T.Add.In.Deep.val,
  Mid.T.Add.In.Deep.fn(),
  Mid.T.Add.In.Deep.rec_(),
  Mid.T.Add.In.Deep.rec_().o,
  Mid.T.Add.In.Deep.lab.f,
  switch Mid.T.Add.In.Deep.con {
  | Mid.T.Add.In.Deep.C(x) => x
  },
  (e: exn) =>
    switch e {
    | Mid.T.Add.In.Deep.E(x) => x
    | _ => assert(false)
    },
  Mid.T.Add.In.Deep.abb,
)

let all = (one, two, three)
