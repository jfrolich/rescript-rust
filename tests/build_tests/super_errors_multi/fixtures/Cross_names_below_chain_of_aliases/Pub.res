module B = Sv.Last

let one = (
  B.Add.val,
  B.Add.fn(),
  B.Add.rec_(),
  B.Add.rec_().o,
  B.Add.lab.f,
  switch B.Add.con {
  | B.Add.C(x) => x
  },
  (e: exn) =>
    switch e {
    | B.Add.E(x) => x
    | _ => assert(false)
    },
)

let two = (
  B.Add.In.val,
  B.Add.In.fn(),
  B.Add.In.rec_(),
  B.Add.In.rec_().o,
  B.Add.In.lab.f,
  switch B.Add.In.con {
  | B.Add.In.C(x) => x
  },
  (e: exn) =>
    switch e {
    | B.Add.In.E(x) => x
    | _ => assert(false)
    },
)

let three = (
  B.Add.In.Deep.val,
  B.Add.In.Deep.fn(),
  B.Add.In.Deep.rec_(),
  B.Add.In.Deep.rec_().o,
  B.Add.In.Deep.lab.f,
  switch B.Add.In.Deep.con {
  | B.Add.In.Deep.C(x) => x
  },
  (e: exn) =>
    switch e {
    | B.Add.In.Deep.E(x) => x
    | _ => assert(false)
    },
)

let all = (one, two, three)
