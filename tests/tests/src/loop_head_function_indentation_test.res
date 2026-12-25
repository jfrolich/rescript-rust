// A function literal with a body of statements printed inside the head of a
// statement, a call, a conditional or a literal: OCaml opens one indentation
// step for the parentheses of a loop head (js_dump.ml `paren_group f 1`), so
// the literal's statements sit one step deeper than its first line.

let effects = ref(0)
let eff = () => effects := effects.contents + 1
let first: unit => int = %raw(`() => 0`)
let pick: (int => bool) => int = %raw(`f => f(2) ? 2 : 0`)
let make: (int => bool) => array<int> = %raw(`f => [1, 2, 3].filter(f)`)
let asyncs: (int => bool) => asyncIterable<int> = %raw(`async function* (f) { if (f(2)) yield 2 }`)
let use: int => unit = %raw(`x => {}`)
let xs = [1, 2, 3]

let rangeEnd = () => {
  for _i in 0 to xs->Array.findIndex(x => {
    eff()
    x > 1
  }) {
    eff()
  }
}

let rangeStart = () => {
  for _i in xs->Array.findIndex(x => {
    eff()
    x > 1
  }) to 3 {
    eff()
  }
}

let rangeCallStart = () => {
  for _i in first() to xs->Array.findIndex(x => {
    eff()
    x > 1
  }) {
    eff()
  }
}

let rangeDownto = () => {
  for _i in xs->Array.findIndex(x => {
    eff()
    x > 1
  }) downto 0 {
    eff()
  }
}

let rangeBoth = () => {
  for _i in xs->Array.findIndex(x => {
    eff()
    x > 0
  }) to xs->Array.findIndex(x => {
    eff()
    x > 1
  }) {
    eff()
  }
}

let rangeHeld = () => {
  for _i in first() to (
    try xs->Array.findIndex(x => {
      eff()
      x > 1
    }) catch {
    | _ => 0
    }
  ) {
    eff()
  }
}

let ifHead = () => {
  if xs->Array.some(x => {
    eff()
    x > 1
  }) {
    eff()
  }
}

let whileHead = () => {
  while xs->Array.some(x => {
    eff()
    x > 5
  }) {
    eff()
  }
}

let forOfHead = () => {
  for x of make(x => {
    eff()
    x > 1
  }) {
    use(x)
    eff()
  }
}

let forAwaitHead = async () => {
  for await x of asyncs(x => {
    eff()
    x > 1
  }) {
    use(x)
    eff()
  }
}

let ternaryArg = c =>
  use(
    c
      ? pick(x => {
          eff()
          x > 1
        })
      : 0,
  )

let nestedTernary = (c, d) =>
  use(
    c
      ? d
          ? pick(x => {
              eff()
              x > 1
            })
          : 1
      : 0,
  )

let arrayLiteral = () => [
  x => {
    eff()
    x > 1
  },
  x => {
    eff()
    x > 2
  },
]

let singletonArray = () => [
  x => {
    eff()
    x > 1
  },
]

type record = {f: int => bool, g: int}
let recordLiteral = () => {
  f: x => {
    eff()
    x > 1
  },
  g: 1,
}

let indexOf = () =>
  xs->Array.getUnsafe(
    pick(x => {
      eff()
      x > 1
    }),
  )

let indexTarget = () =>
  make(x => {
    eff()
    x > 1
  })->Array.getUnsafe(0)

let rawCallStatement = () => {
  ignore(
    %raw(`f => f(1)`)(x => {
      eff()
      x > 1
    }),
  )
  eff()
}

type v = A | B | C
let caseBody = (v: v) =>
  switch v {
  | A =>
    use(
      pick(x => {
        eff()
        x > 1
      }),
    )
  | B => eff()
  | C => use(1)
  }

let defaultBody = (n: int) =>
  switch n {
  | 1 => eff()
  | 2 => use(2)
  | _ =>
    use(
      pick(x => {
        eff()
        x > 1
      }),
    )
  }

// The same heads at the top level of the unit, and literals that break over
// lines inside a call printed as an index target.
type pair = {a: int, b: int}
let pairs: pair => array<int> = %raw(`p => [p.a, p.b]`)
let ints: array<int> => array<int> = %raw(`xs => xs`)

for _i in 0 to xs->Array.findIndex(x => {
  eff()
  x > 1
}) {
  eff()
}

for _i in xs->Array.findIndex(x => {
  eff()
  x > 1
}) downto 0 {
  eff()
}

for _i in 0 to pairs({a: 1, b: 2})->Array.getUnsafe(0) {
  eff()
}

for _i in 0 to ints([1, 2])->Array.getUnsafe(0) {
  eff()
}

let objectInHead = () =>
  for _i in 0 to pairs({a: 1, b: 2})->Array.getUnsafe(0) {
    eff()
  }

let topEffects = effects.contents

open Mocha
open Test_utils

let count = run => {
  effects := 0
  run()
  effects.contents
}

describe(__MODULE__, () => {
  test("range loop heads", () => {
    // findIndex(x > 1) on [1, 2, 3] reads two elements and returns 1.
    eq(__LOC__, 4, count(rangeEnd))
    eq(__LOC__, 5, count(rangeStart))
    eq(__LOC__, 4, count(rangeCallStart))
    eq(__LOC__, 4, count(rangeDownto))
    eq(__LOC__, 5, count(rangeBoth))
    eq(__LOC__, 4, count(rangeHeld))
  })
  test("top level", () => {
    // 4 + 4 + 2 + 2.
    eq(__LOC__, 12, topEffects)
  })
  test("other heads", () => {
    eq(__LOC__, 3, count(ifHead))
    eq(__LOC__, 3, count(whileHead))
    eq(__LOC__, 5, count(forOfHead))
  })
})
