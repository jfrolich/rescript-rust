// Every read of a field that a record rest removed goes through the variable
// the pattern gives it, wherever the read stands after the pattern.
type r = {a: int, b: int, c: int}
type rest = {c: int}
@val external ext: (int, int) => int = "ext"
@val external use: 'a => unit = "use"
@val external test: 'a => bool = "test"
@val external arr: 'a => array<int> = "arr"
@val external str: 'a => string = "str"

// A declaration of a read stays.
let oneRead = (s: r) => {
  let {a: _, b: _, ...rest as rest} = s
  let x = s.a
  let y = ext(x, s.a)
  (rest, x, y, x + y)
}
let twoReads = (s: r) => {
  let {a: _, b: _, ...rest as rest} = s
  let x = s.a
  let y = s.a
  (rest, ext(x, y), ext(x, y))
}
let readInExpressionFirst = (s: r) => {
  let {a: _, b: _, ...rest as rest} = s
  ext(s.a, 1)->ignore
  let x = s.a
  (rest, ext(x, 1), ext(x, 2))
}
let top: r = {a: ext(1, 2), b: 2, c: 3}
let {a: _, b: _, ...rest as topRest} = top
let exportedRead = top.a
let readInExportedFunction = () => top.b

// Statements.
let inIf = (s: r, k) => {
  let {a: _, b: _, ...rest as rest} = s
  if k {
    use(s.a)
  } else if test(s.b) {
    use(s.c)
  }
  rest
}
let inRange = (s: r) => {
  let {a: _, b: _, ...rest as rest} = s
  for i in s.a to s.b {
    use(ext(i, s.a))
  }
  rest
}
let inBound = (s: r) => {
  let {a: _, b: _, ...rest as rest} = s
  for i in 0 to ext(s.a, 1) {
    use(i)
  }
  rest
}
let inWhile = (s: r) => {
  let {a: _, b: _, ...rest as rest} = s
  while test(s.a) {
    use(s.b)
  }
  rest
}
let inForOf = (s: r) => {
  let {a: _, b: _, ...rest as rest} = s
  for x of arr(s.a) {
    use(ext(x, s.b))
  }
  rest
}
let inIntSwitch = (s: r) => {
  let {a: _, b: _, ...rest as rest} = s
  switch s.a {
  | 1 => use(s.b)
  | 2 => use(ext(s.b, 2))
  | _ => use(s.a)
  }
  rest
}
let inStringSwitch = (s: r, k) => {
  let {a: _, b: _, ...rest as rest} = s
  switch k {
  | "x" => use(s.b)
  | "y" => use(ext(s.b, 2))
  | _ => use(s.a)
  }
  rest
}
let inTry = (s: r) => {
  let {a: _, b: _, ...rest as rest} = s
  let v = try ext(s.a, 1) catch {
  | _ => s.b
  }
  (rest, v)
}
exception E(int)
let inThrow = (s: r) => {
  let {a: _, b: _, ...rest as rest} = s
  use(rest)
  if test(1) {
    throw(E(s.a))
  }
  s.b
}
let inReturnedConditional = (s: r) => {
  let {a: _, b: _, ...rest as rest} = s
  use(rest)
  test(1) ? s.a : s.b
}

// Expressions.
type tagged = A(int) | B({x: int, y: int})
@val external sql: taggedTemplate<int, string> = "sql"
type counter
@new external counter: (int, int) => counter = "Counter"
@send external bump: (counter, int) => unit = "bump"
@set external setCount: (counter, int) => unit = "count"
@val @variadic external many: array<int> => unit = "many"
let inValues = (s: r) => {
  let {a: _, b: _, ...rest as rest} = s
  (
    rest,
    [s.a, s.b],
    A(s.a),
    B({x: s.a, y: s.b}),
    Some(s.a),
    {"k": s.a, "l": s.b},
    {...s, a: s.b},
    dict{"d": s.a},
  )
}
let inOperators = (s: r, t: array<int>) => {
  let {a: _, b: _, ...rest as rest} = s
  use(rest)
  (
    -s.a,
    ~~~s.b,
    !(s.a > 0 && s.b > 1),
    typeof(s.a),
    t[s.b],
    s.a / s.b,
    `${str(s.a)} ${str(s.b)}`,
    str(s.a) ++ str(s.b),
  )
}
let inCalls = async (s: r, p: int => promise<int>) => {
  let {a: _, b: _, ...rest as rest} = s
  use(rest)
  let n = counter(s.a, s.b)
  n->bump(s.a)
  n->setCount(s.b)
  many([s.a, ...arr(s.b)])
  use(sql`x ${s.a} y ${s.b}`)
  await p(s.a)
}
type optional = {a?: int, b: Nullable.t<int>, arr: array<int>, c: int}
let inTests = (s: optional) => {
  let {a: ?_, b: _, arr: _, ...rest as rest} = s
  (
    rest,
    switch s.a {
    | Some(x) => x
    | None => 0
    },
    switch s.b {
    | Null => 1
    | Undefined => 2
    | Value(x) => x
    },
    Nullable.isNullable(s.b),
    Array.length(s.arr),
    s.arr[s.c],
    [...s.arr, 1],
  )
}
let inFunctions = (s: r) => {
  let {a: _, b: _, ...rest as rest} = s
  (rest, () => s.a, x => () => ext(x, s.b), () => s.c)
}
let inHoistedFunction = (s: r) => {
  let before = () => s.a
  let {a: _, b: _, ...rest as rest} = s
  (rest, before, s.a)
}

// The rest of a rest, two rests of one record, and a rest in the tail of
// another.
type bc = {b: int, c: int}
let twoRests = (s: r) => {
  let {a: _, b: _, ...rest as first} = s
  let {a: _, ...bc as second} = s
  (first, second, s.a, s.b)
}
let restInFunction = (s: r) => {
  let {a: _, b: _, ...rest as rest} = s
  let g = () => {
    let {a: _, b: _, ...rest as inner} = s
    (inner, s.a, s.b)
  }
  (rest, g, g, s.a)
}
let restInFunctionAlone = (s: r) => {
  let {a: _, b: _, ...rest as rest} = s
  let g = () => {
    let {a: _, ...bc as inner} = s
    (inner, s.b)
  }
  (rest, g, g)
}
type outer = {r: r, d: int}
type rests = {d: int}
let restOfRemovedField = (o: outer) => {
  let {r: _, ...rests as rest} = o
  let {a: _, b: _, ...rest as inner} = o.r
  (rest, inner, o.r)
}
let restOfRest = (s: r) => {
  let {a: _, ...bc as bc} = s
  let {b: _, ...rest as rest} = bc
  (rest, s.a, bc.b)
}

// A function inlined at its one call reads where the call stands, and no longer
// where it was declared: `a` belongs to the second rest, and the branch a
// constant argument drops reads nothing.
let inlinedAfterRest = (s: r) => {
  let {a: _, b: _, ...rest as first} = s
  let f = x => {
    use(first)
    ext(s.a, x)
  }
  let {a: _, b: _, ...rest as second} = s
  use(second)
  f(ext(1, 2))
}
let inlinedWithoutBranch = (s: r) => {
  let {a: _, b: _, ...rest as rest} = s
  let f = (x, y) => {
    if x {
      use(s.a)
      use(s.a)
    } else {
      use(s.b)
      use(y)
    }
    ext(y, y)
  }
  use(rest)
  f(false, 2)
}
let inlinedParameter = (s: r) => {
  let {a: _, b: _, ...rest as rest} = s
  let f = (x: r, y) => {
    use(x.a)
    ext(x.a, y)
  }
  use(rest)
  f(s, 2)
}
let restInInlinedFunction = (s: r) => {
  let f = (x: r) => {
    let {a: _, b: _, ...rest as rest} = x
    use(rest)
    use(x.a)
    ext(s.b, x.b)
  }
  use(s.a)
  f(s)
}

// Records that are not the source keep their reads.
let otherRecord = (s: r, t: r) => {
  let {a: _, b: _, ...rest as rest} = s
  (rest, t.a, s.a)
}
let assignedSource = (s0: r, s1) => {
  let s = ref(s0)
  let {a: _, b: _, ...rest as rest} = s.contents
  s := s1
  (rest, s.contents.a)
}

// A cast reaches a write to a removed field: OCaml replaces the target of the
// assignment too, so the variable is assigned and the record is not.
type mutableR = {mutable a: int}
let written = (s: r) => {
  let {a: _, b: _, ...rest as rest} = s
  (Obj.magic(s): mutableR).a = s.b
  (rest, s.a, () => (Obj.magic(s): mutableR).a = 2)
}

// The record rest of a field, of a variant and of a call, and one in the
// source of another.
type variant = X(r) | Y({a: int, b: int, c: int})
let ofVariant = v =>
  switch v {
  | X({a, b: _, ...rest as rest}) => (a, rest)
  | Y({a: _, b, ...rest as rest}) => (b, rest)
  }
let nestedSources = (f: (unit => rest) => r) => {
  let {a: _, b: _, ...rest as rest} = f(() => {
    let {a: _, b: _, ...rest as rest} = f(() => {
      let {a: _, b: _, ...rest as rest} = f(() => {c: 1})
      rest
    })
    rest
  })
  rest
}

// Labels and names.
type named = {
  @as("__proto__") p: int,
  @as("a-b") q: int,
  @as("class") k: int,
  @as("default") d: int,
  @as("await") w: int,
  @as("0") n: int,
  @as("Array") g: int,
  @as("$x") x: int,
  @as("") e: int,
  c: int,
}
let labels = (s: named) => {
  let {p: _, q: _, k: _, d: _, w: _, n: _, g: _, x: _, e: _, ...rest as rest} = s
  (rest, s.p, s.q, s.k, s.d, s.w, s.n, s.g, s.x, s.e)
}
type exotic = {\"Exotic-label": int, \"Plain": int, \"class": int, c: int}
let exoticLabels = (s: exotic) => {
  let {\"Exotic-label": _, \"Plain": _, \"class": _, ...rest as rest} = s
  (rest, s.\"Exotic-label", s.\"Plain", s.\"class")
}
let nameTaken = (s: r, a: int) => {
  let {a: _, b: _, ...rest as rest} = s
  let g = () => {
    let b = ext(a, s.a)
    ext(b, s.b)
  }
  (rest, g, g, a)
}
let numbered = (s: r, t: r) => {
  let {a: _, b: _, ...rest as r1} = s
  let {a: _, b: _, ...rest as r2} = t
  let g = () => ext(t.a, s.a)
  let h = () => ext(s.b, t.b)
  (r1, r2, g, h, g, h)
}
let returned = (s: r) => {
  let {a: _, b: _, ...rest as rest} = s
  rest
}

// Nothing uses the rest once the JavaScript is written, but a field is read:
// the pattern stays, as a use of its variable is a use of the declaration.
let onlyAFieldIsUsed = (s: r, t: bool) => {
  let {a: _, b: _, ...rest as rest} = s
  let p = {"rest": rest}
  ignore(p["rest"])
  ignore((rest, t))
  ext(s.a, 1)
}
let onlyAFieldIsUsedAfterTry = (s: r) => {
  let {a: _, b: _, ...rest as rest} = s
  try {
    ignore(rest)
  } catch {
  | _ => ignore(rest)
  }
  () => ext(s.a, 1)
}
// The OCaml compiler prints an undeclared `a` here, and so does this one: the
// rest is dead before the pass, in a function that is an argument of an
// inlined call.
@val external later: (unit => int) => int = "later"
let deadInAnArgument = (s: r, n: int) => {
  let run = (k: unit => int) => {
    let x = later(k)
    let y = later(k)
    ext(x, y)
  }
  switch n {
  | 0 =>
    run(() => {
      let {a: _, b: _, ...rest as rest} = s
      ignore(rest)
      ext(s.a, 1)
    })
  | 1 => 3
  | _ => ext(n, 2)
  }
}
