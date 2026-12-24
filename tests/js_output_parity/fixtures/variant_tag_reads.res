// A read of a variant's tag is not a read of a field: a record rest, which
// excludes the tag of the block it copies, does not turn it into a variable.
@val external use: 'a => unit = "use"
@val external ext: ('a, 'b) => int = "ext"
external tag: 'a => string = "%obj_tag"
external intTag: 'a => int = "%obj_tag"
external bor: (int, int) => int = "%orint"

type v = A({x: int, y: int}) | B(int) | C({z: int})
type restA = {y: int}

let switchInTheClause = (v: v) =>
  switch v {
  | A({x: _, ...restA as r}) =>
    use(r)
    switch v {
    | A(_) => ext(1, r)
    | B(k) => ext(k, 3)
    | C({z}) => ext(z, z)
    }
  | B(k) => k
  | C({z}) => z
  }
let switchInAFunction = (v: v) =>
  switch v {
  | A({x: _, ...restA as r}) =>
    use(r)
    () =>
      switch v {
      | A(_) => ext(1, r)
      | B(_) => ext(2, 3)
      | C(_) => 4
      }
  | _ => () => 0
  }
let nested = (v: v, w: v) =>
  switch v {
  | A({x: _, ...restA as r}) =>
    use(r)
    switch w {
    | A({x: _, ...restA as q}) =>
      use(q)
      switch (v, w) {
      | (A(_), B(_)) => ext(r, q)
      | (B(_), A(_)) => 2
      | (_, C(_)) => 3
      | _ => 4
      }
    | _ => 5
    }
  | _ => 6
  }
let testOfAnIf = (v: v) =>
  switch v {
  | A({x: _, ...restA as r}) =>
    use(r)
    if (
      switch v {
      | A(_) => true
      | _ => false
      }
    ) {
      ext(r, 1)
    } else {
      ext(r, 2)
    }
  | _ => 3
  }
let fieldAndTag = (v: v) =>
  switch v {
  | A({x: _, ...restA as r}) =>
    use(r)
    switch v {
    | A({x, y}) => ext(x, y)
    | B(k) => k
    | C(_) => 0
    }
  | _ => 3
  }

@tag("kind") type named = P({x: int, y: int}) | Q({z: int})
let namedTag = (v: named) =>
  switch v {
  | P({x: _, ...restA as r}) =>
    use(r)
    () =>
      switch v {
      | P(_) => ext(1, r)
      | Q({z}) => z
      }
  | Q({z}) => () => z
  }

type withConstants = Nothing | Other | D({x: int, y: int}) | E({z: int})
let payloadFreeCases = (v: withConstants) =>
  switch v {
  | D({x: _, ...restA as r}) =>
    use(r)
    () =>
      switch v {
      | Nothing => 1
      | Other => 2
      | D(_) => ext(3, r)
      | E({z}) => z
      }
  | _ => () => 0
  }

@unboxed type unboxed = Str(string) | Num(float) | Obj({x: int, y: int})
let unboxedCases = (v: unboxed) =>
  switch v {
  | Obj({x: _, ...restA as r}) =>
    use(r)
    () =>
      switch v {
      | Str(s) => ext(s, r)
      | Num(n) => ext(n, r)
      | Obj({x}) => ext(x, r)
      }
  | _ => () => 0
  }

// The primitive, and the tag of a value that is not a variable.
let primitive = (v: v) =>
  switch v {
  | A({x: _, ...restA as r}) =>
    use(r)
    ext(tag(v), 1)
  | _ => 0
  }
let ofACall = (f: {"a": array<int>} => v) =>
  switch f({"a": [1, 2, 3]}) {
  | A({x}) => x
  | B(k) => k + 1
  | C({z}) => z + 2
  }

// A tag that is truncated and compared with a number is compared as it is.
let truncated = (v: v) => (
  bor(intTag(v), 0) === 1,
  bor(0, intTag(v)) === 0,
  bor(intTag(v), 0) == 2,
  bor(intTag(v), 0) != 2,
  bor(intTag(v), 1) === 1,
  1 === bor(intTag(v), 0),
)

// A label with a letter outside ASCII is quoted in a literal and a pattern,
// and not in a read of the tag.
@tag("naïve") type accented = F({x: int, y: int}) | G({z: int})
let accentedTag = (v: accented) =>
  switch v {
  | F({x: _, ...restA as r}) => ext(r, 1)
  | G({z}) => z
  }
let accentedValue = F({x: 1, y: 2})

// A receiver after statements: a tag is held in a variable, a field is not.
external objTag: 'a => {"len": int} = "%obj_tag"
type boxed = {inner: {"len": int}}
let tagReceiver = (v: v, n: int) =>
  {
    for _ in 0 to n {
      ignore(ext(1, 2))
    }
    objTag(v)
  }["len"]
let fieldReceiver = (v: boxed, n: int) =>
  {
    for _ in 0 to n {
      ignore(ext(1, 2))
    }
    v.inner
  }["len"]
