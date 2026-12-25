// The two branches of a switch become one assignment only when both assign the
// same local variable. An assignment to a field, to an array item or to a
// dictionary entry stays in its branch.
type o
type r = {mutable n: int, mutable m: int}
type p = A(int) | D
@unboxed type u = S(string) | I(int) | Null
@val external c: unit => bool = "c"
@val external v: int => int = "v"
@set external setA: (o, int) => unit = "a"
@set_index external setItem: (o, int, int) => unit = ""

let field = (s, r) => {
  switch s {
  | "u" => r.n = v(1)
  | _ => r.n = v(2)
  }
  1
}

let otherField = (s, r) => {
  switch s {
  | "u" => r.n = 1
  | _ => r.m = 2
  }
  1
}

let conditionalValue = (s, r) => {
  switch s {
  | "u" => r.n = c() ? 1 : 2
  | _ => r.n = 1
  }
  1
}

let externalField = (g, o) => {
  switch g {
  | D => setA(o, 1)
  | A(n) => setA(o, n)
  }
  1
}

let externalItem = (g, o) => {
  switch g {
  | D => setItem(o, 0, 1)
  | _ => setItem(o, 0, 2)
  }
  1
}

let arrayItem = (s, l) => {
  switch s {
  | "u" => Array.setUnsafe(l, 0, 1)
  | _ => Array.setUnsafe(l, 0, 2)
  }
  1
}

let dictEntry = (g, d, k) => {
  switch g {
  | D => Dict.set(d, k, 1)
  | _ => Dict.set(d, k, 2)
  }
  1
}

let objectField = (w, o: {@set "f": int}) => {
  switch w {
  | S(_) => o["f"] = v(1)
  | I(n) => o["f"] = n
  | Null => o["f"] = 1
  }
  1
}

let inLoop = (s, r) => {
  while c() {
    switch s {
    | "u" => r.n = v(1)
    | _ => r.n = v(2)
    }
  }
}

// These merge: the target is a local variable.
let local = s => {
  let x = ref(0)
  switch s {
  | "u" => x := v(1)
  | _ => x := v(2)
  }
  x.contents + x.contents
}

let localVariant = g => {
  let x = ref(0)
  switch g {
  | D => x := 1
  | A(n) => x := n
  }
  x.contents + x.contents
}

let bound = (g, w) => {
  let y = switch g {
  | D => v(1)
  | A(n) => n
  }
  let z = switch w {
  | S(_) => v(1)
  | I(n) => n
  | Null => 1
  }
  y + y + z + z
}

// Two variables with one name are two targets.
@val external show: int => unit = "show"
let shadowed = () => {
  let y = ref(0)
  {
    let z = y
    let y = ref(1)
    if v(3) == 3 {
      z := v(1)
    } else {
      y := v(2)
    }
    show(z.contents)
    show(y.contents)
  }
  show(y.contents)
}
