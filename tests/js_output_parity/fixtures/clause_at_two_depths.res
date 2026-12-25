// The default stands once outside the `switch` on the type and once inside it.
external magic: 'a => 'b = "%identity"
@val external log: 'a => unit = "log"

@unboxed
type value =
  | @as(1) One
  | @as(null) Null
  | @as("q") Q
  | @as(true) True
  | Num(float)
  | Str(string)
  | Arr(array<int>)

@unboxed type inner = | @as("a") A | @as("b") B | @as(undefined) Undefined | Int(int)

let constant = (x: value) =>
  switch x {
  | Num(_) => log(1)
  | Arr(_) => log(2)
  | Str(_) => log(3)
  | One => log(4)
  | _ =>
    switch (magic("b"): inner) {
    | B => log(5)
    | Int(v) => log(v)
    | A => log(6)
    | Undefined => ()
    }
    log(7)
  }

let computed = (x: value) =>
  switch x {
  | Num(_) => log(1)
  | Arr(_) => log(2)
  | Str(_) => log(3)
  | One => log(4)
  | _ =>
    let a = Math.random()
    let twice = z => {
      log(z)
      log(z)
    }
    log(a)
    twice(a)
  }

// The function is called once in each of the two places the clause prints at.
@unboxed type mixed = N(int) | T(string) | F(bool) | D(Date.t) | L(array<int>)

let called = (x: mixed): int =>
  switch x {
  | T(_) => 1
  | D(_) => throw(Not_found)
  | _ =>
    let g = z => {
      log(z)
      log(z + 1)
      z
    }
    g(3)
  }
