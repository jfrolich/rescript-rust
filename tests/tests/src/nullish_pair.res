// `x === null || y === undefined` prints as one test when x and y are one
// expression to the compiler. Two that only print alike stay two tests: each
// runs, and a function that binds a variable is never its like.
// `f` can return any type, so a call that is a statement gives warning 21.
@@warning("-21")

external magic: 'a => 'b = "%identity"
@val external f: 'a => 'b = "f"
type r = {b: int, c: int}

module M = {
  @module("m") external e: int = "e"
}

let isNull = x => magic(x) === Nullable.null
let test = (x, y) => f(magic(x) === Nullable.null || magic(y) === Nullable.undefined)
let field = (r: r) => f(magic(r.b) === Nullable.null || magic(r.b) === Nullable.undefined)
let fields = (r: r) => f(magic(r.b) === Nullable.null || magic(r.c) === Nullable.undefined)
let reversed = () => f(f(1) === Nullable.undefined || f(1) === Nullable.null)
let calls = () => f(f(1) === Nullable.null || f(2) === Nullable.undefined)

let item = (a, i) =>
  f(
    magic(Array.getUnsafe(a, i)) === Nullable.null ||
      magic(Array.getUnsafe(a, i)) === Nullable.undefined,
  )

let imported = () => f(magic(M.e) === Nullable.null || magic(M.e) === Nullable.undefined)
let floats = () => f(f(1.50) === Nullable.null || f(1.5) === Nullable.undefined)
let float = () => f(f(1.5) === Nullable.null || f(1.5) === Nullable.undefined)
let unit = () => f(magic(f(None)) === Nullable.null || magic(f()) === Nullable.undefined)
let comment = () => f(magic(f(list{})) === Nullable.null || magic(f(0)) === Nullable.undefined)
let char = () => f(f('a') === Nullable.null || f(97) === Nullable.undefined)
let bigints = () => f(f(1n) === Nullable.null || f(-1n) === Nullable.undefined)
let strings = () => f(f("a") === Nullable.null || f(`a`) === Nullable.undefined)
let append = x => f(f(x ++ "a") === Nullable.null || f(x ++ "a") === Nullable.undefined)
let template = x => f(f(`a${x}`) === Nullable.null || f(`a${x}`) === Nullable.undefined)
let templates = x => f(f(`a${x}`) === Nullable.null || f(`b${x}`) === Nullable.undefined)
let raw = () => f(%raw("g()") === Nullable.null || %raw("g()") === Nullable.undefined)
let array = () => f(f([1, 2]) === Nullable.null || f([1, 2]) === Nullable.undefined)
let arrays = () => f(f([1, 2]) === Nullable.null || f([1, 2, 3]) === Nullable.undefined)
let record = () => f(f({b: 1, c: 2}) === Nullable.null || f({b: 1, c: 2}) === Nullable.undefined)
let object = () => f(f({"b": 1}) === Nullable.null || f({"b": 1}) === Nullable.undefined)
let objects = () => f(f({"b": 1}) === Nullable.null || f({"c": 1}) === Nullable.undefined)
let some = x => f(f(Some(Some(x))) === Nullable.null || f(Some(Some(x))) === Nullable.undefined)
let not = x => f(f(!x) === Nullable.null || f(!x) === Nullable.undefined)
let cond = x => f(f(x ? 1 : 2) === Nullable.null || f(x ? 1 : 2) === Nullable.undefined)
let assigned = (r: ref<int>) => f(f(r := 1) === Nullable.null || f(r := 1) === Nullable.undefined)

let function = () => f(f(() => 1) === Nullable.null || f(() => 1) === Nullable.undefined)
let functions = () => f(f(() => 1) === Nullable.null || f(() => 2) === Nullable.undefined)
let binds = () => f(f(x => x + 1) === Nullable.null || f(x => x + 1) === Nullable.undefined)

let declares = () =>
  f(
    f(() => {
      let x = f(1)
      f([x, x])
    }) === Nullable.null ||
      f(() => {
        let x = f(1)
        f([x, x])
      }) === Nullable.undefined,
  )

let async_ = () => f(f(async () => 1) === Nullable.null || f(() => 1) === Nullable.undefined)

let statements = (x, y) =>
  f(
    f(() => {
      while f(0) {
        f(1)
      }
      if x {
        f(2)
      } else {
        f(3)
      }
      switch y {
      | 0 => f(4)
      | 1 => f(5)
      | _ => throw(Not_found)
      }
    }) === Nullable.null ||
      f(() => {
        while f(0) {
          f(1)
        }
        if x {
          f(2)
        } else {
          f(3)
        }
        switch y {
        | 0 => f(4)
        | 1 => f(5)
        | _ => throw(Not_found)
        }
      }) === Nullable.undefined,
  )

let branches = x =>
  f(
    f(() =>
      if x {
        f(2)
      }
    ) === Nullable.null ||
      f(() =>
        if !x {
          f(2)
        }
      ) === Nullable.undefined,
  )

let clauses = y =>
  f(
    f(() =>
      switch y {
      | 0 => f(4)
      | 1 => f(5)
      | _ => f(6)
      }
    ) === Nullable.null ||
      f(() =>
        switch y {
        | 0 => f(4)
        | 2 => f(5)
        | _ => f(6)
        }
      ) === Nullable.undefined,
  )

// A function in the target reads a global whose name a local has.
@val external name: string = "name"
let shadowed = (r: {"name": string}) => {
  let name_ = r["name"]
  f(name_)
  f(f(() => f(name)) === Nullable.null || f(() => f(name)) === Nullable.undefined)
}
let shadows = () => {
  let global = () => name
  {
    let name = f(1)
    f([name, name])
    f(f(() => f([global(), name])) === Nullable.null || f(() => f([global(), name])) === Nullable.undefined)
  }
}

// The only reads of a private variable, and names that meet in the target.
let only = {
  let hidden = f(2)
  () => f(f(() => f(hidden)) === Nullable.null || f(() => f(hidden)) === Nullable.undefined)
}
let nested = x => {
  let y = f(x)
  f(
    f(() => f(() => f([x, y]))) === Nullable.null ||
      f(() => f(() => f([x, y]))) === Nullable.undefined,
  )
  let after = f(y)
  y => f([after, y, x])
}
