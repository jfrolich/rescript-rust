@@config({flags: ["-bs-cross-module-opt"]})

// The map is compared with OCaml's. One form per place that gives a
// position to a node, or none.
module type S = {
  let x: int
  exception E(int)
}

// `await` and `...` stand at the position of their operand, which keeps it.
let awaited = async g => {
  let x = await g(1)
  x + (await g(2))
}
let moduleRead = async () => {
  module M = await Stdlib_List
  M.length(list{1})
}
let moduleValue = async () => {
  module M = await Stdlib_List
  M.length
}
@variadic @val external many: array<int> => unit = "many"
let spreadArgument = (a, b) => many([a, ...b])
type word = {start: float, text: string, alignedStart?: float}
let word = (start, text): word => {start, text}
let spreadObject: array<word> = [{...word(1000., "a"), alignedStart: 1.}]

// A path has no position.
module F = (X: S) => {
  let y = X.x
  let g = f => f(X.x)
  let e = X.E(1)
}

// The field of an or-pattern is read at the pattern.
type t = A(int, int) | B(int, int)
let second = x =>
  switch x {
  | A(_, s) | B(_, s) => s
  }
let both = x =>
  switch x {
  | A(q, s) | B(q, s) => s + q
  }
let tagged = x =>
  switch x {
  | #A(a, b) | #B(a, b) => a + b
  }

// A pattern under an unboxed constructor is matched like any other.
type payload = {value: int}
@unboxed type wrapped = Wrapped(payload)
@unboxed type pair = Pair((int, int))
let unwrap = x =>
  switch x {
  | Wrapped({value}) => value * 2
  }
let first = x =>
  switch x {
  | Pair((a, _)) => a * 2
  }

// A `let` that can fail throws at its pattern.
let refutable = x => {
  let B(n, _) = x
  n
}

// A function printed as the function it calls keeps its position.
let equal = (x, y) => x == y
let compare = Pervasives.compare
let callback = f => f((x, y) => compare(x, y))
@val external load: string => string = "require"
let kind = () => typeof(load)

// The value a match reads once has the name the pattern gives it.
@unboxed type boxed = Boxed(int)
@val external make: unit => boxed = "make"
@val external two: (int, int) => int = "two"
let named = () =>
  switch make() {
  | Boxed(x) => two(x, 1)
  }
let result = x => {
  let r = switch x {
  | Pair((a, _)) => a
  }
  r + r
}

// Creating, reading and writing an object has no position of its own. The
// operand of `typeof` and an optional argument that is held keep theirs.
@obj external options: (~a: int, ~b: int=?, unit) => {..} = ""
@val external load_length: string => string = "load"
let literal = x => {"a": x, "f": (y, z) => y + z}
let created = x => options(~a=x, ())
let held = (f, x) => options(~a=1, ~b=?f(x), ())
let read = o => o["width"]
let write = o => o["width"] = 1
let method: @this (({"length": int}, int) => int) = @this (o, x) => o["length"] + x
let kindOfCall = x => typeof(load_length(x))

// An element of a literal has the position of the read.
let element = f => f([0, 1, 2]->Array.getUnsafe(1))

// The body of a function of another module has the positions of its file.
let inlined = f => SourceMapPositionsLib.minus(f(1), f(2))
let inlinedFunction = f => SourceMapPositionsLib.adder(f(1))
// With a local `ref` among the arguments the lowering inlines the call.
let inlinedLate = x => {
  let s = ref(0)
  let bump = () => {
    s := s.contents + 10
    1
  }
  SourceMapPositionsLib.minusLast(x, s.contents, bump())
}
let inlinedFunctionLate = x => {
  let s = ref(0)
  let bump = () => {
    s := s.contents + 10
    1
  }
  let first = bump()
  (first, SourceMapPositionsLib.adderLast(x, s.contents))
}

// A variable as the value of a property is written by name, without a position.
type fields = {left: int, right: int}
let variableOfLiteral = (f, y) => {
  f([[0, y]->Array.getUnsafe(1), 1])
  f([[0, y]->Array.getUnsafe(1)]->Array.concat([]))
  let record = {left: [0, y]->Array.getUnsafe(1), right: [0, y]->Array.getUnsafe(0)}
  let object = {"left": [0, y]->Array.getUnsafe(1), "right": 1}
  let list = list{[0, y]->Array.getUnsafe(1)}
  let variant = #K([0, y]->Array.getUnsafe(1))
  let created = options(~a=[0, y]->Array.getUnsafe(1), ())
  (record, object, list, variant, created, () => [0, y]->Array.getUnsafe(1))
}

// The unused read of the second case leaves no position behind.
@val external roll: unit => int = "roll"
let deadRead = (a: array<string>) => {
  let r = switch a {
  | [_, "a", "b"] => roll()
  | [_, _, _] => roll()
  | _ => 0
  }
  r + 1
}

// Neither does a function that its only call takes.
type command = Start(int) | Stop
let takenFunction = v =>
  switch v {
  | Start(n) => n
  | Stop => {
      let rec go = i => i > 4 ? i : go(i + roll())
      go(roll())
    }
  }

// The test of an option has the position of the value it reads.
external cast: 'a => 'b = "%identity"
@val external call: 'a => 'b = "call"
let toOption = y =>
  call(Nullable.toOption(cast(Math.Constants.pi)) === cast(1) || cast(y) === Nullable.undefined)
let toOptionOfNull = y =>
  call(Null.toOption(cast(Math.Constants.pi)) === cast(1) || cast(y) === Nullable.undefined)

// `Some` of a function prints as a call, and its only argument has no mark.
let someFunction = x => call(Some(cast(() => call(x))))
let someCall = x => call(Some(cast(call(x))))

// Reading an object has no position, so two tests of one member are equal and
// print as `== null`; those of a record field have two positions and stay.
type nullable = {field: Nullable.t<int>}
let nullishMember = (object: {"member": Nullable.t<int>}) =>
  call(object["member"] === Nullable.null || object["member"] === Nullable.undefined)
let nullishField = (record: nullable) =>
  call(record.field === Nullable.null || record.field === Nullable.undefined)
let objectArgument = () => call({"b": 1, "c": {"d": call(1)}})

// So is a value of another module.
let valueOfModule = () => {
  call({"left": SourceMapPositionsLib.held, "right": call(SourceMapPositionsLib.held)})
  {contents: SourceMapPositionsLib.held}
}

// And a whole module, here with the position of the read.
@module external path: string = "path"
let moduleOfLiteral = y => call({"left": [path, y]->Array.getUnsafe(0), "right": path})

// Two equal cases of which only the name of a variable differs are one case,
// with the position of the first in the order of the strings.
let mergedStrings = f =>
  switch call(0) {
  | "s" => {
      let first = f(1)
      call(first)
    }
  | "" => {
      let second = f(1)
      call(second)
    }
  | _ => call(2)
  }

// The scanner counts characters and the map bytes, so a column after a
// character outside ASCII is OCaml's, not the true one.
/* 日本語 */ let afterComment = roll()
let japanese = f => { f("日本語"); f("é😀"); /* é😀 */ f(call(1)) }
let afterwards = f => f(roll())

// An or-pattern that names the whole tuple.
let namedWhole = (a, b) =>
  switch (call(a), call(b)) {
  | (0, 1) => call((1, 1))
  | ((1, _) | (_, 2)) as whole => call(whole)
  | (3, _) => call((3, 3))
  | _ => call((0, 0))
  }

// What is left of an inlined function has no position of the call.
let inlinedToVariable = (x, y) => SourceMapPositionsLib.second(x, y)
let inlinedInPlaces = (x, y) => {
  let z = SourceMapPositionsLib.second(call(x), y)
  call(SourceMapPositionsLib.second(x, y))
  if call(x) {
    SourceMapPositionsLib.second(x, y)
  } else {
    z + z
  }
}

// Named in each alternative the tuple has to be made, so that the match
// cannot be split into its parts.
let namedInAlternatives = (a, b) =>
  switch (call(a), call(b)) {
  | (1, _) as whole | (_, 2) as whole => call(whole)
  | _ => call(0)
  }

// A store in a constant `switch` loses its position with the unit it gives,
// unless the other case needs a statement.
let cell = ref(0)
let constantStore = () => {
  switch 3n {
  | 3n => cell := 2
  | _ => ignore(roll())
  }
  roll()
}
let constantStoreBesideLoop = () => {
  switch 3n {
  | 3n => cell := 2
  | _ =>
    for _ in 0 to 4 {
      ignore(roll())
    }
  }
  roll()
}

// The case a constant `switch` takes keeps the position of its assignment.
exception Failed(int)
let constantAssignment = (flag, x) => {
  let held = if flag {
    switch call(1) {
    | _ => call(2)
    | exception Failed(n) => n
    }
  } else {
    switch `t` {
    | "" => 2
    | _ => call(x)
    }
  }
  held + held
}

// The position of an external of another file, reached through an include.
include (SourceMapPositionsLib: {let exported: int => int})
