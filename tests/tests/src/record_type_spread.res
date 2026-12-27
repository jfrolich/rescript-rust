type x = {x: int}

type y = {
  y: int,
  ...x,
}

let getY = (v: y) => v.y
let getX = (v: y) => v.x

let v: y = {y: 3, x: 3}

type f<'a> = {
  a: string,
  b: 'a,
  c: option<'a>,
  d: option<result<'a, 'a>>,
}

type d<'a> = {
  ...f<'a>,
}

let d: d<int> = {
  a: "",
  b: 1,
  c: None,
  d: Some(Ok(1)),
}

type rn<'aaa> = {c: option<'aaa>}

type withRenamedTypeVariable<'bbb> = {
  ...rn<'bbb>,
}

let x: withRenamedTypeVariable<bool> = {
  c: Some(true),
}

type rnAsString = {
  ...rn<string>,
}

let x: rnAsString = {
  c: Some("hello"),
}

module DeepSub = {
  type t<'a, 'b> = {
    x: result<'a, 'b>,
    z: [#One | #Two('a) | #Three('b)],
  }

  type d = {
    ...t<int, int>,
  }

  let d: d = {
    x: Ok(1),
    z: #Two(1),
  }
}

type variant<'f> = One({...f<int>}) | Two({...f<string>}) | Three({...f<'f>})

let v1 = One({a: "", b: 1, c: None, d: None})
let v2 = Two({a: "", b: "1", c: None, d: None})
let v3 = Three({a: "", b: true, c: None, d: None})

// The arguments of an abbreviation go to the parameters of the record as written.
type pair<'first, 'second> = {first: 'first, second: 'second}
type swapped<'p, 'q> = pair<'q, 'p>
type swappedSpread = {...swapped<int, string>}
let swappedSpread: swappedSpread = {first: 1, second: "b"}

// The binder of a polymorphic field has its own variable, also with the name of a parameter.
type own<'z> = {value: 'z, identity: 'z. 'z => 'z}
type ownSpread = {...own<int>}
let ownSpread: ownSpread = {value: 1, identity: x => x}
let ownIdentity = ownSpread.identity("")

// A record of a module of this file, also through an alias of the module. The type of a
// field is one of the module.
module Original = {
  type inner = {name: string}
  type outer = {inner: inner}
}
module Alias = Original
type throughAlias = {...Alias.outer, count: int}
let throughAlias: throughAlias = {inner: {name: "a"}, count: 1}
type ofModule = {...Original.outer}
let inner: Original.inner = {name: "b"}
let ofModule: ofModule = {inner: inner}

// The abbreviation of an enumeration of a module, through an alias of the module, is
// compared as the enumeration is: with ===.
module Kinds = {
  type kind = First | Second
}
module KindsAlias = Kinds
type kind = KindsAlias.kind
let sameKind = (a: kind, b: kind) => a == b
