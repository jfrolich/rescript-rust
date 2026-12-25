// A member of a recursive group reads the modules after it from their blocks:
// the declarations of those stand after it. It reads the ones before it by the
// names of their declarations, which are renamed where members share one.
@val external optionToJson: ('a => string, option<'a>) => string = "optionToJson"
@val external arrayToJson: ('a => string, array<'a>) => string = "arrayToJson"
@val external join: array<string> => string = "join"

let encode = (n: int) => join([])
let decode = (s: string) => 1

module rec Page: {
  type t = {row: option<Row.t>, cells: array<Cell.t>, next: option<Page.t>}
  let encode: t => string
  let decode: string => int
} = {
  type t = {row: option<Row.t>, cells: array<Cell.t>, next: option<Page.t>}
  let encode = v => {
    let {row, cells, next} = v
    let extra = join(["page"])
    join([
      optionToJson(Row.encode, row),
      arrayToJson(Cell.encode, cells),
      optionToJson(Page.encode, next),
      extra,
    ])
  }
  let decode = s => Row.decode(s) + Cell.decode(s)
}
and Row: {
  type t = {cells: array<Cell.t>, page: option<Page.t>, leaf: Leaf.t}
  let encode: t => string
  let decode: string => int
} = {
  type t = {cells: array<Cell.t>, page: option<Page.t>, leaf: Leaf.t}
  let encode = v => {
    let {cells, page, leaf} = v
    let first = arrayToJson(Cell.encode, cells)
    let second = optionToJson(Page.encode, page)
    join([first, second, Leaf.encode(leaf), optionToJson(x => Leaf.encode(x), Some(leaf))])
  }
  let decode = s => Page.decode(s) + Leaf.decode(s)
}
and Cell: {
  type t = {row: option<Row.t>, leaf: option<Leaf.t>}
  let encode: t => string
  let decode: string => int
} = {
  type t = {row: option<Row.t>, leaf: option<Leaf.t>}
  let encode = v => {
    let shown = optionToJson(Leaf.encode, v.leaf)
    join([optionToJson(Row.encode, v.row), shown])
  }
  let decode = s => Row.decode(s)
}
and Leaf: {
  type t = {page: option<Page.t>, name: string}
  let encode: t => string
  let decode: string => int
} = {
  type t = {page: option<Page.t>, name: string}
  let encode = v => join([optionToJson(Page.encode, v.page), v.name])
  let decode = s => Cell.decode(s)
}

let used = (page, row) => join([Page.encode(page), Row.encode(row), arrayToJson(Leaf.encode, [])])

// Modules of a group whose exported fields are constants: each field is bound
// as any other.
@val external count: 'a => int = "count"
module rec Constants: {
  let c: int
  let d: int
} = {
  let h = () => Reader.f(1)
  let () = ignore(count(h))
  let c = 1
  let d = 2
}
and Reader: {
  let f: int => int
  let g: int => int
} = {
  let f = x => Constants.c + x
  let g = x => count(Constants.d) + x + Reader.f(x)
}
count(Reader.f(1))->ignore
count(Constants.c)->ignore

module rec First: {
  let c: int
  let d: string
} = {
  let h = () => Second.f(1)
  let () = ignore(count(h))
  let c = 1
  let d = "d"
}
and Second: {
  let f: int => int
  let g: int => int
} = {
  let f = x => First.c + x + Third.k(x)
  let g = x => count(First.d) + x + Second.f(x)
}
and Third: {
  let k: int => int
  let m: int
} = {
  let k = x => First.c + Second.f(x)
  let m = 3
}
count(First.c + Third.m)->ignore
