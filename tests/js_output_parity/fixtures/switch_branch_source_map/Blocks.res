// A branch that starts with a tuple or a record: its fields are bound before it
// (compiler/core/js_pass_flatten_and_mark_dead.ml:207-268) and only the block
// itself keeps the position.
type xy = {x: float, y: float}
type o = {pos: xy}
type b = Brick | Other | Q(int)
@val external mk: ((float, float), int) => int = "mk"
@val external use: 'a => unit = "use"
let small = (t, o) =>
  switch t {
  | Brick =>
    let pos = (o.pos.x, o.pos.y)
    let p1 = mk(pos, 1)
    let p2 = mk(pos, 2)
    list{p1, p2}
  | _ => list{}
  }
let tuples = (t, o) =>
  switch t {
  | "a" =>
    let pos = (o.pos.x, o.pos.y)
    let p1 = mk(pos, 1)
    let p2 = mk(pos, 2)
    list{p1, p2}
  | "b" => list{1}
  | _ => 
    let pos = (o.pos.x, o.pos.y)
    let p1 = mk(pos, 3)
    let p2 = mk(pos, 2)
    list{p1, p2}
  }
let records = (t, o) =>
  switch t {
  | "a" =>
    let pos = o.pos.x
    let p1 = mk((pos, pos), 1)
    list{p1, p1}
  | "b" => list{1}
  | _ => 
    let pos = {x: o.pos.x, y: 3.}
    use(pos)
    use(pos.x)
    use(pos.x)
    use(pos)
    list{1}
  }
