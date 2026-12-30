let strings: Shapes.t<string> = Shapes.make("a")
let floats: Shapes.t<float> = Shapes.id({b: [(1.5, 1)]})

let ofVariant = (v: Shapes.v<'a>) =>
  switch v {
  | One({b}) => Array.getUnsafe(b, 0)
  | Two({more}) => Some(more)
  }

let (text, _) = Shapes.first(Shapes.id(strings))
let (number, _) = Shapes.first(floats)

let results = (
  text->String.toUpperCase,
  number +. 1.,
  ofVariant(One({b: [Some("b")]}))->Option.map(String.toUpperCase(_)),
  ofVariant(Two({b: [(1, 1)], more: 3}))->Option.map(n => n + 1),
)
