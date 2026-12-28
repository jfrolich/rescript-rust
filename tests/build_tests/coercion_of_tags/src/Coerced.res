// The constraint of another file makes every tag required.
let field = (x: Tags.held<_>) => (x.value :> string)

let constructor = x =>
  switch x {
  | Tags.Wrapped(_, value) => (value :> Tags.target)
  }

let closed = (x: Tags.held<[#A | #B]>) => (x.value :> Tags.target)

let results = [
  field(Tags.make()),
  Tags.make().value :> string,
  Tags.name(constructor(Tags.wrap())),
  Tags.name(closed(Tags.make())),
]
