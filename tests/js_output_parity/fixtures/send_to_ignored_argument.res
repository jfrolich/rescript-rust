// The object of a `@send` external can be an argument that is ignored.
@val external make: unit => 'a = "make"
@val external other: unit => 'a = "other"

@send external one: (@ignore 'a) => int = "one"
@send external two: (@ignore 'a, @ignore 'b) => int = "two"
@send external labelled: (~self: @ignore array<int>) => int = "labelled"
@send @scope("inner") external scoped: (@ignore array<int>, ~extra: @ignore int) => int = "scoped"

let a = () => one(make())
let b = () => two(make(), other())
let c = () => labelled(~self=[other()])
let d = () => scoped([make()], ~extra=other())
let e = (x: int) => x->one
