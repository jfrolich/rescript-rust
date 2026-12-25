@@jsxConfig({version: 4, module_: "J"})
module J = {
  type element = Jsx.element
  type component<'p> = 'p => element
  @module("r") external jsx: (component<'p>, 'p) => element = "jsx"
  @module("r") external jsxs: (component<'p>, 'p) => element = "jsxs"
  @module("r") external jsxKeyed: (component<'p>, 'p, ~key: string=?, @ignore unit) => element = "jsx"
  external array: array<element> => element = "%identity"
}
module C = {
  type props = {a?: int, b?: int, children?: J.element}
  @module("c") external make: J.component<props> = "C"
}
@val external p: int => C.props = "p"
// A spread and `children` of a component whose element is a call.
let a = x => <C {...p(1)} b=x />
let b = (x, y) => <C {...p(x)} b={[0, x]->Array.getUnsafe(1)}> {[y, y]->Array.getUnsafe(0)} </C>
let c = (x, y) => <C b=x> {[y, y]->Array.getUnsafe(0)} </C>
