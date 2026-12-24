// JSX that is kept: where an element stands decides its indentation.
// SealJsx.ocaml.js is what the OCaml compiler writes of it:
// bsc -nopervasives -w -a -bs-jsx 4 -bs-jsx-module Gen -bs-jsx-preserve SealJsx.res
module Gen = {
  type element
  type component<'props> = 'props => element
  external component: component<'props> => component<'props> = "%identity"
  external string: string => element = "%identity"
  external array: array<element> => element = "%identity"
  @module("gen/jsx-runtime") external jsx: (component<'props>, 'props) => element = "jsx"
  @module("gen/jsx-runtime") external jsxs: (component<'props>, 'props) => element = "jsxs"
  type fragmentProps = {children?: element}
  @module("gen/jsx-runtime") external jsxFragment: component<fragmentProps> = "Fragment"
  module Elements = {
    type props = {title?: string, children?: element, onClick?: unit => unit}
    @module("gen/jsx-runtime") external jsx: (string, props) => element = "jsx"
    @module("gen/jsx-runtime") external jsxs: (string, props) => element = "jsxs"
    external someElement: element => option<element> = "%identity"
  }
}

external g: unit => unit = "g"
external bool: unit => bool = "bool"

module Box = {
  @react.component
  let make = (~children, ~name) => <p title={name}> {children} </p>
}

let nested = name =>
  <div>
    <Box name>
      <p> {Gen.string(name)} </p>
      <p> <i> {bool() ? <b /> : <u> {Gen.string("u")} </u>} </i> </p>
    </Box>
    <> <p title="t" onClick={() => {
          g()
          g()
        }} /> </>
  </div>
let sequence = () =>
  <p
    title={
      g()
      "t"
    }>
    {
      g()
      Gen.string("s")
    }
  </p>
let inside = () => {
  if bool() {
    g()
  }
  [<p />, <p> {Gen.string("s")} </p>]
}
