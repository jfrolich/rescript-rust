// Reads of the fields a record rest removed, in the parts of a JSX element.
module React = {
  type element = Jsx.element
  type component<'props> = Jsx.component<'props>
  external component: Jsx.componentLike<'props, Jsx.element> => component<'props> = "%component_identity"
  external int: int => element = "%identity"
  external string: string => element = "%identity"
  type fragmentProps = {children?: element}
  @module("react/jsx-runtime") external jsxFragment: component<fragmentProps> = "Fragment"
  @module("react/jsx-runtime") external jsx: (component<'props>, 'props) => element = "jsx"
  @module("react/jsx-runtime") external jsxKeyed: (component<'props>, 'props, ~key: string=?, @ignore unit) => element = "jsx"
  @module("react/jsx-runtime") external jsxs: (component<'props>, 'props) => element = "jsxs"
  @module("react/jsx-runtime") external jsxsKeyed: (component<'props>, 'props, ~key: string=?, @ignore unit) => element = "jsxs"
  external array: array<element> => element = "%identity"
}
module ReactDOM = {
  external someElement: React.element => option<React.element> = "%identity"
  @module("react/jsx-runtime") external jsx: (string, JsxDOM.domProps) => Jsx.element = "jsx"
  @module("react/jsx-runtime") external jsxKeyed: (string, JsxDOM.domProps, ~key: string=?, @ignore unit) => Jsx.element = "jsx"
  @module("react/jsx-runtime") external jsxs: (string, JsxDOM.domProps) => Jsx.element = "jsxs"
  @module("react/jsx-runtime") external jsxsKeyed: (string, JsxDOM.domProps, ~key: string=?, @ignore unit) => Jsx.element = "jsxs"
}
type props = {a: int, b: string, tag: string, title?: string}
type rest = {title?: string}
module C = {
  let make = (p: props) => {
    let {a: _, b: _, tag: _, ...rest as rest} = p
    <div {...(Obj.magic(rest): JsxDOM.domProps)} id={p.b} tabIndex={p.a}>
      {React.int(p.a)}
      <p key={p.b} />
      <> {React.string(p.b)} </>
    </div>
  }
}
