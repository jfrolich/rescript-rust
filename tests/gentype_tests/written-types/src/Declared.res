// Nothing here is annotated: GenType reads these declarations for the props of Use alone,
// and writes a field's type under the name it has here.
type same<'b> = Base.pair<'b, 'b>
type again<'k> = same<'k>
type rec tree<'n> = {value: 'n, below: forest<'n>}
and forest<'m> = array<tree<'m>>
type writtenprops<'c, 'r> = {
  own: again<'c>,
  other: Base.pair<'c, int>,
  text: Base.text,
  deep: Base.Inner.deep<'c>,
  through: Base.Same.deep<'c>,
  pinned: Base.constrained<int>,
  tree: tree<'r>,
  callback: (~name: string, ~count: int=?, 'c) => 'r,
  both: ((int, 'c)) => unit,
  maybe: option<'r>,
  mutable changes?: string,
}
type beforeprops = {it: nullable<int>}
type nullable<'a> = array<'a>
type afterprops = {it: nullable<int>}
type aliasprops<'z> = writtenprops<'z, string>
// What only a constraint of `Base` says of the parameter, by the path of the alias.
type fixedprops<'a> = {fixed: Base.Same.fixed<'a>, held: Base.Same.held<'a>}
