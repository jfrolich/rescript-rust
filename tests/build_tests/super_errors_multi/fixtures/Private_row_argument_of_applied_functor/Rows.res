module M: {
  type t<'a> = private [> #a('a)]
  let mk: 'a => t<'a>
} = {
  type t<'a> = [#a('a) | #b]
  let mk = x => #a(x)
}
