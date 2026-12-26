/* A tag function is never `undefined`, so `Some` of one is the function. */
@notUndefined type tag = taggedTemplate<int, string>

let some = (tag: taggedTemplate<int, string>) => Some(tag)
let someAbbreviated = (tag: tag) => Some(tag)
let get = (tag: option<taggedTemplate<int, string>>) =>
  switch tag {
  | Some(tag) => Some(tag)
  | None => None
  }
