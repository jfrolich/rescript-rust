// An argument that names a type of the same signature is expanded to meet the
// constraint of its parameter, as it is in a structure.
module type S = {
  type l = int
  type c<'p> constraint 'p = int
  type u = c<l>
}

module Handlers = (
  X: {
    type ev = {"id": int}
    type handler<'e> = {on: 'e => int} constraint 'e = {..}
    let event: ev
    let use: handler<ev> => int
  },
) => {
  let result = X.use({on: event => event["id"] + X.event["id"]})
}

module Applied = Handlers({
  type ev = {"id": int}
  type handler<'e> = {on: 'e => int} constraint 'e = {..}
  let event = {"id": 2}
  let use = (handler: handler<ev>) => handler.on(event)
})

// `l` is another type in each signature: after the inner one, the outer again.
type l = string
module type Nested = {
  type l = int
  module type Inner = {
    type l = bool
    type c<'p> constraint 'p = bool
    type u = c<l>
  }
  type c<'p> constraint 'p = int
  type u = c<l>
}
type c<'p> constraint 'p = string
type u = c<l>
