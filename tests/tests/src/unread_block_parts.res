// The parts of a matched block that no case reads leave nothing behind, so
// the code of a case is not kept apart from the `try` or the test before it.
@@warning("-8")

let afterCall = (x, f) =>
  switch f() {
  | _ =>
    switch #K(x) {
    | #K(_) => "ok"
    }
  | exception Not_found => "not found"
  }

type pair<'a, 'b> = {left: 'a, right: 'b}
type tag = [#A(int) | #B(int) | #C(string) | #D(option<int>) | #E(int)]

let bothSides = (p: tag, q: tag) =>
  switch {left: p, right: q} {
  | {left: #A(_) | #B(_) | #C("s") | #D(Some(_)), right: #A(_)} => 0
  | {left: #A(_) | #B(_) | #C("s") | #D(Some(_)), right: #C(_)} => 1
  | {left: #A(_) | #B(_) | #C("s") | #D(Some(_)), right: _} => 2
  }
