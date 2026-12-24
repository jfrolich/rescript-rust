// The first members of a `let rec` that mention no member leave the group.
@val external eff: int => int = "eff"
@val external log: 'a => unit = "console.log"
type rec node = {v: int, next: unit => int}
type rec cell = {w: int, self: unit => cell}

let oneRecord = n => {
  let rec o: node = {v: n, next: () => o.v + 1}
  o
}
let effect = n => {
  let rec o: node = {v: eff(n), next: () => o.v + 1}
  o
}
let itself = n => {
  let rec c: cell = {w: n, self: () => c}
  c
}

// `first` and `second` leave; `third` names itself, so `last` stays too.
let heads = n => {
  let rec first = () => n
  and second: node = {v: 2, next: () => first() + 1}
  and third = x => x > 0 ? third(x - 1) : last()
  and last = () => eff(3)
  first() + second.next() + third(4)
}
let middle = n => {
  let rec one = x => x > 0 ? one(x - 1) : n
  and two = () => eff(2)
  and three = () => one(3)
  two() + three()
}

// Nothing is left of the group, but it stays between the binding and the body.
let emptied = n => {
  let rec first: node = {v: eff(6), next: () => n}
  and second: node = {v: 4, next: () => {log(second.v); n}}
  first.v
}

// An empty group before a self call: the function is a loop.
let rec loops = n =>
  if n <= 0 {
    n
  } else {
    let rec unused: node = {v: 5, next: () => unused.v}
    loops(n - 1)
  }
let rec loopsUnderTest = n =>
  if n <= 0 {
    n
  } else {
    let rec unused: node = {v: 5, next: () => unused.v}
    if n > 10 {
      loopsUnderTest(n - 2)
    } else {
      eff(n)
    }
  }

let nested = n => {
  let rec outer = x => {
    let rec inner: node = {v: x, next: () => inner.v + 1}
    and mentions = y => y > 0 ? outer(y - 1) : inner.next()
    mentions(x - 1)
  }
  and other = () => {
    let rec free = () => 5
    and own = z => z > 0 ? own(z - 1) : free()
    own(n)
  }
  outer(n) + other()
}

let rec exported: node = {v: 3, next: () => exported.v + 1}
and pair = () => exported.next()
and again = x => x > 0 ? again(x - 1) : pair()

%%private(
  let rec hidden = () => 1
  and used = x => x > 0 ? used(x - 1) : hidden()
)
let useHidden = used(2)

module M = {
  let rec inModule: node = {v: 1, next: () => inModule.v}
  and after = () => inModule.next()
}

module rec Even: {
  let even: int => bool
} = {
  let even = n => n == 0 || Odd.odd(n - 1)
}
and Odd: {
  let odd: int => bool
} = {
  let odd = n => n != 0 && Even.even(n - 1)
}
module rec Alone: {
  let value: int => int
} = {
  let value = n => n + 1
}

// An empty group inside a member: `methods.first` is read before the end of
// the declaration of `methods`, so the read stays.
type methods = {first: unit => int, second: unit => int, third: unit => int}

@val external opaque: 'a => int = "opaque"

let emptyGroupInAMember = () => {
  let rec helper = k => {
    let rec unused: node = {v: k, next: () => unused.v}
    opaque(methods.second) + opaque(unused) + k
  }
  and methods = {
    first: () => opaque(methods.first),
    second: () => helper(1) + helper(2),
    third: () => opaque(methods.first),
  }
  (methods.first, helper)
}
