// All of these are valid: a variable that is no parameter is renamed, too.
module M0: {
  type t<'p, 'q> = ('p, 'q) constraint 'p = 'q
} = {
  type t<'a, 'b> = ('b, 'a) constraint 'a = 'b
}

module M1: {
  type t<'p> = 'b constraint 'p = list<'b>
} = {
  type t<'q> = 'c constraint 'q = list<'c>
}
let x1: M1.t<list<int>> = 1

module M2: {
  type t<'p> = private 'b constraint 'p = list<'b>
} = {
  type t<'q> = 'c constraint 'q = list<'c>
}

module M3: {
  type t<'p> = private array<'b> constraint 'p = list<'b>
} = {
  type u<'x> = array<'x>
  type t<'q> = u<'c> constraint 'q = list<'c>
}

module M4: {
  type t<'p> = private [> #a('b)] constraint 'p = list<'b>
} = {
  type t<'q> = [#a('c) | #b] constraint 'q = list<'c>
}

module M5: {
  type t<'p> = private {.. "a": 'b} constraint 'p = list<'b>
} = {
  type t<'q> = {"a": 'c, "b": int} constraint 'q = list<'c>
}

type o<'p> = V('b) constraint 'p = list<'b>
module M6: {
  type t<'p> = o<'p> = V('b) constraint 'p = list<'b>
} = {
  type t<'q> = o<'q> = V('c) constraint 'q = list<'c>
}
