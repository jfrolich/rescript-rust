// The flat export of a nested `make` follows the program, so a pure expression
// before it is a statement of its own and no use of what it reads.
@val external f: 'a => int = "f"
@val external g: 'a => unit = "g"
type whole = {first: int, second: int}
type part = {second: int}
module Button = {
  let make = n => n + 1
}
let whole: whole = {first: f(1), second: 3}
let {first: _, ...part as part} = whole
g(part)
ignore(whole.first)
