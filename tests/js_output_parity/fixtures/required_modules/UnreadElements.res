// A module named by an element nothing reads. In a function the declaration of
// the element stays in the program and imports its module. At the top it goes:
// Effects is imported for its effect, Stdlib_Int not at all.
@val external log: 'a => unit = "console.log"
@val external eff: int => int = "Number"
%%private(let p = (Effects.fn, Int.fromString, eff(1)))
%%private(let (_, _, q) = p)
log(q)
