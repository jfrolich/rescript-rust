let two = (a, b) => a + b
let known = ignore(two)
let partial = ignore(two, ...)
let own = (f: (int, int) => int) => f(1, 2)
let other = own(two, ...)
