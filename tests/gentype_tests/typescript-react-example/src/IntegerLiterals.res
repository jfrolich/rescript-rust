// Every spelling of the integer in `@as`, and the label that counts on from it.
// `@int` outside an external is an unused attribute (warning 101).
@@warning("-101")

@genType
type hexadecimal = array<@int [#a | @as(0x10) #b | #c]>

@genType
type separated = array<@int [#a | @as(1_000) #b | #c]>

@genType
type negative = array<@int [#a | @as(-0b11) #b | #c]>

@genType
type wide = array<@int [#a | @as(4294967296) #b | #c | @as(0x7fffffffffffffff) #d | #e]>

@genType
type wrapped = array<@int [#a | @as(4611686018427387903) #b | #c]>
