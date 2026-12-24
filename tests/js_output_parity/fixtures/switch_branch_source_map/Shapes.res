// Shared by the files of this fixture.
type color = Red | Green | Blue | Black
type shape = Circle(int) | Square(int) | Line(int) | Dot(int)
type node = Empty | Unknown | Leaf(int) | Pair(int) | Tree(int)
type one = Nothing | Just(int)
@unboxed type rec json = @as(null) Null | Bool(bool) | Num(float) | Str(string) | Arr(array<json>)
@unboxed type mixed = Text(string) | Auto | Off

@val external use: 'a => unit = "use"
@val external num: 'a => int = "num"
