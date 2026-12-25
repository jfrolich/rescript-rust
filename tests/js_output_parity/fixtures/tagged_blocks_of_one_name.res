// Two types whose constructors have the same names and other tags: the cases
// that match on them are not one case.
@scope("JSON") @val external parse: string => 'a = "parse"

type old = Circle(int) | Square(int) | Line(int)
type current = | @as("Square") Circle(int) | @as("Circle") Square(int) | Line(int)

let read = (version, text) =>
  switch version {
  | "v1" =>
    switch (parse(text): old) {
    | Circle(_) => 1
    | Square(_) => 2
    | Line(_) => 3
    }
  | "none" => 0
  | "v2" =>
    switch (parse(text): current) {
    | Circle(_) => 1
    | Square(_) => 2
    | Line(_) => 3
    }
  | _ => -1
  }

Console.log((read("v1", `{"TAG":"Circle"}`), read("v2", `{"TAG":"Circle"}`)))
