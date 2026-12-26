module Length = {
  type t = Meters(int)
  type o = option<t>
  module Area = {
    type t = Square(int)
    let v: option<t> = None
  }
}
module Size = Length
