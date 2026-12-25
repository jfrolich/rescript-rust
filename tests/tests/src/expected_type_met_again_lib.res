type outcome<'a> = result<'a, int>
type again<'a> = outcome<'a>
type box<'a, 'b> = {value: 'a, size: 'b}
type sized<'a> = box<'a, int>

let outcome: int => outcome<'a> = size => Error(size)
let again: int => again<'a> = size => Error(size)
let count = (size): outcome<int> => size > 5 ? Ok(size) : Error(size)
let countAgain = (size): again<int> => size > 5 ? Ok(size) : Error(size)
let sized = (size): sized<int> => {value: size, size}
