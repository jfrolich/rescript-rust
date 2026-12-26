// Each statement that does not return is reported at its last expression. An
// `await` stands where its operand does, and a `switch` on `true` and `false` is
// an `if`, whose first branch is that of `true`.
let first = async () => {
  await throw(Not_found)
  1
}

let nested = async () => {
  await (await throw(Not_found))
  1
}

let falseFirst = b => {
  switch b {
  | false => throw(Failure("false"))
  | true => throw(Failure("true"))
  }
  1
}

let trueFirst = b => {
  switch b {
  | true => throw(Failure("true"))
  | false => throw(Failure("false"))
  }
  1
}

let both = async b => {
  switch b {
  | false => throw(Not_found)
  | true => await throw(Not_found)
  }
  1
}
