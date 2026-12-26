module In = {
  let v = "in"
  module Deep = {
    let v = 2.5
  }
}

module F = (X: {let v: int}) => {
  let v = X.v
  module Own = In
}
