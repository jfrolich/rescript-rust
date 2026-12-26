let f = async (p: promise<int>) =>
  for x of await p {
    let _ = x
  }
