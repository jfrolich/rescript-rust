let f = async (p: promise<promise<int>>) => {
  await (await p)
  1
}
