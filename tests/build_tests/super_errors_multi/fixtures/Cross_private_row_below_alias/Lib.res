module M = {
  type h = private [> #z]
  let rec g = (): h => g()
}
