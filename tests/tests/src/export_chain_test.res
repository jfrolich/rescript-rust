open Mocha
open Test_utils

describe(__MODULE__, () => {
  test("a variable that is assigned", () =>
    eq(__LOC__, (Export_chain_assigned.n, Export_chain_assigned.twice()), (35, 70))
  )
  test("from a module", () =>
    eq(__LOC__, (Export_chain_module.M.total, Export_chain_module.total), (2, 8))
  )
  test("a function", () => eq(__LOC__, Export_chain_function.f(3), 30))
  test("a JavaScript global", () =>
    eq(__LOC__, (Export_chain_global.M.cur, Export_chain_global.cur), (1, 2))
  )
})
