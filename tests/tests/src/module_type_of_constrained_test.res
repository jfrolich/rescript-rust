open Mocha
open Test_utils
open Module_type_of_constrained

let name = switch Z.Q.Sub.In.k {
| Sub.W.In.K(name) => name
}

describe(__MODULE__, () => {
  test("the constraint keeps the type", () => eq(__LOC__, name, "of Sub"))
  test("a functor reads its argument", () =>
    eq(
      __LOC__,
      [ReadSub.nested, ReadSub.direct, ReadOther.nested, ReadOther.direct],
      ["Sub shows of Sub", "Sub shows of Sub", "Other shows of Other", "Other shows of Other"],
    )
  )
  test("an open reads the opened module", () =>
    eq(__LOC__, [opened, unopened], ["Other shows of Other", "Sub shows of Sub"])
  )
})
