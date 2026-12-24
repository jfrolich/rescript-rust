open Mocha
open Test_utils

describe(__MODULE__, () => {
  test("a mutable field", () =>
    eq(__LOC__, (Same_name_export_field.M.k, Same_name_export_field.k), (1, 5))
  )
  test("a ref", () =>
    eq(__LOC__, (Same_name_export_ref.M.contents, Same_name_export_ref.contents), (1, 5))
  )
  test("changed by a call", () =>
    eq(__LOC__, (Same_name_export_call.M.k, Same_name_export_call.k), (1, 5))
  )
  test("the export comes first", () =>
    eq(__LOC__, (Same_name_export_first.M.k, Same_name_export_first.k), (5, 1))
  )
  test("beside a function that reads it", () =>
    eq(
      __LOC__,
      (Same_name_export_function.before, Same_name_export_function.M.k, Same_name_export_function.k),
      (1, 1, 5),
    )
  )
  test("an include", () =>
    eq(__LOC__, (Same_name_export_include.M.k, Same_name_export_include.k), (2, 2))
  )
})
