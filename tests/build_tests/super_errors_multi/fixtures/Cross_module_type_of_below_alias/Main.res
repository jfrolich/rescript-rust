// `Lib.Top.I` is `Lib.M.I`: an alias ends where its first name does.
module A = Lib.Top.I
module B: module type of A = {
  type t = Other
}
