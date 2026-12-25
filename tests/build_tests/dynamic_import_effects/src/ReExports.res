// The exported constant is asked for, although its value is known here.
@val external see: string => unit = "see"
let load = () => import(ReExported.other)
module F = (M: {let k: bool}) => {
  let z = M.k
}
include F(ReExported)
see("ReExports")
