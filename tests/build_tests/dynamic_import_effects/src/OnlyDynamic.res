@val external see: string => unit = "see"
let load = () => import(Late.other)
see("OnlyDynamic")
