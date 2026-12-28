// `I` says `o` of the module around it, which is `Units.M` also below `N`.
module N = Units.M
let _: unit = N.I.v
