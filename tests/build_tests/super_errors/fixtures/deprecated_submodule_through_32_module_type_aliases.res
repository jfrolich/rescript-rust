module type S0 = {
  @deprecated("Sub is old")
  module Sub: {
    type t = int
  }
}

module type S1 = S0
module type S2 = S1
module type S3 = S2
module type S4 = S3
module type S5 = S4
module type S6 = S5
module type S7 = S6
module type S8 = S7
module type S9 = S8
module type S10 = S9
module type S11 = S10
module type S12 = S11
module type S13 = S12
module type S14 = S13
module type S15 = S14
module type S16 = S15
module type S17 = S16
module type S18 = S17
module type S19 = S18
module type S20 = S19
module type S21 = S20
module type S22 = S21
module type S23 = S22
module type S24 = S23
module type S25 = S24
module type S26 = S25
module type S27 = S26
module type S28 = S27
module type S29 = S28
module type S30 = S29
module type S31 = S30
module type S32 = S31

module M: S32 = {
  module Sub = {
    type t = int
  }
}

let y: M.Sub.t = 1
