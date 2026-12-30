module T = {
  type o = {a: int}
  type r = {o: o}

  module Add = {
    let val = {a: 1}
    let fn = (): o => {a: 1}
    let rec_ = (): r => {o: {a: 1}}
    type q = {f: o}
    let lab: q = {f: {a: 1}}
    type w = C(o)
    let con: w = C({a: 1})
    exception E(o)
    type ab = option<o>
    let abb: ab = Some({a: 1})

    module In = {
      let val = {a: 1}
      let fn = (): o => {a: 1}
      let rec_ = (): r => {o: {a: 1}}
      type q = {f: o}
      let lab: q = {f: {a: 1}}
      type w = C(o)
      let con: w = C({a: 1})
      exception E(o)
      type ab = option<o>
      let abb: ab = Some({a: 1})

      module Deep = {
        let val = {a: 1}
        let fn = (): o => {a: 1}
        let rec_ = (): r => {o: {a: 1}}
        type q = {f: o}
        let lab: q = {f: {a: 1}}
        type w = C(o)
        let con: w = C({a: 1})
        exception E(o)
        type ab = option<o>
        let abb: ab = Some({a: 1})
      }
    }
  }
}

module Top = T
module Last = Top
