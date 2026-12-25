// A throw is a statement; what takes its value takes `undefined`.
@val external log: 'a => unit = "log"
@val external test: 'a => bool = "test"
@val external one: int => int = "one"

let argument = a =>
  one({
    log(1)
    {
      let q = ref({
        log(3)
        throw(Not_found)
      })
      log(q.contents)
    }
    5
  }) +
  a

let bound = a => {
  let t = test(a) || throw(Not_found)
  if t {
    log(1)
  } else {
    log(2)
  }
}

let orElse = a =>
  if test(a) || throw(Not_found) {
    log(1)
  } else {
    log(2)
  }

let andThen = a =>
  if test(a) && {
      log(3)
      throw(Not_found)
    } {
    log(1)
  } else {
    log(2)
  }
