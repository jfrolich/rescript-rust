open Mocha
open Test_utils

type shape = A | B | C | D | E | F(int) | G(int)

describe(__MODULE__, () => {
  test("while loop break and continue", () => {
    let values = ref(list{})
    let i = ref(0)

    while i.contents < 6 {
      i := i.contents + 1

      if i.contents == 2 {
        continue
      }

      if i.contents == 5 {
        break
      }

      values := list{i.contents, ...values.contents}
    }

    eq(__LOC__, [1, 3, 4], values.contents->List.reverse->List.toArray)
  })

  test("switch inside while targets the loop", () => {
    let values = ref(list{})
    let i = ref(0)

    while i.contents < 6 {
      i := i.contents + 1

      switch i.contents {
      | 2 => continue
      | 5 => break
      | _ => values := list{i.contents, ...values.contents}
      }
    }

    eq(__LOC__, [1, 3, 4], values.contents->List.reverse->List.toArray)
  })

  // Keep a JS `switch` in the generated output so this exercises labeled loop control.
  test("string switch inside while targets the loop via JS switch", () => {
    let values = ref(list{})
    let i = ref(0)

    while i.contents < 6 {
      i := i.contents + 1

      let state = switch i.contents {
      | 2 => "skip"
      | 5 => "stop"
      | _ => "keep"
      }

      switch state {
      | "skip" => continue
      | "stop" => break
      | _ => values := list{i.contents, ...values.contents}
      }
    }

    eq(__LOC__, [1, 3, 4], values.contents->List.reverse->List.toArray)
  })

  test("for loop break and continue", () => {
    let values = ref(list{})

    for i in 0 to 5 {
      if i == 1 {
        continue
      }

      if i == 4 {
        break
      }

      values := list{i, ...values.contents}
    }

    eq(__LOC__, [0, 2, 3], values.contents->List.reverse->List.toArray)
  })

  test("braced break expression in value position compiles", () => {
    let reached = ref(false)
    let acceptUnit = (_: unit) => ()

    while true {
      let x = {break}
      acceptUnit(x)
      reached := true
    }

    eq(__LOC__, false, reached.contents)
  })

  test("braced continue expression in value position compiles", () => {
    let values = ref(list{})
    let acceptUnit = (_: unit) => ()

    for i in 0 to 3 {
      if i == 1 {
        let x = {continue}
        acceptUnit(x)
      }

      values := list{i, ...values.contents}
    }

    eq(__LOC__, [0, 2, 3], values.contents->List.reverse->List.toArray)
  })

  test("switch inside for targets the loop", () => {
    let values = ref(list{})

    for i in 0 to 5 {
      switch i {
      | 1 => continue
      | 4 => break
      | _ => values := list{i, ...values.contents}
      }
    }

    eq(__LOC__, [0, 2, 3], values.contents->List.reverse->List.toArray)
  })

  // Keep a JS `switch` in the generated output so this exercises labeled loop control.
  test("string switch inside for targets the loop via JS switch", () => {
    let values = ref(list{})

    for i in 0 to 5 {
      let state = switch i {
      | 1 => "skip"
      | 4 => "stop"
      | _ => "keep"
      }

      switch state {
      | "skip" => continue
      | "stop" => break
      | _ => values := list{i, ...values.contents}
      }
    }

    eq(__LOC__, [0, 2, 3], values.contents->List.reverse->List.toArray)
  })

  test("for..of loop break and continue", () => {
    let values = ref(list{})

    for i of [0, 1, 2, 3, 4, 5]->Array.asIterable {
      if i == 1 {
        continue
      }

      if i == 4 {
        break
      }

      values := list{i, ...values.contents}
    }

    eq(__LOC__, [0, 2, 3], values.contents->List.reverse->List.toArray)
  })

  test("switch inside for..of targets the loop", () => {
    let values = ref(list{})

    for i of [0, 1, 2, 3, 4, 5]->Array.asIterable {
      switch i {
      | 1 => continue
      | 4 => break
      | _ => values := list{i, ...values.contents}
      }
    }

    eq(__LOC__, [0, 2, 3], values.contents->List.reverse->List.toArray)
  })

  // Keep a JS `switch` in the generated output so this exercises labeled loop control.
  test("string switch inside for..of targets the loop via JS switch", () => {
    let values = ref(list{})

    for i of [0, 1, 2, 3, 4, 5]->Array.asIterable {
      let state = switch i {
      | 1 => "skip"
      | 4 => "stop"
      | _ => "keep"
      }

      switch state {
      | "skip" => continue
      | "stop" => break
      | _ => values := list{i, ...values.contents}
      }
    }

    eq(__LOC__, [0, 2, 3], values.contents->List.reverse->List.toArray)
  })

  // A condition that compiles to statements runs at the start of the JS loop
  // body, and a continue must run it again
  test("while condition with statements, and break and continue", () => {
    let values = ref(list{})
    let i = ref(0)

    while {
      let next = i.contents + 1
      i := next
      next < 6
    } {
      if i.contents == 2 {
        continue
      }

      if i.contents == 5 {
        break
      }

      values := list{i.contents, ...values.contents}
    }

    eq(__LOC__, [1, 3, 4], values.contents->List.reverse->List.toArray)
  })

  test("break in the condition of an inner while targets the outer loop", () => {
    let values = ref(list{})
    let i = ref(0)

    while i.contents < 6 {
      i := i.contents + 1
      let j = ref(0)

      while {
        if i.contents == 4 {
          break
        }
        j := j.contents + 1
        j.contents < i.contents
      } {
        ()
      }

      values := list{j.contents, ...values.contents}
    }

    eq(__LOC__, [1, 2, 3], values.contents->List.reverse->List.toArray)
  })

  test("break in a handler that two cases share leaves the loop", () => {
    let run = (x, n) => {
      let seen = []
      for i in 0 to 2 {
        seen->Array.push(`${i->Int.toString}`)
        switch x {
        | A => seen->Array.push("a")
        | B | F(_) =>
          if n > 1 {
            seen->Array.push("x")
          } else {
            break
          }
        | C | G(_) =>
          if n > 2 {
            seen->Array.push("y")
          } else {
            seen->Array.push("z")
          }
        | _ => seen->Array.push("w")
        }
      }
      seen->Array.join(" ")
    }

    eq(__LOC__, "0", run(B, 1))
    eq(__LOC__, "0", run(F(1), 1))
    eq(__LOC__, "0 x 1 x 2 x", run(B, 2))
    eq(__LOC__, "0 z 1 z 2 z", run(G(1), 1))
    eq(__LOC__, "0 w 1 w 2 w", run(D, 1))
  })

  test("break in a handler of a match on a pair leaves the loop", () => {
    let run = (x, y, n) => {
      let seen = []
      let i = ref(0)
      while i.contents < 4 {
        i := i.contents + 1
        seen->Array.push(i.contents->Int.toString)
        switch (x, y) {
        | (Some(1), 1) | (None, 2) =>
          if n > 1 {
            seen->Array.push("x")
          } else {
            break
          }
        | (Some(2), 1) | (None, 3) =>
          if n > 1 {
            seen->Array.push("y")
          } else {
            break
          }
        | (Some(_), 5) => seen->Array.push("p")
        | _ => seen->Array.push("q")
        }
      }
      seen->Array.join(" ")
    }

    eq(__LOC__, "1", run(Some(1), 1, 1))
    eq(__LOC__, "1", run(None, 3, 1))
    eq(__LOC__, "1 x 2 x 3 x 4 x", run(None, 2, 2))
    eq(__LOC__, "1 p 2 p 3 p 4 p", run(Some(9), 5, 1))
  })
})
