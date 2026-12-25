// Values whose types are found after their bindings.
let count = {contents: 1}
let numbers = {contents: None}
let fill = numbers.contents = Some(list{1})
let pair = {contents: None}
let set = pair.contents = Some((1, "a"))
