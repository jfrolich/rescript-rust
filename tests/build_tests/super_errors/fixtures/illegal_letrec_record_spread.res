type two = {one: unit => int, other: int}

let f = () => {
  let rec x = {...x, other: 1}
  x.one()
}
