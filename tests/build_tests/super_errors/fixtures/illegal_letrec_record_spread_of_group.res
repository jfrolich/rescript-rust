type two = {one: unit => int, other: int}

let rec x = {...y, other: 1}
and y = {one: () => 1, other: 2}

Console.log(x)
