@unboxed type rec t = Box(array<t>)

let rec x = Box(y)
and y = [x]

Console.log(x)
