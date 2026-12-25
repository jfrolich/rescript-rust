@unboxed type rec t<'a> = {x: u<'a>} and u<'a> = s<'a> 
@unboxed and s<'b> = S(int)

@unboxed and p<'z> = P(k<'z>) and k<'a> = q<'a, int> and q<'a, 'b> = 'a
let a = (x: t<string>, y: t<string>) => x == y
let b = (x: p<int>, y: p<int>) => x == y
let c = (x: p<string>, y: p<string>) => x != y
let d = (x: s<string>, y: s<string>) => x > y
let e = (x: q<bool, string>, y) => x === y
let mk = (x: string) => P(x)
