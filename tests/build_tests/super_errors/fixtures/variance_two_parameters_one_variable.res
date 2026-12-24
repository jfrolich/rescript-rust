// 'p and 'q are one variable, so the sign of 'q is broken too.
type a<+'p, -'q> = {x: ('p as 'q)}
