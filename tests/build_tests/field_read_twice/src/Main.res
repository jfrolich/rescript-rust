// A value named `param` that several patterns take apart. The variables of every
// pattern are used, so each has to be declared.
type t = {a: int, b?: int, c: int}
type large = {a: int, c: int, o?: int, p?: int, n0?: int, n1?: int, n2?: int, n3?: int, n4?: int, n5?: int, n6?: int, n7?: int, n8?: int, n9?: int, n10?: int, n11?: int, n12?: int, n13?: int, n14?: int, n15?: int, n16?: int, n17?: int}
let calls = []
let call = x => { calls->Array.push(x); x }
let tuple = () => { let param = (call(1), 2, 3); let (p, _, _) = param; let (_, q, r) = param; [p, q, r] }
let record = () => { let param: t = {a: call(1), b: 2, c: 3}; let {a: p} = param; let {b: ?q, c: r} = param; [p, Option.getOr(q, 0), r] }
let effects = () => { let param = (call(1), call(2), call(3)); let (p, _, _) = param; let (_, q, r) = param; [p, q, r] }
let notWritten = () => { let param: large = {a: call(1), c: 3}; let {o: ?v, a: p} = param; let {o: ?w, c: r} = param; [p, Option.getOr(v, 2), Option.getOr(w, 2) + r] }
let recursive = () => { let param: t = {a: call(1), b: 2, c: 3}; let {a: p} = param; let {c: r} = param; let rec last = n => n == 0 ? r : last(n - 1); [p, 2, last(2)] }
