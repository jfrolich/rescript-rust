// The payload of the constraint decides the body: `x` is an `int`.
type l<'b> = list<'b>

type rec ok = {y: t2<list<int>>, z: t2<l<int>>}
and t1 = {x: t2<int>}
and t2<'p> = 'b constraint 'p = l<'b>
