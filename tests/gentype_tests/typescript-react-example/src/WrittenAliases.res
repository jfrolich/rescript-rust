// No annotation here: only WrittenUse reaches these, so GenType reads the declarations alone.
type same<'b> = WrittenBase.pair<'b, 'b>
type again<'k> = same<'k>
type text = WrittenBase.text
type callback<'a, 'r> = (~name: string, ~count: int=?, 'a) => 'r
type deep<'z> = WrittenBase.Inner.deep<'z>
type through<'z> = WrittenBase.Same.deep<'z>
type pinned = WrittenBase.constrained<int>
type before = nullable<int>
type nullable<'a> = array<'a>
type after = nullable<int>
type rec tree<'n> = {value: 'n, below: forest<'n>}
and forest<'m> = array<tree<'m>>
