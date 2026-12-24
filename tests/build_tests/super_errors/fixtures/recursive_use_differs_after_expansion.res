// `second<'k, int>` is `int`, not the parameter.
type second<'a, 'b> = 'b
type rec tree<'k> = [#leaf('k) | #node(array<tree<second<'k, int>>>)]
