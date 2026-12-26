// Declarations the new checker does not take yet: the old one compiles this module.
type namedprops<'r> = {@as("other-name") renamed: option<'r>}
type privateprops = private {hidden: Base.text}
type againprops<'p, 'q> = Base.pair<'p, 'q> = {first: 'p, second: 'q}
