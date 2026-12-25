let spread_before = Reexported.spread.before
let call_spread_before = (x) => spread_before(x)
let direct_spread_before = (x) => Reexported.spread.before(x)
let spread_between = Reexported.spread.between
let call_spread_between = (x, y) => spread_between(x, y)
let direct_spread_between = (x, y) => Reexported.spread.between(x, y)
let spread_after = Reexported.spread.after
let call_spread_after = (x, y, z) => spread_after(x, y, z)
let direct_spread_after = (x, y, z) => Reexported.spread.after(x, y, z)
let nineteen_f = Reexported.nineteen.f
let call_nineteen_f = (x) => nineteen_f(x)
let direct_nineteen_f = (x) => Reexported.nineteen.f(x)
let nineteen_g = Reexported.nineteen.g
let call_nineteen_g = (x, y) => nineteen_g(x, y)
let direct_nineteen_g = (x, y) => Reexported.nineteen.g(x, y)
let twenty_f = Reexported.twenty.f
let call_twenty_f = (x) => twenty_f(x)
let direct_twenty_f = (x) => Reexported.twenty.f(x)
let twenty_g = Reexported.twenty.g
let call_twenty_g = (x, y) => twenty_g(x, y)
let direct_twenty_g = (x, y) => Reexported.twenty.g(x, y)
let renamed_f = Reexported.renamed.f
let call_renamed_f = (x) => renamed_f(x)
let direct_renamed_f = (x) => Reexported.renamed.f(x)
let renamed_g = Reexported.renamed.g
let call_renamed_g = (x, y) => renamed_g(x, y)
let direct_renamed_g = (x, y) => Reexported.renamed.g(x, y)
let literal_f = Reexported.literal.f
let call_literal_f = (x) => literal_f(x)
let direct_literal_f = (x) => Reexported.literal.f(x)
let literal_g = Reexported.literal.g
let call_literal_g = (x, y) => literal_g(x, y)
let direct_literal_g = (x, y) => Reexported.literal.g(x, y)
let changing_f = Reexported.changing.f
let call_changing_f = (x) => changing_f(x)
let direct_changing_f = (x) => Reexported.changing.f(x)
let changing_g = Reexported.changing.g
let call_changing_g = (x, y) => changing_g(x, y)
let direct_changing_g = (x, y) => Reexported.changing.g(x, y)
let outer_inner_f = Reexported.outer.inner.f
let call_outer_inner_f = (x) => outer_inner_f(x)
let direct_outer_inner_f = (x) => Reexported.outer.inner.f(x)
let outer_inner_g = Reexported.outer.inner.g
let call_outer_inner_g = (x, y) => outer_inner_g(x, y)
let direct_outer_inner_g = (x, y) => Reexported.outer.inner.g(x, y)
let outer_call = Reexported.outer.call
let call_outer_call = (x) => outer_call(x)
let direct_outer_call = (x) => Reexported.outer.call(x)
let inside_record_f = Reexported.Inside.record.f
let call_inside_record_f = (x) => inside_record_f(x)
let direct_inside_record_f = (x) => Reexported.Inside.record.f(x)
let inside_record_g = Reexported.Inside.record.g
let call_inside_record_g = (x, y) => inside_record_g(x, y)
let direct_inside_record_g = (x, y) => Reexported.Inside.record.g(x, y)
let alias_f = Reexported.alias.f
let call_alias_f = (x) => alias_f(x)
let direct_alias_f = (x) => Reexported.alias.f(x)
let alias_g = Reexported.alias.g
let call_alias_g = (x, y) => alias_g(x, y)
let direct_alias_g = (x, y) => Reexported.alias.g(x, y)
let a = Reexported.again.f
let ka = x => a(x)
let b = Reexported.R.twenty.g
let kb = (x, y) => b(x, y)
