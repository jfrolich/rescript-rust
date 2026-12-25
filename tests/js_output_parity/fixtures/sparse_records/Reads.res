let spread_before = Exported.spread.before
let call_spread_before = (x) => spread_before(x)
let direct_spread_before = (x) => Exported.spread.before(x)
let spread_between = Exported.spread.between
let call_spread_between = (x, y) => spread_between(x, y)
let direct_spread_between = (x, y) => Exported.spread.between(x, y)
let spread_after = Exported.spread.after
let call_spread_after = (x, y, z) => spread_after(x, y, z)
let direct_spread_after = (x, y, z) => Exported.spread.after(x, y, z)
let nineteen_f = Exported.nineteen.f
let call_nineteen_f = (x) => nineteen_f(x)
let direct_nineteen_f = (x) => Exported.nineteen.f(x)
let nineteen_g = Exported.nineteen.g
let call_nineteen_g = (x, y) => nineteen_g(x, y)
let direct_nineteen_g = (x, y) => Exported.nineteen.g(x, y)
let twenty_f = Exported.twenty.f
let call_twenty_f = (x) => twenty_f(x)
let direct_twenty_f = (x) => Exported.twenty.f(x)
let twenty_g = Exported.twenty.g
let call_twenty_g = (x, y) => twenty_g(x, y)
let direct_twenty_g = (x, y) => Exported.twenty.g(x, y)
let renamed_f = Exported.renamed.f
let call_renamed_f = (x) => renamed_f(x)
let direct_renamed_f = (x) => Exported.renamed.f(x)
let renamed_g = Exported.renamed.g
let call_renamed_g = (x, y) => renamed_g(x, y)
let direct_renamed_g = (x, y) => Exported.renamed.g(x, y)
let literal_f = Exported.literal.f
let call_literal_f = (x) => literal_f(x)
let direct_literal_f = (x) => Exported.literal.f(x)
let literal_g = Exported.literal.g
let call_literal_g = (x, y) => literal_g(x, y)
let direct_literal_g = (x, y) => Exported.literal.g(x, y)
let changing_f = Exported.changing.f
let call_changing_f = (x) => changing_f(x)
let direct_changing_f = (x) => Exported.changing.f(x)
let changing_g = Exported.changing.g
let call_changing_g = (x, y) => changing_g(x, y)
let direct_changing_g = (x, y) => Exported.changing.g(x, y)
let outer_inner_f = Exported.outer.inner.f
let call_outer_inner_f = (x) => outer_inner_f(x)
let direct_outer_inner_f = (x) => Exported.outer.inner.f(x)
let outer_inner_g = Exported.outer.inner.g
let call_outer_inner_g = (x, y) => outer_inner_g(x, y)
let direct_outer_inner_g = (x, y) => Exported.outer.inner.g(x, y)
let outer_call = Exported.outer.call
let call_outer_call = (x) => outer_call(x)
let direct_outer_call = (x) => Exported.outer.call(x)
let inside_record_f = Exported.Inside.record.f
let call_inside_record_f = (x) => inside_record_f(x)
let direct_inside_record_f = (x) => Exported.Inside.record.f(x)
let inside_record_g = Exported.Inside.record.g
let call_inside_record_g = (x, y) => inside_record_g(x, y)
let direct_inside_record_g = (x, y) => Exported.Inside.record.g(x, y)
let alias_f = Exported.alias.f
let call_alias_f = (x) => alias_f(x)
let direct_alias_f = (x) => Exported.alias.f(x)
let alias_g = Exported.alias.g
let call_alias_g = (x, y) => alias_g(x, y)
let direct_alias_g = (x, y) => Exported.alias.g(x, y)
let opt = x => switch Exported.optional.f { | Some(f) => f(x) | None => 0 }
let no = (x, y) => switch Exported.none.g { | Some(g) => g(x, y) | None => 0 }
let inline = x => switch Exported.inline { | A({f}) => f(x) | B(n) => n }
