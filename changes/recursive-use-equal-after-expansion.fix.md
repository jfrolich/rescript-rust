- Accept a recursive type whose uses repeat its parameters through an
  abbreviation, as `type rec tree<'k> = [#leaf('k) | #node(array<tree<key>>)]
  constraint 'k = string` with `type key = string`. The compiler reported that
  `tree<key>` should be `tree<string>`.
