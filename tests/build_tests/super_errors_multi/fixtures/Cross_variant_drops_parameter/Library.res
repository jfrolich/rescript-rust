type tag<'a> = [#T(int)]
let rec any = () => any()
let make = (): array<tag<'a>> => any()
