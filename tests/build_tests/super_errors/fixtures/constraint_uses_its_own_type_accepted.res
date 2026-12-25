type rec t<'p> = 'p constraint 'p = int constraint 'p = t<'x>
let one: t<int> = 1
