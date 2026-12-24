- Report a type abbreviation that is cyclic through a constraint, as
  `type rec t1<'a> = 'a constraint 'a = t2 and t2 = t1<t2>`. The compiler
  overflowed its stack.
