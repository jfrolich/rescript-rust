- New type checker, switched off by default: it publishes the units it checks
  to the end, and `RESCRIPT_CHECKER=both` compares what it publishes with
  today's. Intrinsic externals and values of interfaces are checked too.
