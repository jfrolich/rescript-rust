- Type checker (in development): a match that closes the type of a mutable value, as
  `switch q.contents {| #b => 1}`, no longer has the value refused as not generalizable.
