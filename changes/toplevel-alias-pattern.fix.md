- Report a top-level `let` with an alias whose pattern can fail to match, as in
  `let Some(x) as whole = option`, where the compiler stopped with an internal error or wrote a file
  without its exports. When the value is known and the match goes away, the `let` stays accepted.
  A valid pattern with an or-pattern, as in `let (Some(1) | _) as whole = option`, stopped the compiler
  in the same way; it now gets an error that says to use `switch`.
