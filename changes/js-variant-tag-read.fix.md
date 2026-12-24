- A `switch` on a variant after a record rest of an inline record
  (`A({x: _, ...rest as r})`) reads the tag from the variant again, as the
  OCaml compiler prints it. A tag that is truncated and compared with a number
  prints without the truncation, and a `@tag` name with letters outside ASCII
  without quotes.
