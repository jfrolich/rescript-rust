- A `switch` case that ends in an `if` with two empty branches in a function
  that returns `unit` (`| A(_) => if ready() { () } else { () }`) returns
  again. It ran into the next case.
