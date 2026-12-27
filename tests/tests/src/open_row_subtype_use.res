// Uses of the constrained parameters of another file.
type options<'r, 'ty> = {
  input: Open_row_subtype.named<'r, 'ty>,
  output?: Open_row_subtype.named<'r, 'ty>,
}

type sizes = Open_row_subtype.sized<{"size": string, "z": int}>

let make = (input: Open_row_subtype.closed) => {input, output: input}
let sizes: sizes = ["a"]
