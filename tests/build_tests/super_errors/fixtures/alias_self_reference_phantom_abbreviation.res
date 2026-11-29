type p<'a> = int
external f: (p<'b> as 'b) => int = "f"
let k: string = f
