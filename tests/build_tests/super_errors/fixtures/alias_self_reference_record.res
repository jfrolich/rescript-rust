type r<'a> = {x: 'a}
external f: (r<'b> as 'b) => int = "f"
let k: string = f
