type id<'a> = 'a
external f: (id<'b> as 'b) => int = "f"
let k: string = f
