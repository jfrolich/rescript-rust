type id<'a> = 'a
external f: (array<id<'b>> as 'b) => int = "f"
let k: string = f
