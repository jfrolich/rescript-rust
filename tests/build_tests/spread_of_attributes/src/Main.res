type wide = {...Fields.r, color: string}
type more = | ...Fields.v | Other

let made: wide = {name: "a", size: 1, color: "red"}
let values: array<more> = [Empty, Full(2), Other]
