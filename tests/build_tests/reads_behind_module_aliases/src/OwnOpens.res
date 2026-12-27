@@config({flags: ["-open", "Mid", "-open", "Z"]})

// `Low` is read by another item only: the open itself must read `Low.M`.
let x = ignore(Low.other)
