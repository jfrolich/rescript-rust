// A float constant written with `_` or in hexadecimal folds like any other.
let separated = 1_000. < 2.
let hexadecimal = 0x1p3 < 9.
let bothHexadecimal = 0x1p3 == 0x8p0
let negative = -0x1p3 < -7_0.5
let separatedToInt = 1_000.5->Float.toInt
let hexadecimalToInt = 0x1.8p3->Float.toInt
let equal = 1_0.0 == 10.
let plain = 1.5e3->Float.toInt
