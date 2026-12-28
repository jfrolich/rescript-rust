module type T = module type of Lib.M
module X: T = Lib.M
