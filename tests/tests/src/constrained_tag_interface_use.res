module type S = module type of Constrained_tag_interface
module Again: S = Constrained_tag_interface

let empty: Again.n<[#A(int)]> = Again.empty
