open Alpha
module type S = {module R: module type of Oth}
module M: S = {module R = Oth}
