// The constraint of `s` leaves `#Z` out of `n`, here and in the interface.
type s<'x> constraint 'x = [< #A(int) | #B]
type n<'b> = array<s<[< #A(int) | #Z] as 'b>>

let empty: n<[#A(int)]> = []
