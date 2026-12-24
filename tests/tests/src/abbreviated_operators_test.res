open Mocha
open Test_utils

// An operator is compiled by the type behind the abbreviation of its operand,
// wherever that abbreviation is declared.

type f = float
type s = string
type g = bigint
type i = int
type b = bool

module FloatSameFile = {
  let add = (x: f, y: f) => x + y
  let sub = (x: f, y: f) => x - y
  let mul = (x: f, y: f) => x * y
  let div = (x: f, y: f) => x / y
  let rem = (x: f, y: f) => x % y
  let pow = (x: f, y: f) => x ** y
  let eq = (x: f, y: f) => x == y
  let ne = (x: f, y: f) => x != y
  let lt = (x: f, y: f) => x < y
  let le = (x: f, y: f) => x <= y
  let gt = (x: f, y: f) => x > y
  let ge = (x: f, y: f) => x >= y
  let seq = (x: f, y: f) => x === y
  let cmp = (x: f, y: f) => compare(x, y)
  let mn = (x: f, y: f) => min(x, y)
  let mx = (x: f, y: f) => max(x, y)
  let neg = (x: f) => -x
  let plus = (x: f) => +x
}

module StringSameFile = {
  let add = (x: s, y: s) => x + y
  let eq = (x: s, y: s) => x == y
  let ne = (x: s, y: s) => x != y
  let lt = (x: s, y: s) => x < y
  let le = (x: s, y: s) => x <= y
  let gt = (x: s, y: s) => x > y
  let ge = (x: s, y: s) => x >= y
  let seq = (x: s, y: s) => x === y
  let cmp = (x: s, y: s) => compare(x, y)
  let mn = (x: s, y: s) => min(x, y)
  let mx = (x: s, y: s) => max(x, y)
}

module BigintSameFile = {
  let add = (x: g, y: g) => x + y
  let sub = (x: g, y: g) => x - y
  let mul = (x: g, y: g) => x * y
  let div = (x: g, y: g) => x / y
  let rem = (x: g, y: g) => x % y
  let pow = (x: g, y: g) => x ** y
  let and_ = (x: g, y: g) => x &&& y
  let or_ = (x: g, y: g) => x ||| y
  let xor = (x: g, y: g) => x ^^^ y
  let shl = (x: g, y: g) => x << y
  let shr = (x: g, y: g) => x >> y
  let eq = (x: g, y: g) => x == y
  let ne = (x: g, y: g) => x != y
  let lt = (x: g, y: g) => x < y
  let le = (x: g, y: g) => x <= y
  let gt = (x: g, y: g) => x > y
  let ge = (x: g, y: g) => x >= y
  let seq = (x: g, y: g) => x === y
  let cmp = (x: g, y: g) => compare(x, y)
  let mn = (x: g, y: g) => min(x, y)
  let mx = (x: g, y: g) => max(x, y)
  let neg = (x: g) => -x
  let plus = (x: g) => +x
  let not_ = (x: g) => ~~~x
}

module IntSameFile = {
  let add = (x: i, y: i) => x + y
  let sub = (x: i, y: i) => x - y
  let mul = (x: i, y: i) => x * y
  let div = (x: i, y: i) => x / y
  let rem = (x: i, y: i) => x % y
  let pow = (x: i, y: i) => x ** y
  let and_ = (x: i, y: i) => x &&& y
  let or_ = (x: i, y: i) => x ||| y
  let xor = (x: i, y: i) => x ^^^ y
  let shl = (x: i, y: i) => x << y
  let shr = (x: i, y: i) => x >> y
  let ushr = (x: i, y: i) => x >>> y
  let eq = (x: i, y: i) => x == y
  let ne = (x: i, y: i) => x != y
  let lt = (x: i, y: i) => x < y
  let le = (x: i, y: i) => x <= y
  let gt = (x: i, y: i) => x > y
  let ge = (x: i, y: i) => x >= y
  let seq = (x: i, y: i) => x === y
  let cmp = (x: i, y: i) => compare(x, y)
  let mn = (x: i, y: i) => min(x, y)
  let mx = (x: i, y: i) => max(x, y)
  let neg = (x: i) => -x
  let plus = (x: i) => +x
  let not_ = (x: i) => ~~~x
}

module BoolSameFile = {
  let eq = (x: b, y: b) => x == y
  let ne = (x: b, y: b) => x != y
  let lt = (x: b, y: b) => x < y
  let le = (x: b, y: b) => x <= y
  let gt = (x: b, y: b) => x > y
  let ge = (x: b, y: b) => x >= y
  let seq = (x: b, y: b) => x === y
  let cmp = (x: b, y: b) => compare(x, y)
  let mn = (x: b, y: b) => min(x, y)
  let mx = (x: b, y: b) => max(x, y)
}

module FloatSubmodule = {
  type t = float
  let add = (x: t, y: t) => x + y
  let sub = (x: t, y: t) => x - y
  let mul = (x: t, y: t) => x * y
  let div = (x: t, y: t) => x / y
  let rem = (x: t, y: t) => x % y
  let pow = (x: t, y: t) => x ** y
  let eq = (x: t, y: t) => x == y
  let ne = (x: t, y: t) => x != y
  let lt = (x: t, y: t) => x < y
  let le = (x: t, y: t) => x <= y
  let gt = (x: t, y: t) => x > y
  let ge = (x: t, y: t) => x >= y
  let seq = (x: t, y: t) => x === y
  let cmp = (x: t, y: t) => compare(x, y)
  let mn = (x: t, y: t) => min(x, y)
  let mx = (x: t, y: t) => max(x, y)
  let neg = (x: t) => -x
  let plus = (x: t) => +x
}

module StringSubmodule = {
  type t = string
  let add = (x: t, y: t) => x + y
  let eq = (x: t, y: t) => x == y
  let ne = (x: t, y: t) => x != y
  let lt = (x: t, y: t) => x < y
  let le = (x: t, y: t) => x <= y
  let gt = (x: t, y: t) => x > y
  let ge = (x: t, y: t) => x >= y
  let seq = (x: t, y: t) => x === y
  let cmp = (x: t, y: t) => compare(x, y)
  let mn = (x: t, y: t) => min(x, y)
  let mx = (x: t, y: t) => max(x, y)
}

module BigintSubmodule = {
  type t = bigint
  let add = (x: t, y: t) => x + y
  let sub = (x: t, y: t) => x - y
  let mul = (x: t, y: t) => x * y
  let div = (x: t, y: t) => x / y
  let rem = (x: t, y: t) => x % y
  let pow = (x: t, y: t) => x ** y
  let and_ = (x: t, y: t) => x &&& y
  let or_ = (x: t, y: t) => x ||| y
  let xor = (x: t, y: t) => x ^^^ y
  let shl = (x: t, y: t) => x << y
  let shr = (x: t, y: t) => x >> y
  let eq = (x: t, y: t) => x == y
  let ne = (x: t, y: t) => x != y
  let lt = (x: t, y: t) => x < y
  let le = (x: t, y: t) => x <= y
  let gt = (x: t, y: t) => x > y
  let ge = (x: t, y: t) => x >= y
  let seq = (x: t, y: t) => x === y
  let cmp = (x: t, y: t) => compare(x, y)
  let mn = (x: t, y: t) => min(x, y)
  let mx = (x: t, y: t) => max(x, y)
  let neg = (x: t) => -x
  let plus = (x: t) => +x
  let not_ = (x: t) => ~~~x
}

module IntSubmodule = {
  type t = int
  let add = (x: t, y: t) => x + y
  let sub = (x: t, y: t) => x - y
  let mul = (x: t, y: t) => x * y
  let div = (x: t, y: t) => x / y
  let rem = (x: t, y: t) => x % y
  let pow = (x: t, y: t) => x ** y
  let and_ = (x: t, y: t) => x &&& y
  let or_ = (x: t, y: t) => x ||| y
  let xor = (x: t, y: t) => x ^^^ y
  let shl = (x: t, y: t) => x << y
  let shr = (x: t, y: t) => x >> y
  let ushr = (x: t, y: t) => x >>> y
  let eq = (x: t, y: t) => x == y
  let ne = (x: t, y: t) => x != y
  let lt = (x: t, y: t) => x < y
  let le = (x: t, y: t) => x <= y
  let gt = (x: t, y: t) => x > y
  let ge = (x: t, y: t) => x >= y
  let seq = (x: t, y: t) => x === y
  let cmp = (x: t, y: t) => compare(x, y)
  let mn = (x: t, y: t) => min(x, y)
  let mx = (x: t, y: t) => max(x, y)
  let neg = (x: t) => -x
  let plus = (x: t) => +x
  let not_ = (x: t) => ~~~x
}

module BoolSubmodule = {
  type t = bool
  let eq = (x: t, y: t) => x == y
  let ne = (x: t, y: t) => x != y
  let lt = (x: t, y: t) => x < y
  let le = (x: t, y: t) => x <= y
  let gt = (x: t, y: t) => x > y
  let ge = (x: t, y: t) => x >= y
  let seq = (x: t, y: t) => x === y
  let cmp = (x: t, y: t) => compare(x, y)
  let mn = (x: t, y: t) => min(x, y)
  let mx = (x: t, y: t) => max(x, y)
}

type float2 = f
type float3 = float2

module FloatChain = {
  let add = (x: float3, y: float3) => x + y
  let sub = (x: float3, y: float3) => x - y
  let mul = (x: float3, y: float3) => x * y
  let div = (x: float3, y: float3) => x / y
  let rem = (x: float3, y: float3) => x % y
  let pow = (x: float3, y: float3) => x ** y
  let eq = (x: float3, y: float3) => x == y
  let ne = (x: float3, y: float3) => x != y
  let lt = (x: float3, y: float3) => x < y
  let le = (x: float3, y: float3) => x <= y
  let gt = (x: float3, y: float3) => x > y
  let ge = (x: float3, y: float3) => x >= y
  let seq = (x: float3, y: float3) => x === y
  let cmp = (x: float3, y: float3) => compare(x, y)
  let mn = (x: float3, y: float3) => min(x, y)
  let mx = (x: float3, y: float3) => max(x, y)
  let neg = (x: float3) => -x
  let plus = (x: float3) => +x
}

type string2 = s
type string3 = string2

module StringChain = {
  let add = (x: string3, y: string3) => x + y
  let eq = (x: string3, y: string3) => x == y
  let ne = (x: string3, y: string3) => x != y
  let lt = (x: string3, y: string3) => x < y
  let le = (x: string3, y: string3) => x <= y
  let gt = (x: string3, y: string3) => x > y
  let ge = (x: string3, y: string3) => x >= y
  let seq = (x: string3, y: string3) => x === y
  let cmp = (x: string3, y: string3) => compare(x, y)
  let mn = (x: string3, y: string3) => min(x, y)
  let mx = (x: string3, y: string3) => max(x, y)
}

type bigint2 = g
type bigint3 = bigint2

module BigintChain = {
  let add = (x: bigint3, y: bigint3) => x + y
  let sub = (x: bigint3, y: bigint3) => x - y
  let mul = (x: bigint3, y: bigint3) => x * y
  let div = (x: bigint3, y: bigint3) => x / y
  let rem = (x: bigint3, y: bigint3) => x % y
  let pow = (x: bigint3, y: bigint3) => x ** y
  let and_ = (x: bigint3, y: bigint3) => x &&& y
  let or_ = (x: bigint3, y: bigint3) => x ||| y
  let xor = (x: bigint3, y: bigint3) => x ^^^ y
  let shl = (x: bigint3, y: bigint3) => x << y
  let shr = (x: bigint3, y: bigint3) => x >> y
  let eq = (x: bigint3, y: bigint3) => x == y
  let ne = (x: bigint3, y: bigint3) => x != y
  let lt = (x: bigint3, y: bigint3) => x < y
  let le = (x: bigint3, y: bigint3) => x <= y
  let gt = (x: bigint3, y: bigint3) => x > y
  let ge = (x: bigint3, y: bigint3) => x >= y
  let seq = (x: bigint3, y: bigint3) => x === y
  let cmp = (x: bigint3, y: bigint3) => compare(x, y)
  let mn = (x: bigint3, y: bigint3) => min(x, y)
  let mx = (x: bigint3, y: bigint3) => max(x, y)
  let neg = (x: bigint3) => -x
  let plus = (x: bigint3) => +x
  let not_ = (x: bigint3) => ~~~x
}

type int2 = i
type int3 = int2

module IntChain = {
  let add = (x: int3, y: int3) => x + y
  let sub = (x: int3, y: int3) => x - y
  let mul = (x: int3, y: int3) => x * y
  let div = (x: int3, y: int3) => x / y
  let rem = (x: int3, y: int3) => x % y
  let pow = (x: int3, y: int3) => x ** y
  let and_ = (x: int3, y: int3) => x &&& y
  let or_ = (x: int3, y: int3) => x ||| y
  let xor = (x: int3, y: int3) => x ^^^ y
  let shl = (x: int3, y: int3) => x << y
  let shr = (x: int3, y: int3) => x >> y
  let ushr = (x: int3, y: int3) => x >>> y
  let eq = (x: int3, y: int3) => x == y
  let ne = (x: int3, y: int3) => x != y
  let lt = (x: int3, y: int3) => x < y
  let le = (x: int3, y: int3) => x <= y
  let gt = (x: int3, y: int3) => x > y
  let ge = (x: int3, y: int3) => x >= y
  let seq = (x: int3, y: int3) => x === y
  let cmp = (x: int3, y: int3) => compare(x, y)
  let mn = (x: int3, y: int3) => min(x, y)
  let mx = (x: int3, y: int3) => max(x, y)
  let neg = (x: int3) => -x
  let plus = (x: int3) => +x
  let not_ = (x: int3) => ~~~x
}

type bool2 = b
type bool3 = bool2

module BoolChain = {
  let eq = (x: bool3, y: bool3) => x == y
  let ne = (x: bool3, y: bool3) => x != y
  let lt = (x: bool3, y: bool3) => x < y
  let le = (x: bool3, y: bool3) => x <= y
  let gt = (x: bool3, y: bool3) => x > y
  let ge = (x: bool3, y: bool3) => x >= y
  let seq = (x: bool3, y: bool3) => x === y
  let cmp = (x: bool3, y: bool3) => compare(x, y)
  let mn = (x: bool3, y: bool3) => min(x, y)
  let mx = (x: bool3, y: bool3) => max(x, y)
}

type parameter<'a, 'b> = 'a

module FloatParameter = {
  let add = (x: parameter<float, unit>, y: parameter<float, unit>) => x + y
  let sub = (x: parameter<float, unit>, y: parameter<float, unit>) => x - y
  let mul = (x: parameter<float, unit>, y: parameter<float, unit>) => x * y
  let div = (x: parameter<float, unit>, y: parameter<float, unit>) => x / y
  let rem = (x: parameter<float, unit>, y: parameter<float, unit>) => x % y
  let pow = (x: parameter<float, unit>, y: parameter<float, unit>) => x ** y
  let eq = (x: parameter<float, unit>, y: parameter<float, unit>) => x == y
  let ne = (x: parameter<float, unit>, y: parameter<float, unit>) => x != y
  let lt = (x: parameter<float, unit>, y: parameter<float, unit>) => x < y
  let le = (x: parameter<float, unit>, y: parameter<float, unit>) => x <= y
  let gt = (x: parameter<float, unit>, y: parameter<float, unit>) => x > y
  let ge = (x: parameter<float, unit>, y: parameter<float, unit>) => x >= y
  let seq = (x: parameter<float, unit>, y: parameter<float, unit>) => x === y
  let cmp = (x: parameter<float, unit>, y: parameter<float, unit>) => compare(x, y)
  let mn = (x: parameter<float, unit>, y: parameter<float, unit>) => min(x, y)
  let mx = (x: parameter<float, unit>, y: parameter<float, unit>) => max(x, y)
  let neg = (x: parameter<float, unit>) => -x
  let plus = (x: parameter<float, unit>) => +x
}

module StringParameter = {
  let add = (x: parameter<string, unit>, y: parameter<string, unit>) => x + y
  let eq = (x: parameter<string, unit>, y: parameter<string, unit>) => x == y
  let ne = (x: parameter<string, unit>, y: parameter<string, unit>) => x != y
  let lt = (x: parameter<string, unit>, y: parameter<string, unit>) => x < y
  let le = (x: parameter<string, unit>, y: parameter<string, unit>) => x <= y
  let gt = (x: parameter<string, unit>, y: parameter<string, unit>) => x > y
  let ge = (x: parameter<string, unit>, y: parameter<string, unit>) => x >= y
  let seq = (x: parameter<string, unit>, y: parameter<string, unit>) => x === y
  let cmp = (x: parameter<string, unit>, y: parameter<string, unit>) => compare(x, y)
  let mn = (x: parameter<string, unit>, y: parameter<string, unit>) => min(x, y)
  let mx = (x: parameter<string, unit>, y: parameter<string, unit>) => max(x, y)
}

module BigintParameter = {
  let add = (x: parameter<bigint, unit>, y: parameter<bigint, unit>) => x + y
  let sub = (x: parameter<bigint, unit>, y: parameter<bigint, unit>) => x - y
  let mul = (x: parameter<bigint, unit>, y: parameter<bigint, unit>) => x * y
  let div = (x: parameter<bigint, unit>, y: parameter<bigint, unit>) => x / y
  let rem = (x: parameter<bigint, unit>, y: parameter<bigint, unit>) => x % y
  let pow = (x: parameter<bigint, unit>, y: parameter<bigint, unit>) => x ** y
  let and_ = (x: parameter<bigint, unit>, y: parameter<bigint, unit>) => x &&& y
  let or_ = (x: parameter<bigint, unit>, y: parameter<bigint, unit>) => x ||| y
  let xor = (x: parameter<bigint, unit>, y: parameter<bigint, unit>) => x ^^^ y
  let shl = (x: parameter<bigint, unit>, y: parameter<bigint, unit>) => x << y
  let shr = (x: parameter<bigint, unit>, y: parameter<bigint, unit>) => x >> y
  let eq = (x: parameter<bigint, unit>, y: parameter<bigint, unit>) => x == y
  let ne = (x: parameter<bigint, unit>, y: parameter<bigint, unit>) => x != y
  let lt = (x: parameter<bigint, unit>, y: parameter<bigint, unit>) => x < y
  let le = (x: parameter<bigint, unit>, y: parameter<bigint, unit>) => x <= y
  let gt = (x: parameter<bigint, unit>, y: parameter<bigint, unit>) => x > y
  let ge = (x: parameter<bigint, unit>, y: parameter<bigint, unit>) => x >= y
  let seq = (x: parameter<bigint, unit>, y: parameter<bigint, unit>) => x === y
  let cmp = (x: parameter<bigint, unit>, y: parameter<bigint, unit>) => compare(x, y)
  let mn = (x: parameter<bigint, unit>, y: parameter<bigint, unit>) => min(x, y)
  let mx = (x: parameter<bigint, unit>, y: parameter<bigint, unit>) => max(x, y)
  let neg = (x: parameter<bigint, unit>) => -x
  let plus = (x: parameter<bigint, unit>) => +x
  let not_ = (x: parameter<bigint, unit>) => ~~~x
}

module IntParameter = {
  let add = (x: parameter<int, unit>, y: parameter<int, unit>) => x + y
  let sub = (x: parameter<int, unit>, y: parameter<int, unit>) => x - y
  let mul = (x: parameter<int, unit>, y: parameter<int, unit>) => x * y
  let div = (x: parameter<int, unit>, y: parameter<int, unit>) => x / y
  let rem = (x: parameter<int, unit>, y: parameter<int, unit>) => x % y
  let pow = (x: parameter<int, unit>, y: parameter<int, unit>) => x ** y
  let and_ = (x: parameter<int, unit>, y: parameter<int, unit>) => x &&& y
  let or_ = (x: parameter<int, unit>, y: parameter<int, unit>) => x ||| y
  let xor = (x: parameter<int, unit>, y: parameter<int, unit>) => x ^^^ y
  let shl = (x: parameter<int, unit>, y: parameter<int, unit>) => x << y
  let shr = (x: parameter<int, unit>, y: parameter<int, unit>) => x >> y
  let ushr = (x: parameter<int, unit>, y: parameter<int, unit>) => x >>> y
  let eq = (x: parameter<int, unit>, y: parameter<int, unit>) => x == y
  let ne = (x: parameter<int, unit>, y: parameter<int, unit>) => x != y
  let lt = (x: parameter<int, unit>, y: parameter<int, unit>) => x < y
  let le = (x: parameter<int, unit>, y: parameter<int, unit>) => x <= y
  let gt = (x: parameter<int, unit>, y: parameter<int, unit>) => x > y
  let ge = (x: parameter<int, unit>, y: parameter<int, unit>) => x >= y
  let seq = (x: parameter<int, unit>, y: parameter<int, unit>) => x === y
  let cmp = (x: parameter<int, unit>, y: parameter<int, unit>) => compare(x, y)
  let mn = (x: parameter<int, unit>, y: parameter<int, unit>) => min(x, y)
  let mx = (x: parameter<int, unit>, y: parameter<int, unit>) => max(x, y)
  let neg = (x: parameter<int, unit>) => -x
  let plus = (x: parameter<int, unit>) => +x
  let not_ = (x: parameter<int, unit>) => ~~~x
}

module BoolParameter = {
  let eq = (x: parameter<bool, unit>, y: parameter<bool, unit>) => x == y
  let ne = (x: parameter<bool, unit>, y: parameter<bool, unit>) => x != y
  let lt = (x: parameter<bool, unit>, y: parameter<bool, unit>) => x < y
  let le = (x: parameter<bool, unit>, y: parameter<bool, unit>) => x <= y
  let gt = (x: parameter<bool, unit>, y: parameter<bool, unit>) => x > y
  let ge = (x: parameter<bool, unit>, y: parameter<bool, unit>) => x >= y
  let seq = (x: parameter<bool, unit>, y: parameter<bool, unit>) => x === y
  let cmp = (x: parameter<bool, unit>, y: parameter<bool, unit>) => compare(x, y)
  let mn = (x: parameter<bool, unit>, y: parameter<bool, unit>) => min(x, y)
  let mx = (x: parameter<bool, unit>, y: parameter<bool, unit>) => max(x, y)
}

type floatRecord = {x: f, y: f}

module FloatField = {
  let add = (r: floatRecord) => r.x + r.y
  let sub = (r: floatRecord) => r.x - r.y
  let mul = (r: floatRecord) => r.x * r.y
  let div = (r: floatRecord) => r.x / r.y
  let rem = (r: floatRecord) => r.x % r.y
  let pow = (r: floatRecord) => r.x ** r.y
  let eq = (r: floatRecord) => r.x == r.y
  let ne = (r: floatRecord) => r.x != r.y
  let lt = (r: floatRecord) => r.x < r.y
  let le = (r: floatRecord) => r.x <= r.y
  let gt = (r: floatRecord) => r.x > r.y
  let ge = (r: floatRecord) => r.x >= r.y
  let seq = (r: floatRecord) => r.x === r.y
  let cmp = (r: floatRecord) => compare(r.x, r.y)
  let mn = (r: floatRecord) => min(r.x, r.y)
  let mx = (r: floatRecord) => max(r.x, r.y)
  let neg = (r: floatRecord) => -r.x
  let plus = (r: floatRecord) => +r.x
}

type stringRecord = {x: s, y: s}

module StringField = {
  let add = (r: stringRecord) => r.x + r.y
  let eq = (r: stringRecord) => r.x == r.y
  let ne = (r: stringRecord) => r.x != r.y
  let lt = (r: stringRecord) => r.x < r.y
  let le = (r: stringRecord) => r.x <= r.y
  let gt = (r: stringRecord) => r.x > r.y
  let ge = (r: stringRecord) => r.x >= r.y
  let seq = (r: stringRecord) => r.x === r.y
  let cmp = (r: stringRecord) => compare(r.x, r.y)
  let mn = (r: stringRecord) => min(r.x, r.y)
  let mx = (r: stringRecord) => max(r.x, r.y)
}

type bigintRecord = {x: g, y: g}

module BigintField = {
  let add = (r: bigintRecord) => r.x + r.y
  let sub = (r: bigintRecord) => r.x - r.y
  let mul = (r: bigintRecord) => r.x * r.y
  let div = (r: bigintRecord) => r.x / r.y
  let rem = (r: bigintRecord) => r.x % r.y
  let pow = (r: bigintRecord) => r.x ** r.y
  let and_ = (r: bigintRecord) => r.x &&& r.y
  let or_ = (r: bigintRecord) => r.x ||| r.y
  let xor = (r: bigintRecord) => r.x ^^^ r.y
  let shl = (r: bigintRecord) => r.x << r.y
  let shr = (r: bigintRecord) => r.x >> r.y
  let eq = (r: bigintRecord) => r.x == r.y
  let ne = (r: bigintRecord) => r.x != r.y
  let lt = (r: bigintRecord) => r.x < r.y
  let le = (r: bigintRecord) => r.x <= r.y
  let gt = (r: bigintRecord) => r.x > r.y
  let ge = (r: bigintRecord) => r.x >= r.y
  let seq = (r: bigintRecord) => r.x === r.y
  let cmp = (r: bigintRecord) => compare(r.x, r.y)
  let mn = (r: bigintRecord) => min(r.x, r.y)
  let mx = (r: bigintRecord) => max(r.x, r.y)
  let neg = (r: bigintRecord) => -r.x
  let plus = (r: bigintRecord) => +r.x
  let not_ = (r: bigintRecord) => ~~~r.x
}

type intRecord = {x: i, y: i}

module IntField = {
  let add = (r: intRecord) => r.x + r.y
  let sub = (r: intRecord) => r.x - r.y
  let mul = (r: intRecord) => r.x * r.y
  let div = (r: intRecord) => r.x / r.y
  let rem = (r: intRecord) => r.x % r.y
  let pow = (r: intRecord) => r.x ** r.y
  let and_ = (r: intRecord) => r.x &&& r.y
  let or_ = (r: intRecord) => r.x ||| r.y
  let xor = (r: intRecord) => r.x ^^^ r.y
  let shl = (r: intRecord) => r.x << r.y
  let shr = (r: intRecord) => r.x >> r.y
  let ushr = (r: intRecord) => r.x >>> r.y
  let eq = (r: intRecord) => r.x == r.y
  let ne = (r: intRecord) => r.x != r.y
  let lt = (r: intRecord) => r.x < r.y
  let le = (r: intRecord) => r.x <= r.y
  let gt = (r: intRecord) => r.x > r.y
  let ge = (r: intRecord) => r.x >= r.y
  let seq = (r: intRecord) => r.x === r.y
  let cmp = (r: intRecord) => compare(r.x, r.y)
  let mn = (r: intRecord) => min(r.x, r.y)
  let mx = (r: intRecord) => max(r.x, r.y)
  let neg = (r: intRecord) => -r.x
  let plus = (r: intRecord) => +r.x
  let not_ = (r: intRecord) => ~~~r.x
}

type boolRecord = {x: b, y: b}

module BoolField = {
  let eq = (r: boolRecord) => r.x == r.y
  let ne = (r: boolRecord) => r.x != r.y
  let lt = (r: boolRecord) => r.x < r.y
  let le = (r: boolRecord) => r.x <= r.y
  let gt = (r: boolRecord) => r.x > r.y
  let ge = (r: boolRecord) => r.x >= r.y
  let seq = (r: boolRecord) => r.x === r.y
  let cmp = (r: boolRecord) => compare(r.x, r.y)
  let mn = (r: boolRecord) => min(r.x, r.y)
  let mx = (r: boolRecord) => max(r.x, r.y)
}

module type FloatType = {
  type t = float
}

module FloatFunctor = (Argument: FloatType) => {
  let add = (x: Argument.t, y: Argument.t) => x + y
  let sub = (x: Argument.t, y: Argument.t) => x - y
  let mul = (x: Argument.t, y: Argument.t) => x * y
  let div = (x: Argument.t, y: Argument.t) => x / y
  let rem = (x: Argument.t, y: Argument.t) => x % y
  let pow = (x: Argument.t, y: Argument.t) => x ** y
  let eq = (x: Argument.t, y: Argument.t) => x == y
  let ne = (x: Argument.t, y: Argument.t) => x != y
  let lt = (x: Argument.t, y: Argument.t) => x < y
  let le = (x: Argument.t, y: Argument.t) => x <= y
  let gt = (x: Argument.t, y: Argument.t) => x > y
  let ge = (x: Argument.t, y: Argument.t) => x >= y
  let seq = (x: Argument.t, y: Argument.t) => x === y
  let cmp = (x: Argument.t, y: Argument.t) => compare(x, y)
  let mn = (x: Argument.t, y: Argument.t) => min(x, y)
  let mx = (x: Argument.t, y: Argument.t) => max(x, y)
  let neg = (x: Argument.t) => -x
  let plus = (x: Argument.t) => +x
}

module FloatApplied = FloatFunctor({
  type t = float
})

module type StringType = {
  type t = string
}

module StringFunctor = (Argument: StringType) => {
  let add = (x: Argument.t, y: Argument.t) => x + y
  let eq = (x: Argument.t, y: Argument.t) => x == y
  let ne = (x: Argument.t, y: Argument.t) => x != y
  let lt = (x: Argument.t, y: Argument.t) => x < y
  let le = (x: Argument.t, y: Argument.t) => x <= y
  let gt = (x: Argument.t, y: Argument.t) => x > y
  let ge = (x: Argument.t, y: Argument.t) => x >= y
  let seq = (x: Argument.t, y: Argument.t) => x === y
  let cmp = (x: Argument.t, y: Argument.t) => compare(x, y)
  let mn = (x: Argument.t, y: Argument.t) => min(x, y)
  let mx = (x: Argument.t, y: Argument.t) => max(x, y)
}

module StringApplied = StringFunctor({
  type t = string
})

module type BigintType = {
  type t = bigint
}

module BigintFunctor = (Argument: BigintType) => {
  let add = (x: Argument.t, y: Argument.t) => x + y
  let sub = (x: Argument.t, y: Argument.t) => x - y
  let mul = (x: Argument.t, y: Argument.t) => x * y
  let div = (x: Argument.t, y: Argument.t) => x / y
  let rem = (x: Argument.t, y: Argument.t) => x % y
  let pow = (x: Argument.t, y: Argument.t) => x ** y
  let and_ = (x: Argument.t, y: Argument.t) => x &&& y
  let or_ = (x: Argument.t, y: Argument.t) => x ||| y
  let xor = (x: Argument.t, y: Argument.t) => x ^^^ y
  let shl = (x: Argument.t, y: Argument.t) => x << y
  let shr = (x: Argument.t, y: Argument.t) => x >> y
  let eq = (x: Argument.t, y: Argument.t) => x == y
  let ne = (x: Argument.t, y: Argument.t) => x != y
  let lt = (x: Argument.t, y: Argument.t) => x < y
  let le = (x: Argument.t, y: Argument.t) => x <= y
  let gt = (x: Argument.t, y: Argument.t) => x > y
  let ge = (x: Argument.t, y: Argument.t) => x >= y
  let seq = (x: Argument.t, y: Argument.t) => x === y
  let cmp = (x: Argument.t, y: Argument.t) => compare(x, y)
  let mn = (x: Argument.t, y: Argument.t) => min(x, y)
  let mx = (x: Argument.t, y: Argument.t) => max(x, y)
  let neg = (x: Argument.t) => -x
  let plus = (x: Argument.t) => +x
  let not_ = (x: Argument.t) => ~~~x
}

module BigintApplied = BigintFunctor({
  type t = bigint
})

module type IntType = {
  type t = int
}

module IntFunctor = (Argument: IntType) => {
  let add = (x: Argument.t, y: Argument.t) => x + y
  let sub = (x: Argument.t, y: Argument.t) => x - y
  let mul = (x: Argument.t, y: Argument.t) => x * y
  let div = (x: Argument.t, y: Argument.t) => x / y
  let rem = (x: Argument.t, y: Argument.t) => x % y
  let pow = (x: Argument.t, y: Argument.t) => x ** y
  let and_ = (x: Argument.t, y: Argument.t) => x &&& y
  let or_ = (x: Argument.t, y: Argument.t) => x ||| y
  let xor = (x: Argument.t, y: Argument.t) => x ^^^ y
  let shl = (x: Argument.t, y: Argument.t) => x << y
  let shr = (x: Argument.t, y: Argument.t) => x >> y
  let ushr = (x: Argument.t, y: Argument.t) => x >>> y
  let eq = (x: Argument.t, y: Argument.t) => x == y
  let ne = (x: Argument.t, y: Argument.t) => x != y
  let lt = (x: Argument.t, y: Argument.t) => x < y
  let le = (x: Argument.t, y: Argument.t) => x <= y
  let gt = (x: Argument.t, y: Argument.t) => x > y
  let ge = (x: Argument.t, y: Argument.t) => x >= y
  let seq = (x: Argument.t, y: Argument.t) => x === y
  let cmp = (x: Argument.t, y: Argument.t) => compare(x, y)
  let mn = (x: Argument.t, y: Argument.t) => min(x, y)
  let mx = (x: Argument.t, y: Argument.t) => max(x, y)
  let neg = (x: Argument.t) => -x
  let plus = (x: Argument.t) => +x
  let not_ = (x: Argument.t) => ~~~x
}

module IntApplied = IntFunctor({
  type t = int
})

module type BoolType = {
  type t = bool
}

module BoolFunctor = (Argument: BoolType) => {
  let eq = (x: Argument.t, y: Argument.t) => x == y
  let ne = (x: Argument.t, y: Argument.t) => x != y
  let lt = (x: Argument.t, y: Argument.t) => x < y
  let le = (x: Argument.t, y: Argument.t) => x <= y
  let gt = (x: Argument.t, y: Argument.t) => x > y
  let ge = (x: Argument.t, y: Argument.t) => x >= y
  let seq = (x: Argument.t, y: Argument.t) => x === y
  let cmp = (x: Argument.t, y: Argument.t) => compare(x, y)
  let mn = (x: Argument.t, y: Argument.t) => min(x, y)
  let mx = (x: Argument.t, y: Argument.t) => max(x, y)
}

module BoolApplied = BoolFunctor({
  type t = bool
})

// Arithmetic on a private abbreviation is refused; the comparisons are not.

module FloatPrivate: {
  type t = private float
  let make: float => t
} = {
  type t = float
  let make = x => x
}

module FloatPrivateUse = {
  type t = FloatPrivate.t
  let eq = (x: t, y: t) => x == y
  let ne = (x: t, y: t) => x != y
  let lt = (x: t, y: t) => x < y
  let le = (x: t, y: t) => x <= y
  let gt = (x: t, y: t) => x > y
  let ge = (x: t, y: t) => x >= y
  let seq = (x: t, y: t) => x === y
  let cmp = (x: t, y: t) => compare(x, y)
  let mn = (x: t, y: t) => min(x, y)
  let mx = (x: t, y: t) => max(x, y)
}

module StringPrivate: {
  type t = private string
  let make: string => t
} = {
  type t = string
  let make = x => x
}

module StringPrivateUse = {
  type t = StringPrivate.t
  let eq = (x: t, y: t) => x == y
  let ne = (x: t, y: t) => x != y
  let lt = (x: t, y: t) => x < y
  let le = (x: t, y: t) => x <= y
  let gt = (x: t, y: t) => x > y
  let ge = (x: t, y: t) => x >= y
  let seq = (x: t, y: t) => x === y
  let cmp = (x: t, y: t) => compare(x, y)
  let mn = (x: t, y: t) => min(x, y)
  let mx = (x: t, y: t) => max(x, y)
}

module BigintPrivate: {
  type t = private bigint
  let make: bigint => t
} = {
  type t = bigint
  let make = x => x
}

module BigintPrivateUse = {
  type t = BigintPrivate.t
  let eq = (x: t, y: t) => x == y
  let ne = (x: t, y: t) => x != y
  let lt = (x: t, y: t) => x < y
  let le = (x: t, y: t) => x <= y
  let gt = (x: t, y: t) => x > y
  let ge = (x: t, y: t) => x >= y
  let seq = (x: t, y: t) => x === y
  let cmp = (x: t, y: t) => compare(x, y)
  let mn = (x: t, y: t) => min(x, y)
  let mx = (x: t, y: t) => max(x, y)
}

module IntPrivate: {
  type t = private int
  let make: int => t
} = {
  type t = int
  let make = x => x
}

module IntPrivateUse = {
  type t = IntPrivate.t
  let eq = (x: t, y: t) => x == y
  let ne = (x: t, y: t) => x != y
  let lt = (x: t, y: t) => x < y
  let le = (x: t, y: t) => x <= y
  let gt = (x: t, y: t) => x > y
  let ge = (x: t, y: t) => x >= y
  let seq = (x: t, y: t) => x === y
  let cmp = (x: t, y: t) => compare(x, y)
  let mn = (x: t, y: t) => min(x, y)
  let mx = (x: t, y: t) => max(x, y)
}

module BoolPrivate: {
  type t = private bool
  let make: bool => t
} = {
  type t = bool
  let make = x => x
}

module BoolPrivateUse = {
  type t = BoolPrivate.t
  let eq = (x: t, y: t) => x == y
  let ne = (x: t, y: t) => x != y
  let lt = (x: t, y: t) => x < y
  let le = (x: t, y: t) => x <= y
  let gt = (x: t, y: t) => x > y
  let ge = (x: t, y: t) => x >= y
  let seq = (x: t, y: t) => x === y
  let cmp = (x: t, y: t) => compare(x, y)
  let mn = (x: t, y: t) => min(x, y)
  let mx = (x: t, y: t) => max(x, y)
}

describe(__MODULE__, () => {
  test("float, same file", () => {
    eq(__LOC__, FloatSameFile.add(7.5, 2.0), 9.5)
    eq(__LOC__, FloatSameFile.sub(7.5, 2.0), 5.5)
    eq(__LOC__, FloatSameFile.mul(7.5, 2.0), 15.0)
    eq(__LOC__, FloatSameFile.div(7.5, 2.0), 3.75)
    eq(__LOC__, FloatSameFile.rem(7.5, 2.0), 1.5)
    eq(__LOC__, FloatSameFile.pow(7.5, 2.0), 56.25)
    eq(__LOC__, FloatSameFile.eq(7.5, 2.0), false)
    eq(__LOC__, FloatSameFile.ne(7.5, 2.0), true)
    eq(__LOC__, FloatSameFile.lt(7.5, 2.0), false)
    eq(__LOC__, FloatSameFile.le(7.5, 2.0), false)
    eq(__LOC__, FloatSameFile.gt(7.5, 2.0), true)
    eq(__LOC__, FloatSameFile.ge(7.5, 2.0), true)
    eq(__LOC__, FloatSameFile.seq(7.5, 2.0), false)
    eq(__LOC__, FloatSameFile.cmp(7.5, 2.0), 1)
    eq(__LOC__, FloatSameFile.mn(7.5, 2.0), 2.0)
    eq(__LOC__, FloatSameFile.mx(7.5, 2.0), 7.5)
    eq(__LOC__, FloatSameFile.neg(7.5), -7.5)
    eq(__LOC__, FloatSameFile.plus(7.5), 7.5)
  })

  test("string, same file", () => {
    eq(__LOC__, StringSameFile.add("b", "a"), "ba")
    eq(__LOC__, StringSameFile.eq("b", "a"), false)
    eq(__LOC__, StringSameFile.ne("b", "a"), true)
    eq(__LOC__, StringSameFile.lt("b", "a"), false)
    eq(__LOC__, StringSameFile.le("b", "a"), false)
    eq(__LOC__, StringSameFile.gt("b", "a"), true)
    eq(__LOC__, StringSameFile.ge("b", "a"), true)
    eq(__LOC__, StringSameFile.seq("b", "a"), false)
    eq(__LOC__, StringSameFile.cmp("b", "a"), 1)
    eq(__LOC__, StringSameFile.mn("b", "a"), "a")
    eq(__LOC__, StringSameFile.mx("b", "a"), "b")
  })

  test("bigint, same file", () => {
    eq(__LOC__, BigintSameFile.add(7n, 2n), 9n)
    eq(__LOC__, BigintSameFile.sub(7n, 2n), 5n)
    eq(__LOC__, BigintSameFile.mul(7n, 2n), 14n)
    eq(__LOC__, BigintSameFile.div(7n, 2n), 3n)
    eq(__LOC__, BigintSameFile.rem(7n, 2n), 1n)
    eq(__LOC__, BigintSameFile.pow(7n, 2n), 49n)
    eq(__LOC__, BigintSameFile.and_(7n, 2n), 2n)
    eq(__LOC__, BigintSameFile.or_(7n, 2n), 7n)
    eq(__LOC__, BigintSameFile.xor(7n, 2n), 5n)
    eq(__LOC__, BigintSameFile.shl(7n, 2n), 28n)
    eq(__LOC__, BigintSameFile.shr(7n, 2n), 1n)
    eq(__LOC__, BigintSameFile.eq(7n, 2n), false)
    eq(__LOC__, BigintSameFile.ne(7n, 2n), true)
    eq(__LOC__, BigintSameFile.lt(7n, 2n), false)
    eq(__LOC__, BigintSameFile.le(7n, 2n), false)
    eq(__LOC__, BigintSameFile.gt(7n, 2n), true)
    eq(__LOC__, BigintSameFile.ge(7n, 2n), true)
    eq(__LOC__, BigintSameFile.seq(7n, 2n), false)
    eq(__LOC__, BigintSameFile.cmp(7n, 2n), 1)
    eq(__LOC__, BigintSameFile.mn(7n, 2n), 2n)
    eq(__LOC__, BigintSameFile.mx(7n, 2n), 7n)
    eq(__LOC__, BigintSameFile.neg(7n), -7n)
    eq(__LOC__, BigintSameFile.plus(7n), 7n)
    eq(__LOC__, BigintSameFile.not_(7n), -8n)
  })

  test("int, same file", () => {
    eq(__LOC__, IntSameFile.add(7, 2), 9)
    eq(__LOC__, IntSameFile.sub(7, 2), 5)
    eq(__LOC__, IntSameFile.mul(7, 2), 14)
    eq(__LOC__, IntSameFile.div(7, 2), 3)
    eq(__LOC__, IntSameFile.rem(7, 2), 1)
    eq(__LOC__, IntSameFile.pow(7, 2), 49)
    eq(__LOC__, IntSameFile.and_(7, 2), 2)
    eq(__LOC__, IntSameFile.or_(7, 2), 7)
    eq(__LOC__, IntSameFile.xor(7, 2), 5)
    eq(__LOC__, IntSameFile.shl(7, 2), 28)
    eq(__LOC__, IntSameFile.shr(7, 2), 1)
    eq(__LOC__, IntSameFile.ushr(7, 2), 1)
    eq(__LOC__, IntSameFile.eq(7, 2), false)
    eq(__LOC__, IntSameFile.ne(7, 2), true)
    eq(__LOC__, IntSameFile.lt(7, 2), false)
    eq(__LOC__, IntSameFile.le(7, 2), false)
    eq(__LOC__, IntSameFile.gt(7, 2), true)
    eq(__LOC__, IntSameFile.ge(7, 2), true)
    eq(__LOC__, IntSameFile.seq(7, 2), false)
    eq(__LOC__, IntSameFile.cmp(7, 2), 1)
    eq(__LOC__, IntSameFile.mn(7, 2), 2)
    eq(__LOC__, IntSameFile.mx(7, 2), 7)
    eq(__LOC__, IntSameFile.neg(7), -7)
    eq(__LOC__, IntSameFile.plus(7), 7)
    eq(__LOC__, IntSameFile.not_(7), -8)
  })

  test("bool, same file", () => {
    eq(__LOC__, BoolSameFile.eq(true, false), false)
    eq(__LOC__, BoolSameFile.ne(true, false), true)
    eq(__LOC__, BoolSameFile.lt(true, false), false)
    eq(__LOC__, BoolSameFile.le(true, false), false)
    eq(__LOC__, BoolSameFile.gt(true, false), true)
    eq(__LOC__, BoolSameFile.ge(true, false), true)
    eq(__LOC__, BoolSameFile.seq(true, false), false)
    eq(__LOC__, BoolSameFile.cmp(true, false), 1)
    eq(__LOC__, BoolSameFile.mn(true, false), false)
    eq(__LOC__, BoolSameFile.mx(true, false), true)
  })

  test("float, submodule", () => {
    eq(__LOC__, FloatSubmodule.add(7.5, 2.0), 9.5)
    eq(__LOC__, FloatSubmodule.sub(7.5, 2.0), 5.5)
    eq(__LOC__, FloatSubmodule.mul(7.5, 2.0), 15.0)
    eq(__LOC__, FloatSubmodule.div(7.5, 2.0), 3.75)
    eq(__LOC__, FloatSubmodule.rem(7.5, 2.0), 1.5)
    eq(__LOC__, FloatSubmodule.pow(7.5, 2.0), 56.25)
    eq(__LOC__, FloatSubmodule.eq(7.5, 2.0), false)
    eq(__LOC__, FloatSubmodule.ne(7.5, 2.0), true)
    eq(__LOC__, FloatSubmodule.lt(7.5, 2.0), false)
    eq(__LOC__, FloatSubmodule.le(7.5, 2.0), false)
    eq(__LOC__, FloatSubmodule.gt(7.5, 2.0), true)
    eq(__LOC__, FloatSubmodule.ge(7.5, 2.0), true)
    eq(__LOC__, FloatSubmodule.seq(7.5, 2.0), false)
    eq(__LOC__, FloatSubmodule.cmp(7.5, 2.0), 1)
    eq(__LOC__, FloatSubmodule.mn(7.5, 2.0), 2.0)
    eq(__LOC__, FloatSubmodule.mx(7.5, 2.0), 7.5)
    eq(__LOC__, FloatSubmodule.neg(7.5), -7.5)
    eq(__LOC__, FloatSubmodule.plus(7.5), 7.5)
  })

  test("string, submodule", () => {
    eq(__LOC__, StringSubmodule.add("b", "a"), "ba")
    eq(__LOC__, StringSubmodule.eq("b", "a"), false)
    eq(__LOC__, StringSubmodule.ne("b", "a"), true)
    eq(__LOC__, StringSubmodule.lt("b", "a"), false)
    eq(__LOC__, StringSubmodule.le("b", "a"), false)
    eq(__LOC__, StringSubmodule.gt("b", "a"), true)
    eq(__LOC__, StringSubmodule.ge("b", "a"), true)
    eq(__LOC__, StringSubmodule.seq("b", "a"), false)
    eq(__LOC__, StringSubmodule.cmp("b", "a"), 1)
    eq(__LOC__, StringSubmodule.mn("b", "a"), "a")
    eq(__LOC__, StringSubmodule.mx("b", "a"), "b")
  })

  test("bigint, submodule", () => {
    eq(__LOC__, BigintSubmodule.add(7n, 2n), 9n)
    eq(__LOC__, BigintSubmodule.sub(7n, 2n), 5n)
    eq(__LOC__, BigintSubmodule.mul(7n, 2n), 14n)
    eq(__LOC__, BigintSubmodule.div(7n, 2n), 3n)
    eq(__LOC__, BigintSubmodule.rem(7n, 2n), 1n)
    eq(__LOC__, BigintSubmodule.pow(7n, 2n), 49n)
    eq(__LOC__, BigintSubmodule.and_(7n, 2n), 2n)
    eq(__LOC__, BigintSubmodule.or_(7n, 2n), 7n)
    eq(__LOC__, BigintSubmodule.xor(7n, 2n), 5n)
    eq(__LOC__, BigintSubmodule.shl(7n, 2n), 28n)
    eq(__LOC__, BigintSubmodule.shr(7n, 2n), 1n)
    eq(__LOC__, BigintSubmodule.eq(7n, 2n), false)
    eq(__LOC__, BigintSubmodule.ne(7n, 2n), true)
    eq(__LOC__, BigintSubmodule.lt(7n, 2n), false)
    eq(__LOC__, BigintSubmodule.le(7n, 2n), false)
    eq(__LOC__, BigintSubmodule.gt(7n, 2n), true)
    eq(__LOC__, BigintSubmodule.ge(7n, 2n), true)
    eq(__LOC__, BigintSubmodule.seq(7n, 2n), false)
    eq(__LOC__, BigintSubmodule.cmp(7n, 2n), 1)
    eq(__LOC__, BigintSubmodule.mn(7n, 2n), 2n)
    eq(__LOC__, BigintSubmodule.mx(7n, 2n), 7n)
    eq(__LOC__, BigintSubmodule.neg(7n), -7n)
    eq(__LOC__, BigintSubmodule.plus(7n), 7n)
    eq(__LOC__, BigintSubmodule.not_(7n), -8n)
  })

  test("int, submodule", () => {
    eq(__LOC__, IntSubmodule.add(7, 2), 9)
    eq(__LOC__, IntSubmodule.sub(7, 2), 5)
    eq(__LOC__, IntSubmodule.mul(7, 2), 14)
    eq(__LOC__, IntSubmodule.div(7, 2), 3)
    eq(__LOC__, IntSubmodule.rem(7, 2), 1)
    eq(__LOC__, IntSubmodule.pow(7, 2), 49)
    eq(__LOC__, IntSubmodule.and_(7, 2), 2)
    eq(__LOC__, IntSubmodule.or_(7, 2), 7)
    eq(__LOC__, IntSubmodule.xor(7, 2), 5)
    eq(__LOC__, IntSubmodule.shl(7, 2), 28)
    eq(__LOC__, IntSubmodule.shr(7, 2), 1)
    eq(__LOC__, IntSubmodule.ushr(7, 2), 1)
    eq(__LOC__, IntSubmodule.eq(7, 2), false)
    eq(__LOC__, IntSubmodule.ne(7, 2), true)
    eq(__LOC__, IntSubmodule.lt(7, 2), false)
    eq(__LOC__, IntSubmodule.le(7, 2), false)
    eq(__LOC__, IntSubmodule.gt(7, 2), true)
    eq(__LOC__, IntSubmodule.ge(7, 2), true)
    eq(__LOC__, IntSubmodule.seq(7, 2), false)
    eq(__LOC__, IntSubmodule.cmp(7, 2), 1)
    eq(__LOC__, IntSubmodule.mn(7, 2), 2)
    eq(__LOC__, IntSubmodule.mx(7, 2), 7)
    eq(__LOC__, IntSubmodule.neg(7), -7)
    eq(__LOC__, IntSubmodule.plus(7), 7)
    eq(__LOC__, IntSubmodule.not_(7), -8)
  })

  test("bool, submodule", () => {
    eq(__LOC__, BoolSubmodule.eq(true, false), false)
    eq(__LOC__, BoolSubmodule.ne(true, false), true)
    eq(__LOC__, BoolSubmodule.lt(true, false), false)
    eq(__LOC__, BoolSubmodule.le(true, false), false)
    eq(__LOC__, BoolSubmodule.gt(true, false), true)
    eq(__LOC__, BoolSubmodule.ge(true, false), true)
    eq(__LOC__, BoolSubmodule.seq(true, false), false)
    eq(__LOC__, BoolSubmodule.cmp(true, false), 1)
    eq(__LOC__, BoolSubmodule.mn(true, false), false)
    eq(__LOC__, BoolSubmodule.mx(true, false), true)
  })

  test("float, chain", () => {
    eq(__LOC__, FloatChain.add(7.5, 2.0), 9.5)
    eq(__LOC__, FloatChain.sub(7.5, 2.0), 5.5)
    eq(__LOC__, FloatChain.mul(7.5, 2.0), 15.0)
    eq(__LOC__, FloatChain.div(7.5, 2.0), 3.75)
    eq(__LOC__, FloatChain.rem(7.5, 2.0), 1.5)
    eq(__LOC__, FloatChain.pow(7.5, 2.0), 56.25)
    eq(__LOC__, FloatChain.eq(7.5, 2.0), false)
    eq(__LOC__, FloatChain.ne(7.5, 2.0), true)
    eq(__LOC__, FloatChain.lt(7.5, 2.0), false)
    eq(__LOC__, FloatChain.le(7.5, 2.0), false)
    eq(__LOC__, FloatChain.gt(7.5, 2.0), true)
    eq(__LOC__, FloatChain.ge(7.5, 2.0), true)
    eq(__LOC__, FloatChain.seq(7.5, 2.0), false)
    eq(__LOC__, FloatChain.cmp(7.5, 2.0), 1)
    eq(__LOC__, FloatChain.mn(7.5, 2.0), 2.0)
    eq(__LOC__, FloatChain.mx(7.5, 2.0), 7.5)
    eq(__LOC__, FloatChain.neg(7.5), -7.5)
    eq(__LOC__, FloatChain.plus(7.5), 7.5)
  })

  test("string, chain", () => {
    eq(__LOC__, StringChain.add("b", "a"), "ba")
    eq(__LOC__, StringChain.eq("b", "a"), false)
    eq(__LOC__, StringChain.ne("b", "a"), true)
    eq(__LOC__, StringChain.lt("b", "a"), false)
    eq(__LOC__, StringChain.le("b", "a"), false)
    eq(__LOC__, StringChain.gt("b", "a"), true)
    eq(__LOC__, StringChain.ge("b", "a"), true)
    eq(__LOC__, StringChain.seq("b", "a"), false)
    eq(__LOC__, StringChain.cmp("b", "a"), 1)
    eq(__LOC__, StringChain.mn("b", "a"), "a")
    eq(__LOC__, StringChain.mx("b", "a"), "b")
  })

  test("bigint, chain", () => {
    eq(__LOC__, BigintChain.add(7n, 2n), 9n)
    eq(__LOC__, BigintChain.sub(7n, 2n), 5n)
    eq(__LOC__, BigintChain.mul(7n, 2n), 14n)
    eq(__LOC__, BigintChain.div(7n, 2n), 3n)
    eq(__LOC__, BigintChain.rem(7n, 2n), 1n)
    eq(__LOC__, BigintChain.pow(7n, 2n), 49n)
    eq(__LOC__, BigintChain.and_(7n, 2n), 2n)
    eq(__LOC__, BigintChain.or_(7n, 2n), 7n)
    eq(__LOC__, BigintChain.xor(7n, 2n), 5n)
    eq(__LOC__, BigintChain.shl(7n, 2n), 28n)
    eq(__LOC__, BigintChain.shr(7n, 2n), 1n)
    eq(__LOC__, BigintChain.eq(7n, 2n), false)
    eq(__LOC__, BigintChain.ne(7n, 2n), true)
    eq(__LOC__, BigintChain.lt(7n, 2n), false)
    eq(__LOC__, BigintChain.le(7n, 2n), false)
    eq(__LOC__, BigintChain.gt(7n, 2n), true)
    eq(__LOC__, BigintChain.ge(7n, 2n), true)
    eq(__LOC__, BigintChain.seq(7n, 2n), false)
    eq(__LOC__, BigintChain.cmp(7n, 2n), 1)
    eq(__LOC__, BigintChain.mn(7n, 2n), 2n)
    eq(__LOC__, BigintChain.mx(7n, 2n), 7n)
    eq(__LOC__, BigintChain.neg(7n), -7n)
    eq(__LOC__, BigintChain.plus(7n), 7n)
    eq(__LOC__, BigintChain.not_(7n), -8n)
  })

  test("int, chain", () => {
    eq(__LOC__, IntChain.add(7, 2), 9)
    eq(__LOC__, IntChain.sub(7, 2), 5)
    eq(__LOC__, IntChain.mul(7, 2), 14)
    eq(__LOC__, IntChain.div(7, 2), 3)
    eq(__LOC__, IntChain.rem(7, 2), 1)
    eq(__LOC__, IntChain.pow(7, 2), 49)
    eq(__LOC__, IntChain.and_(7, 2), 2)
    eq(__LOC__, IntChain.or_(7, 2), 7)
    eq(__LOC__, IntChain.xor(7, 2), 5)
    eq(__LOC__, IntChain.shl(7, 2), 28)
    eq(__LOC__, IntChain.shr(7, 2), 1)
    eq(__LOC__, IntChain.ushr(7, 2), 1)
    eq(__LOC__, IntChain.eq(7, 2), false)
    eq(__LOC__, IntChain.ne(7, 2), true)
    eq(__LOC__, IntChain.lt(7, 2), false)
    eq(__LOC__, IntChain.le(7, 2), false)
    eq(__LOC__, IntChain.gt(7, 2), true)
    eq(__LOC__, IntChain.ge(7, 2), true)
    eq(__LOC__, IntChain.seq(7, 2), false)
    eq(__LOC__, IntChain.cmp(7, 2), 1)
    eq(__LOC__, IntChain.mn(7, 2), 2)
    eq(__LOC__, IntChain.mx(7, 2), 7)
    eq(__LOC__, IntChain.neg(7), -7)
    eq(__LOC__, IntChain.plus(7), 7)
    eq(__LOC__, IntChain.not_(7), -8)
  })

  test("bool, chain", () => {
    eq(__LOC__, BoolChain.eq(true, false), false)
    eq(__LOC__, BoolChain.ne(true, false), true)
    eq(__LOC__, BoolChain.lt(true, false), false)
    eq(__LOC__, BoolChain.le(true, false), false)
    eq(__LOC__, BoolChain.gt(true, false), true)
    eq(__LOC__, BoolChain.ge(true, false), true)
    eq(__LOC__, BoolChain.seq(true, false), false)
    eq(__LOC__, BoolChain.cmp(true, false), 1)
    eq(__LOC__, BoolChain.mn(true, false), false)
    eq(__LOC__, BoolChain.mx(true, false), true)
  })

  test("float, abbreviation with a parameter", () => {
    eq(__LOC__, FloatParameter.add(7.5, 2.0), 9.5)
    eq(__LOC__, FloatParameter.sub(7.5, 2.0), 5.5)
    eq(__LOC__, FloatParameter.mul(7.5, 2.0), 15.0)
    eq(__LOC__, FloatParameter.div(7.5, 2.0), 3.75)
    eq(__LOC__, FloatParameter.rem(7.5, 2.0), 1.5)
    eq(__LOC__, FloatParameter.pow(7.5, 2.0), 56.25)
    eq(__LOC__, FloatParameter.eq(7.5, 2.0), false)
    eq(__LOC__, FloatParameter.ne(7.5, 2.0), true)
    eq(__LOC__, FloatParameter.lt(7.5, 2.0), false)
    eq(__LOC__, FloatParameter.le(7.5, 2.0), false)
    eq(__LOC__, FloatParameter.gt(7.5, 2.0), true)
    eq(__LOC__, FloatParameter.ge(7.5, 2.0), true)
    eq(__LOC__, FloatParameter.seq(7.5, 2.0), false)
    eq(__LOC__, FloatParameter.cmp(7.5, 2.0), 1)
    eq(__LOC__, FloatParameter.mn(7.5, 2.0), 2.0)
    eq(__LOC__, FloatParameter.mx(7.5, 2.0), 7.5)
    eq(__LOC__, FloatParameter.neg(7.5), -7.5)
    eq(__LOC__, FloatParameter.plus(7.5), 7.5)
  })

  test("string, abbreviation with a parameter", () => {
    eq(__LOC__, StringParameter.add("b", "a"), "ba")
    eq(__LOC__, StringParameter.eq("b", "a"), false)
    eq(__LOC__, StringParameter.ne("b", "a"), true)
    eq(__LOC__, StringParameter.lt("b", "a"), false)
    eq(__LOC__, StringParameter.le("b", "a"), false)
    eq(__LOC__, StringParameter.gt("b", "a"), true)
    eq(__LOC__, StringParameter.ge("b", "a"), true)
    eq(__LOC__, StringParameter.seq("b", "a"), false)
    eq(__LOC__, StringParameter.cmp("b", "a"), 1)
    eq(__LOC__, StringParameter.mn("b", "a"), "a")
    eq(__LOC__, StringParameter.mx("b", "a"), "b")
  })

  test("bigint, abbreviation with a parameter", () => {
    eq(__LOC__, BigintParameter.add(7n, 2n), 9n)
    eq(__LOC__, BigintParameter.sub(7n, 2n), 5n)
    eq(__LOC__, BigintParameter.mul(7n, 2n), 14n)
    eq(__LOC__, BigintParameter.div(7n, 2n), 3n)
    eq(__LOC__, BigintParameter.rem(7n, 2n), 1n)
    eq(__LOC__, BigintParameter.pow(7n, 2n), 49n)
    eq(__LOC__, BigintParameter.and_(7n, 2n), 2n)
    eq(__LOC__, BigintParameter.or_(7n, 2n), 7n)
    eq(__LOC__, BigintParameter.xor(7n, 2n), 5n)
    eq(__LOC__, BigintParameter.shl(7n, 2n), 28n)
    eq(__LOC__, BigintParameter.shr(7n, 2n), 1n)
    eq(__LOC__, BigintParameter.eq(7n, 2n), false)
    eq(__LOC__, BigintParameter.ne(7n, 2n), true)
    eq(__LOC__, BigintParameter.lt(7n, 2n), false)
    eq(__LOC__, BigintParameter.le(7n, 2n), false)
    eq(__LOC__, BigintParameter.gt(7n, 2n), true)
    eq(__LOC__, BigintParameter.ge(7n, 2n), true)
    eq(__LOC__, BigintParameter.seq(7n, 2n), false)
    eq(__LOC__, BigintParameter.cmp(7n, 2n), 1)
    eq(__LOC__, BigintParameter.mn(7n, 2n), 2n)
    eq(__LOC__, BigintParameter.mx(7n, 2n), 7n)
    eq(__LOC__, BigintParameter.neg(7n), -7n)
    eq(__LOC__, BigintParameter.plus(7n), 7n)
    eq(__LOC__, BigintParameter.not_(7n), -8n)
  })

  test("int, abbreviation with a parameter", () => {
    eq(__LOC__, IntParameter.add(7, 2), 9)
    eq(__LOC__, IntParameter.sub(7, 2), 5)
    eq(__LOC__, IntParameter.mul(7, 2), 14)
    eq(__LOC__, IntParameter.div(7, 2), 3)
    eq(__LOC__, IntParameter.rem(7, 2), 1)
    eq(__LOC__, IntParameter.pow(7, 2), 49)
    eq(__LOC__, IntParameter.and_(7, 2), 2)
    eq(__LOC__, IntParameter.or_(7, 2), 7)
    eq(__LOC__, IntParameter.xor(7, 2), 5)
    eq(__LOC__, IntParameter.shl(7, 2), 28)
    eq(__LOC__, IntParameter.shr(7, 2), 1)
    eq(__LOC__, IntParameter.ushr(7, 2), 1)
    eq(__LOC__, IntParameter.eq(7, 2), false)
    eq(__LOC__, IntParameter.ne(7, 2), true)
    eq(__LOC__, IntParameter.lt(7, 2), false)
    eq(__LOC__, IntParameter.le(7, 2), false)
    eq(__LOC__, IntParameter.gt(7, 2), true)
    eq(__LOC__, IntParameter.ge(7, 2), true)
    eq(__LOC__, IntParameter.seq(7, 2), false)
    eq(__LOC__, IntParameter.cmp(7, 2), 1)
    eq(__LOC__, IntParameter.mn(7, 2), 2)
    eq(__LOC__, IntParameter.mx(7, 2), 7)
    eq(__LOC__, IntParameter.neg(7), -7)
    eq(__LOC__, IntParameter.plus(7), 7)
    eq(__LOC__, IntParameter.not_(7), -8)
  })

  test("bool, abbreviation with a parameter", () => {
    eq(__LOC__, BoolParameter.eq(true, false), false)
    eq(__LOC__, BoolParameter.ne(true, false), true)
    eq(__LOC__, BoolParameter.lt(true, false), false)
    eq(__LOC__, BoolParameter.le(true, false), false)
    eq(__LOC__, BoolParameter.gt(true, false), true)
    eq(__LOC__, BoolParameter.ge(true, false), true)
    eq(__LOC__, BoolParameter.seq(true, false), false)
    eq(__LOC__, BoolParameter.cmp(true, false), 1)
    eq(__LOC__, BoolParameter.mn(true, false), false)
    eq(__LOC__, BoolParameter.mx(true, false), true)
  })

  test("float, record field", () => {
    let r: floatRecord = {x: 7.5, y: 2.0}
    eq(__LOC__, FloatField.add(r), 9.5)
    eq(__LOC__, FloatField.sub(r), 5.5)
    eq(__LOC__, FloatField.mul(r), 15.0)
    eq(__LOC__, FloatField.div(r), 3.75)
    eq(__LOC__, FloatField.rem(r), 1.5)
    eq(__LOC__, FloatField.pow(r), 56.25)
    eq(__LOC__, FloatField.eq(r), false)
    eq(__LOC__, FloatField.ne(r), true)
    eq(__LOC__, FloatField.lt(r), false)
    eq(__LOC__, FloatField.le(r), false)
    eq(__LOC__, FloatField.gt(r), true)
    eq(__LOC__, FloatField.ge(r), true)
    eq(__LOC__, FloatField.seq(r), false)
    eq(__LOC__, FloatField.cmp(r), 1)
    eq(__LOC__, FloatField.mn(r), 2.0)
    eq(__LOC__, FloatField.mx(r), 7.5)
    eq(__LOC__, FloatField.neg(r), -7.5)
    eq(__LOC__, FloatField.plus(r), 7.5)
  })

  test("string, record field", () => {
    let r: stringRecord = {x: "b", y: "a"}
    eq(__LOC__, StringField.add(r), "ba")
    eq(__LOC__, StringField.eq(r), false)
    eq(__LOC__, StringField.ne(r), true)
    eq(__LOC__, StringField.lt(r), false)
    eq(__LOC__, StringField.le(r), false)
    eq(__LOC__, StringField.gt(r), true)
    eq(__LOC__, StringField.ge(r), true)
    eq(__LOC__, StringField.seq(r), false)
    eq(__LOC__, StringField.cmp(r), 1)
    eq(__LOC__, StringField.mn(r), "a")
    eq(__LOC__, StringField.mx(r), "b")
  })

  test("bigint, record field", () => {
    let r: bigintRecord = {x: 7n, y: 2n}
    eq(__LOC__, BigintField.add(r), 9n)
    eq(__LOC__, BigintField.sub(r), 5n)
    eq(__LOC__, BigintField.mul(r), 14n)
    eq(__LOC__, BigintField.div(r), 3n)
    eq(__LOC__, BigintField.rem(r), 1n)
    eq(__LOC__, BigintField.pow(r), 49n)
    eq(__LOC__, BigintField.and_(r), 2n)
    eq(__LOC__, BigintField.or_(r), 7n)
    eq(__LOC__, BigintField.xor(r), 5n)
    eq(__LOC__, BigintField.shl(r), 28n)
    eq(__LOC__, BigintField.shr(r), 1n)
    eq(__LOC__, BigintField.eq(r), false)
    eq(__LOC__, BigintField.ne(r), true)
    eq(__LOC__, BigintField.lt(r), false)
    eq(__LOC__, BigintField.le(r), false)
    eq(__LOC__, BigintField.gt(r), true)
    eq(__LOC__, BigintField.ge(r), true)
    eq(__LOC__, BigintField.seq(r), false)
    eq(__LOC__, BigintField.cmp(r), 1)
    eq(__LOC__, BigintField.mn(r), 2n)
    eq(__LOC__, BigintField.mx(r), 7n)
    eq(__LOC__, BigintField.neg(r), -7n)
    eq(__LOC__, BigintField.plus(r), 7n)
    eq(__LOC__, BigintField.not_(r), -8n)
  })

  test("int, record field", () => {
    let r: intRecord = {x: 7, y: 2}
    eq(__LOC__, IntField.add(r), 9)
    eq(__LOC__, IntField.sub(r), 5)
    eq(__LOC__, IntField.mul(r), 14)
    eq(__LOC__, IntField.div(r), 3)
    eq(__LOC__, IntField.rem(r), 1)
    eq(__LOC__, IntField.pow(r), 49)
    eq(__LOC__, IntField.and_(r), 2)
    eq(__LOC__, IntField.or_(r), 7)
    eq(__LOC__, IntField.xor(r), 5)
    eq(__LOC__, IntField.shl(r), 28)
    eq(__LOC__, IntField.shr(r), 1)
    eq(__LOC__, IntField.ushr(r), 1)
    eq(__LOC__, IntField.eq(r), false)
    eq(__LOC__, IntField.ne(r), true)
    eq(__LOC__, IntField.lt(r), false)
    eq(__LOC__, IntField.le(r), false)
    eq(__LOC__, IntField.gt(r), true)
    eq(__LOC__, IntField.ge(r), true)
    eq(__LOC__, IntField.seq(r), false)
    eq(__LOC__, IntField.cmp(r), 1)
    eq(__LOC__, IntField.mn(r), 2)
    eq(__LOC__, IntField.mx(r), 7)
    eq(__LOC__, IntField.neg(r), -7)
    eq(__LOC__, IntField.plus(r), 7)
    eq(__LOC__, IntField.not_(r), -8)
  })

  test("bool, record field", () => {
    let r: boolRecord = {x: true, y: false}
    eq(__LOC__, BoolField.eq(r), false)
    eq(__LOC__, BoolField.ne(r), true)
    eq(__LOC__, BoolField.lt(r), false)
    eq(__LOC__, BoolField.le(r), false)
    eq(__LOC__, BoolField.gt(r), true)
    eq(__LOC__, BoolField.ge(r), true)
    eq(__LOC__, BoolField.seq(r), false)
    eq(__LOC__, BoolField.cmp(r), 1)
    eq(__LOC__, BoolField.mn(r), false)
    eq(__LOC__, BoolField.mx(r), true)
  })

  test("float, local module", () => {
    module Local = {
      type t = float
      let add = (x: t, y: t) => x + y
      let sub = (x: t, y: t) => x - y
      let mul = (x: t, y: t) => x * y
      let div = (x: t, y: t) => x / y
      let rem = (x: t, y: t) => x % y
      let pow = (x: t, y: t) => x ** y
      let eq = (x: t, y: t) => x == y
      let ne = (x: t, y: t) => x != y
      let lt = (x: t, y: t) => x < y
      let le = (x: t, y: t) => x <= y
      let gt = (x: t, y: t) => x > y
      let ge = (x: t, y: t) => x >= y
      let seq = (x: t, y: t) => x === y
      let cmp = (x: t, y: t) => compare(x, y)
      let mn = (x: t, y: t) => min(x, y)
      let mx = (x: t, y: t) => max(x, y)
      let neg = (x: t) => -x
      let plus = (x: t) => +x
    }
    eq(__LOC__, Local.add(7.5, 2.0), 9.5)
    eq(__LOC__, Local.sub(7.5, 2.0), 5.5)
    eq(__LOC__, Local.mul(7.5, 2.0), 15.0)
    eq(__LOC__, Local.div(7.5, 2.0), 3.75)
    eq(__LOC__, Local.rem(7.5, 2.0), 1.5)
    eq(__LOC__, Local.pow(7.5, 2.0), 56.25)
    eq(__LOC__, Local.eq(7.5, 2.0), false)
    eq(__LOC__, Local.ne(7.5, 2.0), true)
    eq(__LOC__, Local.lt(7.5, 2.0), false)
    eq(__LOC__, Local.le(7.5, 2.0), false)
    eq(__LOC__, Local.gt(7.5, 2.0), true)
    eq(__LOC__, Local.ge(7.5, 2.0), true)
    eq(__LOC__, Local.seq(7.5, 2.0), false)
    eq(__LOC__, Local.cmp(7.5, 2.0), 1)
    eq(__LOC__, Local.mn(7.5, 2.0), 2.0)
    eq(__LOC__, Local.mx(7.5, 2.0), 7.5)
    eq(__LOC__, Local.neg(7.5), -7.5)
    eq(__LOC__, Local.plus(7.5), 7.5)
  })

  test("string, local module", () => {
    module Local = {
      type t = string
      let add = (x: t, y: t) => x + y
      let eq = (x: t, y: t) => x == y
      let ne = (x: t, y: t) => x != y
      let lt = (x: t, y: t) => x < y
      let le = (x: t, y: t) => x <= y
      let gt = (x: t, y: t) => x > y
      let ge = (x: t, y: t) => x >= y
      let seq = (x: t, y: t) => x === y
      let cmp = (x: t, y: t) => compare(x, y)
      let mn = (x: t, y: t) => min(x, y)
      let mx = (x: t, y: t) => max(x, y)
    }
    eq(__LOC__, Local.add("b", "a"), "ba")
    eq(__LOC__, Local.eq("b", "a"), false)
    eq(__LOC__, Local.ne("b", "a"), true)
    eq(__LOC__, Local.lt("b", "a"), false)
    eq(__LOC__, Local.le("b", "a"), false)
    eq(__LOC__, Local.gt("b", "a"), true)
    eq(__LOC__, Local.ge("b", "a"), true)
    eq(__LOC__, Local.seq("b", "a"), false)
    eq(__LOC__, Local.cmp("b", "a"), 1)
    eq(__LOC__, Local.mn("b", "a"), "a")
    eq(__LOC__, Local.mx("b", "a"), "b")
  })

  test("bigint, local module", () => {
    module Local = {
      type t = bigint
      let add = (x: t, y: t) => x + y
      let sub = (x: t, y: t) => x - y
      let mul = (x: t, y: t) => x * y
      let div = (x: t, y: t) => x / y
      let rem = (x: t, y: t) => x % y
      let pow = (x: t, y: t) => x ** y
      let and_ = (x: t, y: t) => x &&& y
      let or_ = (x: t, y: t) => x ||| y
      let xor = (x: t, y: t) => x ^^^ y
      let shl = (x: t, y: t) => x << y
      let shr = (x: t, y: t) => x >> y
      let eq = (x: t, y: t) => x == y
      let ne = (x: t, y: t) => x != y
      let lt = (x: t, y: t) => x < y
      let le = (x: t, y: t) => x <= y
      let gt = (x: t, y: t) => x > y
      let ge = (x: t, y: t) => x >= y
      let seq = (x: t, y: t) => x === y
      let cmp = (x: t, y: t) => compare(x, y)
      let mn = (x: t, y: t) => min(x, y)
      let mx = (x: t, y: t) => max(x, y)
      let neg = (x: t) => -x
      let plus = (x: t) => +x
      let not_ = (x: t) => ~~~x
    }
    eq(__LOC__, Local.add(7n, 2n), 9n)
    eq(__LOC__, Local.sub(7n, 2n), 5n)
    eq(__LOC__, Local.mul(7n, 2n), 14n)
    eq(__LOC__, Local.div(7n, 2n), 3n)
    eq(__LOC__, Local.rem(7n, 2n), 1n)
    eq(__LOC__, Local.pow(7n, 2n), 49n)
    eq(__LOC__, Local.and_(7n, 2n), 2n)
    eq(__LOC__, Local.or_(7n, 2n), 7n)
    eq(__LOC__, Local.xor(7n, 2n), 5n)
    eq(__LOC__, Local.shl(7n, 2n), 28n)
    eq(__LOC__, Local.shr(7n, 2n), 1n)
    eq(__LOC__, Local.eq(7n, 2n), false)
    eq(__LOC__, Local.ne(7n, 2n), true)
    eq(__LOC__, Local.lt(7n, 2n), false)
    eq(__LOC__, Local.le(7n, 2n), false)
    eq(__LOC__, Local.gt(7n, 2n), true)
    eq(__LOC__, Local.ge(7n, 2n), true)
    eq(__LOC__, Local.seq(7n, 2n), false)
    eq(__LOC__, Local.cmp(7n, 2n), 1)
    eq(__LOC__, Local.mn(7n, 2n), 2n)
    eq(__LOC__, Local.mx(7n, 2n), 7n)
    eq(__LOC__, Local.neg(7n), -7n)
    eq(__LOC__, Local.plus(7n), 7n)
    eq(__LOC__, Local.not_(7n), -8n)
  })

  test("int, local module", () => {
    module Local = {
      type t = int
      let add = (x: t, y: t) => x + y
      let sub = (x: t, y: t) => x - y
      let mul = (x: t, y: t) => x * y
      let div = (x: t, y: t) => x / y
      let rem = (x: t, y: t) => x % y
      let pow = (x: t, y: t) => x ** y
      let and_ = (x: t, y: t) => x &&& y
      let or_ = (x: t, y: t) => x ||| y
      let xor = (x: t, y: t) => x ^^^ y
      let shl = (x: t, y: t) => x << y
      let shr = (x: t, y: t) => x >> y
      let ushr = (x: t, y: t) => x >>> y
      let eq = (x: t, y: t) => x == y
      let ne = (x: t, y: t) => x != y
      let lt = (x: t, y: t) => x < y
      let le = (x: t, y: t) => x <= y
      let gt = (x: t, y: t) => x > y
      let ge = (x: t, y: t) => x >= y
      let seq = (x: t, y: t) => x === y
      let cmp = (x: t, y: t) => compare(x, y)
      let mn = (x: t, y: t) => min(x, y)
      let mx = (x: t, y: t) => max(x, y)
      let neg = (x: t) => -x
      let plus = (x: t) => +x
      let not_ = (x: t) => ~~~x
    }
    eq(__LOC__, Local.add(7, 2), 9)
    eq(__LOC__, Local.sub(7, 2), 5)
    eq(__LOC__, Local.mul(7, 2), 14)
    eq(__LOC__, Local.div(7, 2), 3)
    eq(__LOC__, Local.rem(7, 2), 1)
    eq(__LOC__, Local.pow(7, 2), 49)
    eq(__LOC__, Local.and_(7, 2), 2)
    eq(__LOC__, Local.or_(7, 2), 7)
    eq(__LOC__, Local.xor(7, 2), 5)
    eq(__LOC__, Local.shl(7, 2), 28)
    eq(__LOC__, Local.shr(7, 2), 1)
    eq(__LOC__, Local.ushr(7, 2), 1)
    eq(__LOC__, Local.eq(7, 2), false)
    eq(__LOC__, Local.ne(7, 2), true)
    eq(__LOC__, Local.lt(7, 2), false)
    eq(__LOC__, Local.le(7, 2), false)
    eq(__LOC__, Local.gt(7, 2), true)
    eq(__LOC__, Local.ge(7, 2), true)
    eq(__LOC__, Local.seq(7, 2), false)
    eq(__LOC__, Local.cmp(7, 2), 1)
    eq(__LOC__, Local.mn(7, 2), 2)
    eq(__LOC__, Local.mx(7, 2), 7)
    eq(__LOC__, Local.neg(7), -7)
    eq(__LOC__, Local.plus(7), 7)
    eq(__LOC__, Local.not_(7), -8)
  })

  test("bool, local module", () => {
    module Local = {
      type t = bool
      let eq = (x: t, y: t) => x == y
      let ne = (x: t, y: t) => x != y
      let lt = (x: t, y: t) => x < y
      let le = (x: t, y: t) => x <= y
      let gt = (x: t, y: t) => x > y
      let ge = (x: t, y: t) => x >= y
      let seq = (x: t, y: t) => x === y
      let cmp = (x: t, y: t) => compare(x, y)
      let mn = (x: t, y: t) => min(x, y)
      let mx = (x: t, y: t) => max(x, y)
    }
    eq(__LOC__, Local.eq(true, false), false)
    eq(__LOC__, Local.ne(true, false), true)
    eq(__LOC__, Local.lt(true, false), false)
    eq(__LOC__, Local.le(true, false), false)
    eq(__LOC__, Local.gt(true, false), true)
    eq(__LOC__, Local.ge(true, false), true)
    eq(__LOC__, Local.seq(true, false), false)
    eq(__LOC__, Local.cmp(true, false), 1)
    eq(__LOC__, Local.mn(true, false), false)
    eq(__LOC__, Local.mx(true, false), true)
  })

  test("float, functor parameter", () => {
    eq(__LOC__, FloatApplied.add(7.5, 2.0), 9.5)
    eq(__LOC__, FloatApplied.sub(7.5, 2.0), 5.5)
    eq(__LOC__, FloatApplied.mul(7.5, 2.0), 15.0)
    eq(__LOC__, FloatApplied.div(7.5, 2.0), 3.75)
    eq(__LOC__, FloatApplied.rem(7.5, 2.0), 1.5)
    eq(__LOC__, FloatApplied.pow(7.5, 2.0), 56.25)
    eq(__LOC__, FloatApplied.eq(7.5, 2.0), false)
    eq(__LOC__, FloatApplied.ne(7.5, 2.0), true)
    eq(__LOC__, FloatApplied.lt(7.5, 2.0), false)
    eq(__LOC__, FloatApplied.le(7.5, 2.0), false)
    eq(__LOC__, FloatApplied.gt(7.5, 2.0), true)
    eq(__LOC__, FloatApplied.ge(7.5, 2.0), true)
    eq(__LOC__, FloatApplied.seq(7.5, 2.0), false)
    eq(__LOC__, FloatApplied.cmp(7.5, 2.0), 1)
    eq(__LOC__, FloatApplied.mn(7.5, 2.0), 2.0)
    eq(__LOC__, FloatApplied.mx(7.5, 2.0), 7.5)
    eq(__LOC__, FloatApplied.neg(7.5), -7.5)
    eq(__LOC__, FloatApplied.plus(7.5), 7.5)
  })

  test("string, functor parameter", () => {
    eq(__LOC__, StringApplied.add("b", "a"), "ba")
    eq(__LOC__, StringApplied.eq("b", "a"), false)
    eq(__LOC__, StringApplied.ne("b", "a"), true)
    eq(__LOC__, StringApplied.lt("b", "a"), false)
    eq(__LOC__, StringApplied.le("b", "a"), false)
    eq(__LOC__, StringApplied.gt("b", "a"), true)
    eq(__LOC__, StringApplied.ge("b", "a"), true)
    eq(__LOC__, StringApplied.seq("b", "a"), false)
    eq(__LOC__, StringApplied.cmp("b", "a"), 1)
    eq(__LOC__, StringApplied.mn("b", "a"), "a")
    eq(__LOC__, StringApplied.mx("b", "a"), "b")
  })

  test("bigint, functor parameter", () => {
    eq(__LOC__, BigintApplied.add(7n, 2n), 9n)
    eq(__LOC__, BigintApplied.sub(7n, 2n), 5n)
    eq(__LOC__, BigintApplied.mul(7n, 2n), 14n)
    eq(__LOC__, BigintApplied.div(7n, 2n), 3n)
    eq(__LOC__, BigintApplied.rem(7n, 2n), 1n)
    eq(__LOC__, BigintApplied.pow(7n, 2n), 49n)
    eq(__LOC__, BigintApplied.and_(7n, 2n), 2n)
    eq(__LOC__, BigintApplied.or_(7n, 2n), 7n)
    eq(__LOC__, BigintApplied.xor(7n, 2n), 5n)
    eq(__LOC__, BigintApplied.shl(7n, 2n), 28n)
    eq(__LOC__, BigintApplied.shr(7n, 2n), 1n)
    eq(__LOC__, BigintApplied.eq(7n, 2n), false)
    eq(__LOC__, BigintApplied.ne(7n, 2n), true)
    eq(__LOC__, BigintApplied.lt(7n, 2n), false)
    eq(__LOC__, BigintApplied.le(7n, 2n), false)
    eq(__LOC__, BigintApplied.gt(7n, 2n), true)
    eq(__LOC__, BigintApplied.ge(7n, 2n), true)
    eq(__LOC__, BigintApplied.seq(7n, 2n), false)
    eq(__LOC__, BigintApplied.cmp(7n, 2n), 1)
    eq(__LOC__, BigintApplied.mn(7n, 2n), 2n)
    eq(__LOC__, BigintApplied.mx(7n, 2n), 7n)
    eq(__LOC__, BigintApplied.neg(7n), -7n)
    eq(__LOC__, BigintApplied.plus(7n), 7n)
    eq(__LOC__, BigintApplied.not_(7n), -8n)
  })

  test("int, functor parameter", () => {
    eq(__LOC__, IntApplied.add(7, 2), 9)
    eq(__LOC__, IntApplied.sub(7, 2), 5)
    eq(__LOC__, IntApplied.mul(7, 2), 14)
    eq(__LOC__, IntApplied.div(7, 2), 3)
    eq(__LOC__, IntApplied.rem(7, 2), 1)
    eq(__LOC__, IntApplied.pow(7, 2), 49)
    eq(__LOC__, IntApplied.and_(7, 2), 2)
    eq(__LOC__, IntApplied.or_(7, 2), 7)
    eq(__LOC__, IntApplied.xor(7, 2), 5)
    eq(__LOC__, IntApplied.shl(7, 2), 28)
    eq(__LOC__, IntApplied.shr(7, 2), 1)
    eq(__LOC__, IntApplied.ushr(7, 2), 1)
    eq(__LOC__, IntApplied.eq(7, 2), false)
    eq(__LOC__, IntApplied.ne(7, 2), true)
    eq(__LOC__, IntApplied.lt(7, 2), false)
    eq(__LOC__, IntApplied.le(7, 2), false)
    eq(__LOC__, IntApplied.gt(7, 2), true)
    eq(__LOC__, IntApplied.ge(7, 2), true)
    eq(__LOC__, IntApplied.seq(7, 2), false)
    eq(__LOC__, IntApplied.cmp(7, 2), 1)
    eq(__LOC__, IntApplied.mn(7, 2), 2)
    eq(__LOC__, IntApplied.mx(7, 2), 7)
    eq(__LOC__, IntApplied.neg(7), -7)
    eq(__LOC__, IntApplied.plus(7), 7)
    eq(__LOC__, IntApplied.not_(7), -8)
  })

  test("bool, functor parameter", () => {
    eq(__LOC__, BoolApplied.eq(true, false), false)
    eq(__LOC__, BoolApplied.ne(true, false), true)
    eq(__LOC__, BoolApplied.lt(true, false), false)
    eq(__LOC__, BoolApplied.le(true, false), false)
    eq(__LOC__, BoolApplied.gt(true, false), true)
    eq(__LOC__, BoolApplied.ge(true, false), true)
    eq(__LOC__, BoolApplied.seq(true, false), false)
    eq(__LOC__, BoolApplied.cmp(true, false), 1)
    eq(__LOC__, BoolApplied.mn(true, false), false)
    eq(__LOC__, BoolApplied.mx(true, false), true)
  })

  test("float, private", () => {
    eq(__LOC__, FloatPrivateUse.eq(FloatPrivate.make(7.5), FloatPrivate.make(2.0)), false)
    eq(__LOC__, FloatPrivateUse.ne(FloatPrivate.make(7.5), FloatPrivate.make(2.0)), true)
    eq(__LOC__, FloatPrivateUse.lt(FloatPrivate.make(7.5), FloatPrivate.make(2.0)), false)
    eq(__LOC__, FloatPrivateUse.le(FloatPrivate.make(7.5), FloatPrivate.make(2.0)), false)
    eq(__LOC__, FloatPrivateUse.gt(FloatPrivate.make(7.5), FloatPrivate.make(2.0)), true)
    eq(__LOC__, FloatPrivateUse.ge(FloatPrivate.make(7.5), FloatPrivate.make(2.0)), true)
    eq(__LOC__, FloatPrivateUse.seq(FloatPrivate.make(7.5), FloatPrivate.make(2.0)), false)
    eq(__LOC__, FloatPrivateUse.cmp(FloatPrivate.make(7.5), FloatPrivate.make(2.0)), 1)
    eq(
      __LOC__,
      FloatPrivateUse.mn(FloatPrivate.make(7.5), FloatPrivate.make(2.0)),
      FloatPrivate.make(2.0),
    )
    eq(
      __LOC__,
      FloatPrivateUse.mx(FloatPrivate.make(7.5), FloatPrivate.make(2.0)),
      FloatPrivate.make(7.5),
    )
  })

  test("string, private", () => {
    eq(__LOC__, StringPrivateUse.eq(StringPrivate.make("b"), StringPrivate.make("a")), false)
    eq(__LOC__, StringPrivateUse.ne(StringPrivate.make("b"), StringPrivate.make("a")), true)
    eq(__LOC__, StringPrivateUse.lt(StringPrivate.make("b"), StringPrivate.make("a")), false)
    eq(__LOC__, StringPrivateUse.le(StringPrivate.make("b"), StringPrivate.make("a")), false)
    eq(__LOC__, StringPrivateUse.gt(StringPrivate.make("b"), StringPrivate.make("a")), true)
    eq(__LOC__, StringPrivateUse.ge(StringPrivate.make("b"), StringPrivate.make("a")), true)
    eq(__LOC__, StringPrivateUse.seq(StringPrivate.make("b"), StringPrivate.make("a")), false)
    eq(__LOC__, StringPrivateUse.cmp(StringPrivate.make("b"), StringPrivate.make("a")), 1)
    eq(
      __LOC__,
      StringPrivateUse.mn(StringPrivate.make("b"), StringPrivate.make("a")),
      StringPrivate.make("a"),
    )
    eq(
      __LOC__,
      StringPrivateUse.mx(StringPrivate.make("b"), StringPrivate.make("a")),
      StringPrivate.make("b"),
    )
  })

  test("bigint, private", () => {
    eq(__LOC__, BigintPrivateUse.eq(BigintPrivate.make(7n), BigintPrivate.make(2n)), false)
    eq(__LOC__, BigintPrivateUse.ne(BigintPrivate.make(7n), BigintPrivate.make(2n)), true)
    eq(__LOC__, BigintPrivateUse.lt(BigintPrivate.make(7n), BigintPrivate.make(2n)), false)
    eq(__LOC__, BigintPrivateUse.le(BigintPrivate.make(7n), BigintPrivate.make(2n)), false)
    eq(__LOC__, BigintPrivateUse.gt(BigintPrivate.make(7n), BigintPrivate.make(2n)), true)
    eq(__LOC__, BigintPrivateUse.ge(BigintPrivate.make(7n), BigintPrivate.make(2n)), true)
    eq(__LOC__, BigintPrivateUse.seq(BigintPrivate.make(7n), BigintPrivate.make(2n)), false)
    eq(__LOC__, BigintPrivateUse.cmp(BigintPrivate.make(7n), BigintPrivate.make(2n)), 1)
    eq(
      __LOC__,
      BigintPrivateUse.mn(BigintPrivate.make(7n), BigintPrivate.make(2n)),
      BigintPrivate.make(2n),
    )
    eq(
      __LOC__,
      BigintPrivateUse.mx(BigintPrivate.make(7n), BigintPrivate.make(2n)),
      BigintPrivate.make(7n),
    )
  })

  test("int, private", () => {
    eq(__LOC__, IntPrivateUse.eq(IntPrivate.make(7), IntPrivate.make(2)), false)
    eq(__LOC__, IntPrivateUse.ne(IntPrivate.make(7), IntPrivate.make(2)), true)
    eq(__LOC__, IntPrivateUse.lt(IntPrivate.make(7), IntPrivate.make(2)), false)
    eq(__LOC__, IntPrivateUse.le(IntPrivate.make(7), IntPrivate.make(2)), false)
    eq(__LOC__, IntPrivateUse.gt(IntPrivate.make(7), IntPrivate.make(2)), true)
    eq(__LOC__, IntPrivateUse.ge(IntPrivate.make(7), IntPrivate.make(2)), true)
    eq(__LOC__, IntPrivateUse.seq(IntPrivate.make(7), IntPrivate.make(2)), false)
    eq(__LOC__, IntPrivateUse.cmp(IntPrivate.make(7), IntPrivate.make(2)), 1)
    eq(__LOC__, IntPrivateUse.mn(IntPrivate.make(7), IntPrivate.make(2)), IntPrivate.make(2))
    eq(__LOC__, IntPrivateUse.mx(IntPrivate.make(7), IntPrivate.make(2)), IntPrivate.make(7))
  })

  test("bool, private", () => {
    eq(__LOC__, BoolPrivateUse.eq(BoolPrivate.make(true), BoolPrivate.make(false)), false)
    eq(__LOC__, BoolPrivateUse.ne(BoolPrivate.make(true), BoolPrivate.make(false)), true)
    eq(__LOC__, BoolPrivateUse.lt(BoolPrivate.make(true), BoolPrivate.make(false)), false)
    eq(__LOC__, BoolPrivateUse.le(BoolPrivate.make(true), BoolPrivate.make(false)), false)
    eq(__LOC__, BoolPrivateUse.gt(BoolPrivate.make(true), BoolPrivate.make(false)), true)
    eq(__LOC__, BoolPrivateUse.ge(BoolPrivate.make(true), BoolPrivate.make(false)), true)
    eq(__LOC__, BoolPrivateUse.seq(BoolPrivate.make(true), BoolPrivate.make(false)), false)
    eq(__LOC__, BoolPrivateUse.cmp(BoolPrivate.make(true), BoolPrivate.make(false)), 1)
    eq(
      __LOC__,
      BoolPrivateUse.mn(BoolPrivate.make(true), BoolPrivate.make(false)),
      BoolPrivate.make(false),
    )
    eq(
      __LOC__,
      BoolPrivateUse.mx(BoolPrivate.make(true), BoolPrivate.make(false)),
      BoolPrivate.make(true),
    )
  })
})
