@val external w: 'a => unit = "w"
@val external p: int => bool = "p"
@val external e: int => int = "e"
@unboxed type un = N(int) | S(string) | O({k: int}) | B(bool) | A(array<int>) | @as(null) Nu | @as(undefined) Un
@unboxed type sm = Str(string) | Num(int) | @as("x") X | @as("y") Y | @as(7) Seven | @as(true) T
type vr = P | Q | V(int) | W(int, int) | @as("z") Z
let t2 = (f: int => sm) => {
  let tmp = e(1); w(tmp); switch f(1) {
    | Str(_) | Num(_) | Str("q") => w(3)
    | _ => w(try e(1) catch { | _ => 2 })
  }
}
