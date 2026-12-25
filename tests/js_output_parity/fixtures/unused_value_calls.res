// The value of an unused declaration with an effect calls `g`, which is called
// nowhere else, from a callback. `m` is inlined into `h`, so its body is mapped
// twice: the first time the value is passed over, and `g` is inlined into the
// callback only the second time.
@val external ext: (int, int) => int = "ext"
@val external w: int => unit = "w"
@val external c: int => bool = "c"
@val external run: (int => int) => int = "run"

let t = a => {
  let rec h = n => c(n) ? a : m(n - 1)
  and m = b => {
    w(b)
    let g = z => {
      for i in 0 to 3 {
        w(i + z)
      }
      ext(z, z)
    }
    let y = ref(
      run(k => {
        w(k)
        g(k + b)
      }),
    )
    ignore(y)
    h(b - 1)
  }
  ignore(run(h))
  a
}
