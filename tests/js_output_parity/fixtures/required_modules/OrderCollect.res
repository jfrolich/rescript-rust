// The arity of the function is asked for once its exits are simplified.
@val external log: 'a => unit = "console.log"
%%private(
  let unused = (x, y) =>
    switch (x, y) {
    | (0, _) => Obj.magic(y)
    | (1, _) | (_, 2) => Effects.used
    | _ => Obj.magic(y)
    }
)
let load = () => import(Effects.other)
log("done")
