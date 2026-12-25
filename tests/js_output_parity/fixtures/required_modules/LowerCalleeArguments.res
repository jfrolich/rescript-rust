// The arguments of a call are compiled before the arity of its callee is asked
// for, so the import in one is the first to name the module.
@val external see: ('a, 'b) => 'c = "console.log"
let load = () => {
  Effects.Sub.make(see(import(Effects.other), 2))->ignore
  1
}
