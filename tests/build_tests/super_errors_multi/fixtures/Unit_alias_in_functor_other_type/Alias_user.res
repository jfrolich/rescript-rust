module type Of_m = module type of Alias_holder.M
module X: Of_m = {
  type t = Named(string)
}
