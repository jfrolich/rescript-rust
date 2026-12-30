- An incremental build compiles a module again when a variant it spreads
  (`type t = | ...Base.kind | C`) changes in another module. Before, the module
  kept its old JavaScript when it also used another type of that module.
