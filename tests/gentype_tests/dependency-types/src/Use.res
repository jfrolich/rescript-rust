// Types of the project's dependencies, one group a way to declare a package.

@genType let plainFree = (x: Plain.free) => x
@genType let plainV = (x: Plain.v<int>) => x
@genType let plainIn = (x: Plain.In.t) => x
@genType let plainLow = Plain.ofLow
@genType let lower = (x: Lower.t) => x

@genType let spacedFree = (x: Spaced.Shape.free) => x
@genType let spacedV = (x: Spaced.Shape.v<int>) => x
@genType let spacedIn = (x: Spaced.Shape.In.t) => x

@genType let enteredFree = (x: Main.free) => x
@genType let enteredV = (x: Main.v<int>) => x
@genType let enteredIn = (x: Main.In.t) => x

@genType let flatFree = (x: Flat.free) => x
@genType let flatV = (x: Flat.v<int>) => x
@genType let flatIn = (x: Flat.In.t) => x

@genType let mySpacedFree = (x: MySpaced.Shape.free) => x
@genType let mySpacedV = (x: MySpaced.Shape.v<int>) => x
@genType let mySpacedIn = (x: MySpaced.Shape.In.t) => x

// The project has a Shape too, and a module that names one of a dependency.
@genType let own = (x: Shape.own) => x

@genType let aliasFree = (x: Alias.Plain.free) => x
@genType let aliasV = (x: Alias.Plain.v<int>) => x
@genType let aliasIn = (x: Alias.Plain.In.t) => x

@genType.import("./native") external native: Flat.free => int = "native"
@genType let callsNative = x => native(x)
