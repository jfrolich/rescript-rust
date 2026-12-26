// The types that only a constraint of the package names: Shapes.Base.base and,
// through the alias, Shapes.Thin.Again.base.
@val external make: int => Shapes.Base.s<'a> = "make"
@val external thin: int => Shapes.Thin.t<'a> = "thin"
@val external again: int => Shapes.Thin.Again.s<'a> = "again"
