type r = {
  /** The name. */
  name: string,
  @live size: int,
}

type v =
  | /** Nothing. */ Empty
  | @live Full(int)
