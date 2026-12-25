// The codecs of a record and a variant, used and unused.
@spice type usedRecord = {a: int}
@spice type unusedRecord = {b: int}
@spice type usedVariant = One | Two(int)
@spice type unusedVariant = Three | Four(string)

// `@spice.decode` generates only the decoder.
@spice.decode type decodeOnly = {c: string}

// `_encode` and `_encodeJson` are one declaration: using either keeps both.
@spice type encodeJsonOnly = {d: bool}

// A codec only an unused codec uses is unused.
@spice type inner = {e: int}
@spice type outer = {inner: inner}

@spice type rec tree = Leaf | Node(array<tree>)
@spice type rec left = Left(option<right>)
@spice and right = Right(option<left>)

@spice type param<'a> = {value: 'a}

// The record of an inline record constructor has no codecs of its own.
@spice type inlineRecord = Inline({f: int})

module Local: {
  @spice type t = {g: int}
} = {
  @spice type t = {g: int}
}
