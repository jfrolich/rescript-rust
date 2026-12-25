// Every value here is a root: what it uses is live.
@@live

let usedRecord = Codecs.usedRecord_decode(JSON.Null)
let usedVariant = Codecs.usedVariant_encode(Codecs.One)
let decodeOnly = Codecs.decodeOnly_decode(JSON.Null)
let encodeJsonOnly = Codecs.encodeJsonOnly_encodeJson({d: true})
let outer = Codecs.outer_decode(JSON.Null)
let tree = Codecs.tree_encode(Codecs.Leaf)
let left = Codecs.left_decode(JSON.Null)
let param = Codecs.param_encode(Spice.intToJson)
let local = Codecs.Local.t_decode(JSON.Null)
let exported = WithInterface.exported_decode(JSON.Null)
let hidden = WithInterface.hidden.j
