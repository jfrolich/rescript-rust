// A JavaScript global that changes between the two reads.
%%raw(`globalThis.exportChainCur = 1`)
@val external cur: int = "exportChainCur"
let bump: unit => unit = %raw(`() => { globalThis.exportChainCur += 1 }`)
module M = {
  let cur = cur
}
bump()
let cur = cur
