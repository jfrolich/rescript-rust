type text = int
type beforeprops = {it: text}
open Base
type afterprops = {it: text, deep: Same.deep<text>}
