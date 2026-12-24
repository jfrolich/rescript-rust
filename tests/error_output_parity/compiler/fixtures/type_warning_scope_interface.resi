@deprecated("t") type old = int
@warning("-3") let g: @warning("+3") old => old
@warning("-3") external f: @warning("+3") old => old = "%identity"
