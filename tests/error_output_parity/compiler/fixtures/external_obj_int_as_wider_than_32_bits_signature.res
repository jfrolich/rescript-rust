module M: {
  @obj external e: (~a: @as(0xffffffff) _, ~b: int) => {..} = ""
} = {
  @obj external e: (~a: @as(-1) _, ~b: int) => {..} = ""
}
