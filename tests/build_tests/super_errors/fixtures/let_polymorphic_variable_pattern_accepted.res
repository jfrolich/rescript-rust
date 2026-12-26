let one: 'a. int = 1
let two: type a. int = one + 1
let (three): 'a. int = two + 1
let _: 'a. int = three
let five = three + 1
let f = () => {
  let id: type a. a => a = x => x
  (id(five), id(""))
}
