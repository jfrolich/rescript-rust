// Handlers of static catches: a guard that fails and an or-pattern jump to the
// branch they share, which is dispatched with a switch of its own.
open Shapes
let multiReturn = (x, y) => switch (x, y) {
  | (Leaf(1), Leaf(2)) =>
    use(1)
    num(1)
  | (Leaf(n), _) | (_, Leaf(n)) if n > num(9) =>
    use(n)
    num(2)
  | (Empty, Pair(m)) | (Pair(m), Empty) =>
    use(m)
    num(3)
  | (Tree(m), Tree(_)) | (Pair(m), Pair(_)) =>
    use(m)
    num(3)
  | _ =>
    use(5)
    num(4)
  }
let singleReturn = (x, y) => switch (x, y) {
  | (Leaf(1), Leaf(2)) => {use(1); num(1)}
  | _ => {use(5); num(4)}
  }
let multiIntReturn = (x, y) => switch (x, y) {
  | (1, 2) => {use(1); num(1)}
  | _ => {use(5); num(4)}
  }
let multiBinding = (x, y) => {
 let r = switch (x, y) {
  | (Leaf(1), Leaf(2)) =>
    use(1)
    num(1)
  | (Leaf(n), _) | (_, Leaf(n)) if n > num(9) =>
    use(n)
    num(2)
  | (Empty, Pair(m)) | (Pair(m), Empty) =>
    use(m)
    num(3)
  | (Tree(m), Tree(_)) | (Pair(m), Pair(_)) =>
    use(m)
    num(3)
  | _ =>
    use(5)
    num(4)
  }
 use(r)
 use(r)
 num(r)}
let singleBinding = (x, y) => {
 let r = switch (x, y) {
  | (Leaf(1), Leaf(2)) => {use(1); num(1)}
  | _ => {use(5); num(4)}
  }
 use(r)
 use(r)
 num(r)}
let multiIntBinding = (x, y) => {
 let r = switch (x, y) {
  | (1, 2) => {use(1); num(1)}
  | _ => {use(5); num(4)}
  }
 use(r)
 use(r)
 num(r)}
let multiValue = (x, y) => num(num(0) + switch (x, y) {
  | (Leaf(1), Leaf(2)) =>
    use(1)
    num(1)
  | (Leaf(n), _) | (_, Leaf(n)) if n > num(9) =>
    use(n)
    num(2)
  | (Empty, Pair(m)) | (Pair(m), Empty) =>
    use(m)
    num(3)
  | (Tree(m), Tree(_)) | (Pair(m), Pair(_)) =>
    use(m)
    num(3)
  | _ =>
    use(5)
    num(4)
  })
let singleValue = (x, y) => num(num(0) + switch (x, y) {
  | (Leaf(1), Leaf(2)) => {use(1); num(1)}
  | _ => {use(5); num(4)}
  })
let multiIntValue = (x, y) => num(num(0) + switch (x, y) {
  | (1, 2) => {use(1); num(1)}
  | _ => {use(5); num(4)}
  })
let multiEffect = (x, y) => {
 let _ = switch (x, y) {
  | (Leaf(1), Leaf(2)) =>
    use(1)
    num(1)
  | (Leaf(n), _) | (_, Leaf(n)) if n > num(9) =>
    use(n)
    num(2)
  | (Empty, Pair(m)) | (Pair(m), Empty) =>
    use(m)
    num(3)
  | (Tree(m), Tree(_)) | (Pair(m), Pair(_)) =>
    use(m)
    num(3)
  | _ =>
    use(5)
    num(4)
  }
 use(0)
 num(0)}
let singleEffect = (x, y) => {
 let _ = switch (x, y) {
  | (Leaf(1), Leaf(2)) => {use(1); num(1)}
  | _ => {use(5); num(4)}
  }
 use(0)
 num(0)}
let multiIntEffect = (x, y) => {
 let _ = switch (x, y) {
  | (1, 2) => {use(1); num(1)}
  | _ => {use(5); num(4)}
  }
 use(0)
 num(0)}
let multiTry = (x, y) => try { switch (x, y) {
  | (Leaf(1), Leaf(2)) =>
    use(1)
    num(1)
  | (Leaf(n), _) | (_, Leaf(n)) if n > num(9) =>
    use(n)
    num(2)
  | (Empty, Pair(m)) | (Pair(m), Empty) =>
    use(m)
    num(3)
  | (Tree(m), Tree(_)) | (Pair(m), Pair(_)) =>
    use(m)
    num(3)
  | _ =>
    use(5)
    num(4)
  } } catch { | _ => 3 }
let singleTry = (x, y) => try { switch (x, y) {
  | (Leaf(1), Leaf(2)) => {use(1); num(1)}
  | _ => {use(5); num(4)}
  } } catch { | _ => 3 }
let multiIntTry = (x, y) => try { switch (x, y) {
  | (1, 2) => {use(1); num(1)}
  | _ => {use(5); num(4)}
  } } catch { | _ => 3 }
let rec multiLoop = (x, y) => { switch (x, y) {
  | (Leaf(1), Leaf(2)) =>
    use(1)
    num(1)
  | (Leaf(n), _) | (_, Leaf(n)) if n > num(9) =>
    use(n)
    num(2)
  | (Empty, Pair(m)) | (Pair(m), Empty) =>
    use(m)
    num(3)
  | (Tree(m), Tree(_)) | (Pair(m), Pair(_)) =>
    use(m)
    num(3)
  | _ =>
    use(5)
    multiLoop(y, x)
  } }
let rec singleLoop = (x, y) => { switch (x, y) {
  | (Leaf(1), Leaf(2)) => {use(1); num(1)}
  | _ => {use(5); singleLoop(y, x)}
  } }
let rec multiIntLoop = (x, y) => { switch (x, y) {
  | (1, 2) => {use(1); num(1)}
  | _ => {use(5); multiIntLoop(y, x)}
  } }
