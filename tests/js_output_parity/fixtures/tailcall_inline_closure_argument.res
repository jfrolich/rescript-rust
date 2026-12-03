// A once-used local function called in tail position is inlined, and its
// arguments are bound as they are: the once-used helper that the closure
// argument calls stays a separate function.
type item = {id: string, title?: string}

let make = (items: array<item>, itemID, typed) => {
  let save = async (items: array<item>) => items->Array.length

  let update = (itemID, change) =>
    save(items->Array.map(item => item.id == itemID ? change(item) : item))->ignore

  let retitled = (item: item, title) =>
    switch title->String.trim {
    | "" => {...item, title: ?None}
    | title => {...item, title}
    }

  () => update(itemID, item => retitled(item, typed))
}

