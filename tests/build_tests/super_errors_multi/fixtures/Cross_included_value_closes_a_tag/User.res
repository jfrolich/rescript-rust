let valid = () => Tags.both(#A({Tags.x: 1}))

let wrong = () => Tags.both(#A("a"))
