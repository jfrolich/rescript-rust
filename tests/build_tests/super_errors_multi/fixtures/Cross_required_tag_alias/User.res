type valid = Tags.n<int, [#A | #B(int)]>

type missing = Tags.n<int, [#B(int)]>
