type valid = Tags.n<[#A(Tags.t)]>
type open_<'b> = {f: Tags.n<'b>}

type wrong = Tags.n<[#A(Tags.other)]>
