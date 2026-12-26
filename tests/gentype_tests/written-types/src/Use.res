@genType let written = (_: Declared.writtenprops<int, string>) => Jsx.null
@genType let before = (_: Declared.beforeprops) => Jsx.null
@genType let after = (_: Declared.afterprops) => Jsx.null
@genType let alias = (_: Declared.aliasprops<bool>) => Jsx.null
@genType let hidden = (_: Declined.privateprops) => Jsx.null
@genType let again = (_: Declined.againprops<int, string>) => Jsx.null
@genType let openBefore = (_: Opened.beforeprops) => Jsx.null
@genType let openAfter = (_: Opened.afterprops) => Jsx.null
@genType let named = (_: Declined.namedprops<string>) => Jsx.null
@genType let fixed = (_: Declared.fixedprops<'a>) => Jsx.null
