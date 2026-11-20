import ConLeche.Cached.ParsedC
#eval [ConLeche.BasisKind.eqK, .natK, .emptyK, .falseK, .quotK].map (fun k => ConLeche.Cached.declCLabel (.basisDecl k))
#eval [0, 9, 99, 100, 999, 1000, 12345].map ConLeche.Cached.msSecs
