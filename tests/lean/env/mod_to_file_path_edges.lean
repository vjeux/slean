import Lean.Util.Path
open Lean

/-!
spec 001 FR1 (same messages): `modToFilePath`'s path building, which start-up runs for every
imported module (slean builds each path in one string): the root and empty bases, a base ending in
a separator, absolute, dotted, empty and `..` components, empty and dotted extensions, and the
anonymous module.
-/

#eval modToFilePath "/" `A "olean"
#eval modToFilePath "" `A.B "olean"
#eval modToFilePath "base" (.str (.str .anonymous "A") "/abs") "olean"
#eval modToFilePath "base" (.str (.str (.str .anonymous "A") "/abs") "C") "olean"
#eval modToFilePath "base" `A.B ""
#eval modToFilePath "base" (.str .anonymous "a.b") "olean.server"
#eval modToFilePath "base/" `A "ir"
#eval modToFilePath "." `A.B.C "olean"
#eval modToFilePath "base" .anonymous "olean"
#eval modToFilePath "/" .anonymous "olean"
#eval modToFilePath "base" (.str .anonymous "..") "olean"
#eval modToFilePath "base" (.str .anonymous "") "olean"
#eval modToFilePath "base" (.str (.str .anonymous "A") "") "olean"
#eval modToFilePath "base" (.str .anonymous ".hidden") "olean"
#eval modToFilePath "a/b" `Init.Data.List.Basic "ilean"
