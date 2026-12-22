/-!
A hygienic definition with an unused parameter (spec 023 FR69). `Decl.reduceArity` names the
auxiliary declaration `decl.name ++ `_redArg`, and `Name.append` puts `_redArg` before the macro
scopes (`foo._redArg._@.Hyg._hyg.3`), not after them.
-/
macro "mkdef" : command => `(def foo (x y : Nat) : Nat := x + 1)
mkdef
