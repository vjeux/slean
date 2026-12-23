/-!
spec 023 FR114: an operator tree's info. `Op.toTree` keeps with each leaf the info trees recorded
since the leaf before it, the `CompletionInfo.id` of each operator resolved on the way (`resolveId?`)
among them: they come right before the next leaf's node, inside the innermost operator around it. A
head identifier's own node has `Syntax.identComponents`' identifier (no macro scopes: `Prod`), its
completion the one elaborated (`Prod✝`). `let _`'s binder is a fresh identifier (`mkFreshIdent`).
-/
axiom a : Nat
axiom b : Nat
axiom p : Prop

#info_trees in
#check a + b = b
#info_trees in
#check a * b + a = b
#info_trees in
#check a + a * b < b
#info_trees in
#check (a + b) * (b + a)
#info_trees in
#check p ∧ a + b = b
#info_trees in
#check let _ := a + b; b + a
