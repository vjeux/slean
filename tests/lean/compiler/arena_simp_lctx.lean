/-!
spec 023 FR86: a local function whose body the simplifier changes inside (here a binder renamed by
`Decl.simp?`'s `binderRenaming`) has its local-context entry written again, as Lean's
`FunDecl.update` writes it: LCNF's checker (`compiler.check`) finds the declaration in the local
context equal to the code's, and the instance compiles. Positive control: with the entry left as
the function was decoded, the checker reports "LCNF local function declaration mismatch".
-/

set_option compiler.check true

structure MyNat where
  n : Nat

instance : Repr MyNat where
  reprPrec n _ := Nat.repr n.n

def f (xs : List MyNat) : List String :=
  xs.map fun x => reprPrec x 0 |>.pretty

#eval f [⟨1⟩, ⟨22⟩]
