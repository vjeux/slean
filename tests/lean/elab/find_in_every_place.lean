/-! spec 023 FR9: Lean looks for `sorry` at every place of a definition's value (`Expr.find?`). Each of these has it at
one kind of place alone, and Lean warns of each; the last two have none, and share what they have. -/

def appFunction : Nat := (sorry : Nat → Nat) 0
def appArgument : Nat := Nat.succ sorry
def lambdaType : Nat := (fun (_ : Fin sorry → True) => 0) (fun _ => trivial)
def lambdaBody : Nat → Nat := fun _ => sorry
def forallType : Prop := Fin sorry → True
def forallBody : Prop := ∀ n : Nat, n = sorry
def letType : Nat := let _x : Fin (sorry + 1) → True := fun _ => trivial; 0
def letValue : Nat := let x : Nat := sorry; x + 1
def letBody : Nat := let x : Nat := 1; x + sorry
def haveValue : Nat := have x : Nat := sorry; x + 1
def underProjection : Nat → Nat := fun n => match (sorry : Nat × Nat) with | (a, _) => a + n
def underAnnotation : Nat := no_implicit_lambda% (sorry : Nat)

-- a proof's and a type's
theorem ofProof : 1 + 1 = 2 := by exact sorry
def ofType (n : Fin sorry) : Nat := n.val

-- none, with subterms that are there more than once
def shared : Nat := let x := (1, 2); x.1 + x.2 + x.1 + x.2
def sharedDeeply : Nat := (fun f : Nat → Nat => f (f (f (f 0)))) (fun n => n + n)

#print axioms shared
#print axioms sharedDeeply
#print axioms underProjection
