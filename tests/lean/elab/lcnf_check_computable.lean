/-!
spec 002 FR16: ToLCNF's checkComputable through the compiler: a definition that uses a
noncomputable one and one that uses an axiom are reported with Lean's messages, while
`Quot.mk`/`Quot.lift` and ordinary computable definitions compile and run.
-/

noncomputable def nc : Nat := Classical.choice ⟨0⟩

def usesNc : Nat := nc + 1

axiom ax : Nat

def usesAx : Nat := ax

def fine : Nat := 2 + 3

#eval fine

def usesQuot (q : Quot (fun (a b : Nat) => a = b)) : Nat := Quot.lift id (fun _ _ h => h) q

#eval usesQuot (Quot.mk _ 7)
