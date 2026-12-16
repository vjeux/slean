import Lean
/-!
spec 002 FR7: ToLCNF's edge paths against the original: `checkComputable`'s two named errors (a
noncomputable dependency, an axiom), and `visitProj` on a runtime builtin structure (`String`),
which becomes its projection function's application.
-/
open Lean

noncomputable def ncNat : Nat := Classical.choice ⟨0⟩
def usesNc : Nat := ncNat + 1

axiom axNat : Nat
def usesAx : Nat := axNat

-- a definition whose body holds a raw `Expr.proj` of the builtin `String`
run_meta do
  let ty := mkForall `s .default (mkConst ``String) (mkConst ``ByteArray)
  let val := mkLambda `s .default (mkConst ``String) (.proj ``String 0 (.bvar 0))
  let d : DefinitionVal := { name := `strProj, levelParams := [], type := ty, value := val, hints := .opaque, safety := .safe }
  addAndCompile (.defnDecl d)
#eval strProj "abc"

-- in a `noncomputable section`, the dependency error makes the definition noncomputable silently
noncomputable def ncA : Nat := Classical.choice ⟨0⟩
noncomputable section
def usesA : Nat := ncA + 1
def usesA2 (n : Nat) : Nat := n + ncA
end
#print axioms usesA
example : usesA = ncA + 1 := rfl
