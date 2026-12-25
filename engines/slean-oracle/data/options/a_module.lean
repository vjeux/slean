module
import Lean
public import Lean.Meta.Basic
/-!
`cargo xtask oracle options` (spec 040 FR127) asks this file with every value of every option. A module: what is public, exposed, and there
at compile time alone.
-/
public section
/-- A *doc* with `code` and {lean}`1`. -/
def shown (n : Nat) : Nat := n + 1
@[expose] def exposed (n : Nat) : Nat := n + 2
@[no_expose] def notExposed : Nat := 3
private def mine : Nat := 4
@[expose] private def exposedPrivate : Nat := 5
@[expose] def usesPrivate : Nat := mine
theorem aboutMine : mine = 4 := rfl
public def twicePublic : Nat := 6
@[expose] theorem exposedTheorem : 1 = 1 := rfl
instance inst : Inhabited (Fin 3) := ⟨⟨1, by decide⟩⟩
def T := Nat
instance : Inhabited T := inferInstanceAs (Inhabited Nat)
structure Pub where
  private field : Nat
  other : Nat := by exact 1
#check Pub.field
#check (⟨1, 2⟩ : Pub)
def abbrevProof : Fin 5 := ⟨3, by omega⟩
#print abbrevProof
meta def atCompileTime : Nat := 7
def usesMeta : Nat := atCompileTime
meta def usesPlain : Nat := shown 1
#eval usesPlain
#eval shown 1
macro "seven" : term => `(7)
meta section
def inMeta : Nat := shown 2
#eval inMeta
end
end
section
def hiddenOne : Nat := 1
#check hiddenOne
example : shown 1 = 2 := rfl
example : shown 1 = 2 := by unfold shown; rfl
example : exposed 1 = 3 := rfl
@[simp] theorem simpHidden : hiddenOne = 1 := rfl
example : hiddenOne + 1 = 2 := by simp
#print axioms simpHidden
end
