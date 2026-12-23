/-!
spec 023 FR114: `elabAppArgs` runs `whnfForall` on the function's type even after all explicit arguments
are consumed (matching `Lean/Elab/App.lean:247`), so trailing implicit or instance-implicit
parameters behind a `let`/`have` or type alias (such as `Equiv.algebra` in
`Mathlib.Algebra.Algebra.TransferInstance` `Equiv.algEquiv`) are applied identically to Lean.
-/

set_option warn.classDefReducibility false
class MySemiring (α : Type) where z : α
class MyAlg (R α : Type) [MySemiring α] where a : R → α
structure MyAlgEquiv (R α β : Type) [MySemiring α] [MySemiring β] [MyAlg R α] [MyAlg R β] where
  toFun : α → β
def mkSemiring {α β : Type} (f : β → α) [s : MySemiring β] : MySemiring α := ⟨f s.z⟩
abbrev mkAlg (R : Type) {α β : Type} (f : β → α) [MySemiring β] :
    let _ := mkSemiring f
    ∀ [MyAlg R β], MyAlg R α :=
  let _ := mkSemiring f
  ⟨fun r => f (MyAlg.a r)⟩

def myAlgEquiv (R : Type) {α β : Type} (f : β → α) [s : MySemiring β] [MyAlg R β] : by
    let semiring := mkSemiring f
    let algebra := mkAlg R f
    exact MyAlgEquiv R α β := by
  intros
  exact ⟨fun _ => s.z⟩

set_option pp.all true
#print myAlgEquiv
