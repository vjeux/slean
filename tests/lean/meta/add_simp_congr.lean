import Lean
open Lean Meta

/-! addSimpCongrTheorem against Lean: a congruence theorem added to the `congr` set (visible in
the extension's lemmas for its function), and an invalid one rejected. -/

def foo (n : Nat) (_h : n > 0) : Nat := n
theorem foo_congr (a b : Nat) (h : a = b) (ha : a > 0) : foo a ha = foo b (h ▸ ha) := by subst h; rfl
theorem my_not_congr (a : Nat) : a + 0 = a := rfl

#eval show MetaM Unit from do
  addSimpCongrTheorem ``foo_congr .global 1000
  let thms ← getSimpCongrTheorems
  IO.println s!"foo lemmas: {(thms.get ``foo).length}"
  try
    addSimpCongrTheorem ``my_not_congr .global 1000
  catch e => IO.println s!"error: {← e.toMessageData.toString}"
