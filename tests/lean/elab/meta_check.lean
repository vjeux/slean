import Lean
set_option Elab.async false
open Lean Meta

/-!
spec 001 FR1 (same messages), spec 004 FR9: `Meta.check` and `isTypeCorrect`: well-typed terms
pass; an ill-typed application, `let` value, universe arity and projection out of a proposition
each raise their error; `rw` rejects a motive that is not type correct.
-/

def showCheck (e : Expr) : MetaM Unit := do
  try
    check e
    logInfo m!"ok: {e}, isTypeCorrect = {← isTypeCorrect e}"
  catch ex =>
    logInfo m!"error: {ex.toMessageData}, isTypeCorrect = {← isTypeCorrect e}"

#eval showCheck (mkApp (mkConst ``Nat.succ) (mkNatLit 2))
#eval showCheck (mkApp (mkConst ``Nat.succ) (mkConst ``Bool.true))
#eval showCheck (.letE `x (mkConst ``Nat) (mkConst ``Bool.true) (.bvar 0) false)
#eval showCheck (.letE `x (mkConst ``Nat) (mkConst ``Bool.true) (.bvar 0) true)
#eval showCheck (mkConst ``List.nil [Level.zero, Level.zero])
#eval showCheck (.lam `n (mkConst ``Nat) (mkApp2 (mkConst ``Nat.add) (.bvar 0) (.bvar 0)) .default)
#eval showCheck (.forallE `n (mkConst ``Nat) (mkApp3 (mkConst ``Eq [Level.one]) (mkConst ``Nat) (.bvar 0) (.bvar 0)) .default)
#eval show MetaM Unit from do
  withLocalDeclD `h (mkApp2 (mkConst ``And) (mkConst ``True) (mkConst ``True)) fun h => do
    showCheck (.proj ``And 0 h)
  withLocalDeclD `h (mkApp2 (mkConst ``Exists [Level.one]) (mkConst ``Nat) (.lam `n (mkConst ``Nat) (mkConst ``True) .default)) fun h => do
    showCheck (.proj ``Exists 0 h)

example (n : Nat) (v : Fin (n+1)) (h : n = 0) : v.val < n + 1 := by
  rw [h]
