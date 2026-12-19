import Lean
set_option Elab.async false
open Lean Meta

/-!
spec 001 FR3 (same declarations), spec 004 FR9: `letToHave` (applied to definition headers and
by `simp`'s `letToHave` configuration) turns a `let` into a `have` exactly when type checking the
rest never unfolds it: values only used as terms become `have`s, values a type depends on stay
`let`s, nested and shadowed `let`s, `let`s under binders and in projections. The headers and
`letToHave`'s results are printed whole.
-/

def f1 : (let n := 2; Fin (n + 1)) := ⟨0, by decide⟩

def f2 : (let α := Nat; ∀ x : α, x + 0 = x) := fun x => rfl

def f3 (k : Nat) : (let a := k + 1; let b := a * 2; b = b) := rfl

def f4 : (let p := (1, 2); p.1 + p.2 = 3) := rfl

def f5 (n : Nat) : (fun (m : Nat) => let t := m + n; t = t) 3 := rfl

#eval show MetaM Unit from do
  for n in [``f1, ``f2, ``f3, ``f4, ``f5] do
    let ci ← getConstInfo n
    logInfo m!"{n} : {toString ci.type}"

#eval show MetaM Unit from do
  let e ← Elab.Term.TermElabM.run' do
    let stx ← `(let n := 3; let v : Fin (n + 1) := ⟨n, Nat.lt_succ_self n⟩; (v.val, (fun (k : Nat) => let w := k; w + n) 2))
    let e ← Elab.Term.elabTerm stx none
    Elab.Term.synthesizeSyntheticMVarsNoPostponing
    instantiateMVars e
  logInfo m!"{toString (← letToHave e)}"

example : (let x := 5; x + x) = 10 := by simp (config := { zeta := false })
example (y : Nat) : (let x := y; x + 0) = y := by simp (config := { zeta := false })
