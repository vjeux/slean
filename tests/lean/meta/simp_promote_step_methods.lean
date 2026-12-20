import Lean
open Lean Meta Simp

/-!
spec 027 FR27: a tactic's methods whose `pre` and `post` call `Simp.preDefault` and
`Simp.postDefault` (as `norm_num`'s do) get those steps answered natively, and what a step recurses
into runs the tactic's own methods (`getMethods`): `reduceIte`'s `simp` of an `if`'s condition calls
the tactic's `pre` and `post` on it, and the entries it adds to the call's cache are found when
the condition is visited again, which then calls neither (one `Simp.State`, shared with the
engine). The steps each method sees, in order, and the result, are the reference's.
-/

def show' (tag : String) (e : Expr) (s : Simp.Step) : MetaM Unit := do
  let k ← match s with
    | .done r => pure s!"done {← ppExpr r.expr}"
    | .visit r => pure s!"visit {← ppExpr r.expr}"
    | .continue none => pure "continue"
    | .continue (some r) => pure s!"continue {← ppExpr r.expr}"
  IO.println s!"{tag} {← ppExpr e}: {k}"

#eval show MetaM Unit from do
  withLocalDeclD `x (mkConst ``Nat) fun x => withLocalDeclD `y (mkConst ``Nat) fun y => do
    let c ← mkAppM ``LE.le #[← mkAppM ``HAdd.hAdd #[x, mkNatLit 0], y]
    let e ← mkAppM ``ite #[c, x, y]
    let ctx ← Simp.mkContext {} (simpTheorems := #[← getSimpTheorems])
      (congrTheorems := ← getSimpCongrTheorems)
    let simprocs ← Simp.getSimprocs
    let methods : Simp.Methods := {
      pre := fun e => do
        let s ← Simp.preDefault #[simprocs] e
        show' "pre" e s
        return s
      post := fun e => do
        let s ← Simp.postDefault #[simprocs] e
        show' "post" e s
        return s
      discharge? := Simp.dischargeGround }
    let (r, _) ← Simp.main e ctx (methods := methods)
    IO.println s!"result {← ppExpr r.expr}"
