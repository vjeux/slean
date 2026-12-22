import Lean
open Lean Meta

/-! mkCongrSimpForConst? and mkHCongrWithArityForConst? against Lean: the reserved
`congr_simp` and `hcongr_<n>` theorems realized on demand (their types and argument kinds), and
none for a name that cannot have them. -/

def g (n : Nat) (v : Fin n) : Nat := v.val

#eval show MetaM Unit from do
  match ← mkCongrSimpForConst? ``g [] with
  | some thm => IO.println s!"congr_simp: {← ppExpr thm.type} kinds={thm.argKinds.size}"
  | none => IO.println "congr_simp: none"
  match ← mkHCongrWithArityForConst? ``g [] 2 with
  | some thm => IO.println s!"hcongr_2: {← ppExpr thm.type} kinds={thm.argKinds.size}"
  | none => IO.println "hcongr_2: none"
  match ← mkCongrSimpForConst? `notAConstant [] with
  | some _ => IO.println "unexpected"
  | none => IO.println "missing: none"
  match ← mkHCongrWithArityForConst? `notAConstant [] 1 with
  | some _ => IO.println "unexpected"
  | none => IO.println "missing hcongr: none"
