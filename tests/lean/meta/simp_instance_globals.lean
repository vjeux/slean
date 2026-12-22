import Lean
open Lean Meta Simp

/-! The hand-written Simp instances the modules hold as globals (spec 002 FR16): ToFormat of
simp theorems and simproc entries, and AndThen of simprocs and dsimprocs, against Lean. -/

theorem foo_comm (a b : Nat) : a + b = b + a := Nat.add_comm a b

#eval show MetaM Unit from do
  let thm ← mkSimpTheoremFromConst ``foo_comm (prio := 37)
  IO.println s!"{thm.map format}"
  let thm2 ← mkSimpTheoremFromConst ``Nat.add_zero
  IO.println s!"{thm2.map format}"
  let e : SimprocEntry := { declName := ``Nat.reduceAdd, post := true, keys := #[], proc := .inl fun _ => return .continue }
  IO.println s!"{format e}"

def s1 : Simproc := fun e => do
  IO.println s!"s1 {e}"
  return .continue
def s2 : Simproc := fun e => do
  IO.println s!"s2 {e}"
  return .done { expr := e }
def d1 : DSimproc := fun e => return .continue (some e)
def d2 : DSimproc := fun e => return .done e

#eval show MetaM Unit from do
  let ctx ← Simp.mkContext
  let (r, _) ← SimpM.run ctx (k := (s1 >> s2) (mkNatLit 3))
  match r with
  | Step.done r => IO.println s!"done {r.expr}"
  | _ => IO.println "other"
  let (r2, _) ← SimpM.run ctx (k := (d1 >> d2) (mkNatLit 4))
  match r2 with
  | TransformStep.done e => IO.println s!"ddone {e}"
  | _ => IO.println "dother"
