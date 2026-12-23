import Lean
/-!
spec 027 FR57: two sorts are compared without the engine, and what that leaves is what Lean leaves: a failure takes back the
universe metavariables it assigned (`checkpointDefEq`), a success keeps what it postponed. 1,500 pairs of random levels with two
universe metavariables, each pair asked in five ways.
-/
open Lean Meta
def ask [ToString α] (x : MetaM α) : MetaM String := do
  let s ← saveState
  setNGen { namePrefix := `new }
  let r ← try pure s!"{← x}" catch e => pure s!"throws {← e.toMessageData.toString}"
  let postponed := (← get).postponed.toList.map fun p => s!"{p.lhs} =?= {p.rhs}"
  let assigned := (← getMCtx).lAssignment.toList.map fun (k, v) => s!"{k.name} := {v}"
  s.restore
  return s!"{r} {assigned.mergeSort} {postponed}"
def declared (n : Name) : MetaM Level := do
  modifyMCtx (·.addLevelMVarDecl ⟨n⟩)
  return .mvar ⟨n⟩
def pick (g : StdGen) (n : Nat) : Nat × StdGen := randNat g 0 (n - 1)
partial def level (vs : Array Level) (d : Nat) (g : StdGen) : Level × StdGen :=
  let (c, g) := pick g (if d == 0 then 4 else 8)
  match c with
  | 0 => (.zero, g)
  | 1 | 2 | 3 => let (i, g) := pick g vs.size; (vs[i]!, g)
  | 4 | 5 => let (a, g) := level vs (d - 1) g; (.succ a, g)
  | 6 => let (a, g) := level vs (d - 1) g; let (b, g) := level vs (d - 1) g; (.max a b, g)
  | _ => let (a, g) := level vs (d - 1) g; let (b, g) := level vs (d - 1) g; (.imax a b, g)
run_meta do
  let k ← declared `here
  let l ← declared `there
  let vs := #[k, l, .param `v, .param `w]
  let mut g := mkStdGen 7
  for i in [0:1500] do
    let (a, g1) := if i % 3 == 0 then level vs 3 g else (.ofNat (i % 2), g)
    let (b, g2) := level vs 4 g1
    g := g2
    let q := isLevelDefEq a b
    let s ← ask q
    let t ← ask (isDefEq (.sort a) (.sort b))
    let u ← ask (do let _ ← isExprDefEqAux (.sort (.max k (.param `v))) (.sort (.param `w)); isDefEq (.sort b) (.sort a))
    let w ← ask (withNewMCtxDepth (isDefEq (.sort a) (.sort b)))
    let x ← ask (approxDefEq (isDefEq (.sort a) (.sort b)))
    IO.println s!"{a} =?= {b}: {s} | {t} | {u} | {w} | {x}"
