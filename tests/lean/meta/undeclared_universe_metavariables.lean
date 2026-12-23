import Lean
/-!
spec 027 FR55: a universe metavariable that the metavariable context doesn't declare: one a program made up, one of a state
that's gone, one of a depth that has ended. `LMVarId.getLevel` throws where Lean asks for its depth, and `getLevelDecl` panics and
goes on with a declaration at depth 0. What each question answers, what it leaves assigned, and what it postpones.
-/
open Lean Meta

/-- `x` in a state of its own, where new metavariables are `new.1`, `new.2`, … -/
def ask [ToString α] (x : MetaM α) : MetaM String := do
  let s ← saveState
  setNGen { namePrefix := `new }
  let r ← try pure s!"{← x}" catch e => pure s!"throws {← e.toMessageData.toString}"
  let postponed := (← get).postponed.toList.map fun p => s!"{p.lhs} =?= {p.rhs}"
  let assigned := (← getMCtx).lAssignment.toList.map fun (k, v) => s!"{k.name} := {v}"
  s.restore
  return s!"{r} {assigned.mergeSort} {postponed}"

def list (u : Level) : Expr := .app (.const ``List [u]) (.const `x [])

def levels (u w k v : Level) : List Level :=
  [u, w, k, v, .zero, .succ .zero, .succ u, .succ k, .succ (.succ u), .max u v, .max v u, .max u w, .max k u, .max u .zero,
   .imax u v, .imax v u, .succ (.max u v), .max (.succ u) (.succ v), .max (.succ k) (.succ u)]

def pairs (u w k v : Level) : MetaM Unit := do
  let ls := levels u w k v
  for a in ls do
    IO.println s!"{a}: decLevel? {← ask (decLevel? a)}, getDecLevel? {← ask (getDecLevel? (.sort a))}, \
      normalized {← ask (normalizeLevel a)}, type {← ask (inferType (.sort a))}"
    for b in ls do
      let l ← ask (isLevelDefEq a b)
      let s ← ask (isDefEq (.sort a) (.sort b))
      IO.println s!"{a} =?= {b}: {if l == s then l else s!"{l}\n  sorts {s}"}"
      -- (Under a constant only where Lean doesn't panic: how often it does is its own matter.)
      if ls.length > 9 && ls.idxOf a < 9 && ls.idxOf b < 9 then
        let t ← ask (isDefEq (list a) (list b))
        if t != s then IO.println s!"  lists {t}"

/-- A declared one. -/
def declared (n : Name) : MetaM Level := do
  modifyMCtx (·.addLevelMVarDecl ⟨n⟩)
  return .mvar ⟨n⟩

run_meta pairs (.mvar ⟨`nowhere⟩) (.mvar ⟨`somewhere⟩) (← declared `here) (.param `v)

/-! One of a state that's gone, and one of a depth that has ended; and one that has a value though nobody declares it. -/
run_meta
  let s ← saveState
  let gone ← declared `gone
  s.restore
  let k ← declared `here
  let deeper ← withNewMCtxDepth (declared `deeper)
  let v := Level.param `v
  for a in [gone, deeper] do
    for b in [k, .zero, v, .succ k, .max a v] do
      IO.println s!"{a} =?= {b}: {← ask (isLevelDefEq a b)} {← ask (isDefEq (list b) (list a))}"
  let u : LMVarId := ⟨`nowhere⟩
  assignLevelMVar u (.succ v)
  for b in [.succ v, .zero, .succ k, .mvar u, .max (.mvar u) v] do
    IO.println s!"nowhere, assigned, =?= {b}: {← ask (isLevelDefEq (.mvar u) b)} {← ask (isDefEq (list (.mvar u)) (list b))}"

/-! While an instance is searched for, where the depth at which levels may be assigned is another, and under `simp` and `rw`. -/
class C (α : Type u) where c : Nat
instance : C Nat := ⟨1⟩
instance [C α] : C (List α) := ⟨2⟩
run_meta
  let u := Level.mvar ⟨`nowhere⟩
  let nat := mkConst ``Nat
  for t in [mkApp (.const ``C [u]) nat, mkApp (.const ``C [.zero]) (mkApp (.const ``List [u]) nat)] do
    IO.println s!"{t}: {← ask (do return (← synthInstance? t).map toString)}"
  for depth in [false, true] do
    let x : MetaM String := do ask (isDefEq (list u) (list .zero))
    IO.println s!"in another depth, levels assignable {depth}: {← withNewMCtxDepth (allowLevelAssignments := depth) x}"
  let r ← abstractMVars (list u)
  IO.println s!"{r.expr} {r.mvars.size}"
