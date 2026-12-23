import Lean
/-! What a large question found, Meta's cache has for the next one, and nothing else has (spec 027
FR54): the native engine's own terms, some 20 MiB for each question here, are gone after a few of them, and
with each command. A question asked again under a low `maxRecDepth` answers because of the cache, and stops
once it is emptied. -/

open Lean Meta
set_option maxHeartbeats 0

def digits : Nat → Nat → Nat → Nat
  | 0, _, sum => sum
  | n + 1, x, sum => digits n ((x * 1103 + 12345) % 65537) (sum + (x * 1103 + 12345) % 65537 % 100)

/-- Reducing it goes `n` deep and makes some 10,000 terms at each level. -/
def deep : Nat → Nat → Bool
  | 0, _ => true
  | n + 1, x => if digits 90 x 0 = 7 then false else !deep n (x + 1)

def large (n : Nat) : Expr := mkApp2 (mkConst ``deep) (mkNatLit n) (mkNatLit 1)

/-- Whether `x` answers under `maxRecDepth := n`. -/
def under (n : Nat) (x : MetaM α) : MetaM String :=
  tryCatchRuntimeEx (withTheReader Core.Context (fun c => { c with maxRecDepth := n }) (do discard x; return "ok"))
    fun ex => return if ex.isMaxRecDepth then "stopped" else "other error"

/-- `x` under a high limit, then at the default one, then there with Meta's caches emptied. -/
def ask (what : String) (x : MetaM α) : MetaM Unit := do
  let high ← under 100000 x
  let kept ← under 512 x
  modify fun s => { s with cache := {} }
  let emptied ← under 512 x
  let again ← under 100000 x
  logInfo m!"{what}: {high}, {kept}, emptied {emptied}, {again}, {← under 512 x}"

run_meta
  ask "whnf" (withDefault <| whnf (large 40))
  ask "isDefEq" (withDefault <| isDefEq (large 40) (mkConst ``true))
  ask "decide" (do
    let d ← mkDecide (← mkEq (large 40) (mkConst ``true))
    withDefault <| whnf d)

-- One declaration's questions, large ones after each other and small ones between them.
run_meta
  let mut out := #[]
  for k in [0:3] do
    out := out.push (← under 100000 (withDefault <| whnf (large (40 + 2 * k))))
    out := out.push (← under 512 (withDefault <| whnf (large (40 + 2 * k))))
    out := out.push (← under 512 (withDefault <| whnf (mkApp3 (mkConst ``digits) (mkNatLit 90) (mkNatLit 1) (mkNatLit 0))))
    out := out.push (← under 512 (withDefault <| whnf (large 40)))
  logInfo m!"{out}"

set_option maxRecDepth 100000 in
theorem twice : deep 40 3 = true ∧ deep 41 3 = false ∧ deep 40 3 = true := by
  refine ⟨by decide, by decide, by decide⟩

#print axioms twice
