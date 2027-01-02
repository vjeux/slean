import Lean
/-! spec 001 FR5: to compare `n + 1` with something, `Meta` takes the offsets off it one by one (`isOffset?`), and takes heartbeats for
each. An instance search whose goals get longer at each step, such as one for `Reach n` by `Reach n.succ`, goes through longer and longer
chains, and nothing but the limit of heartbeats stops it. slean counted nothing there, so such a search went on past the place where
stock Lean stops: 200 s for 22 in a test of Lean's with one wrong name in it. And an answer's assignment counted twice, so that a search
that does end could be above stock Lean's count. Each count is no more than stock Lean 4.33.1 to 4.37.1 take, and at least three quarters
of it (but for sums, which were counted before). -/
open Lean Meta

def beats (x : MetaM Unit) : MetaM Nat := do
  let h0 ← IO.getNumHeartbeats
  x
  return (← IO.getNumHeartbeats) - h0

/-- `n` such parts, one in the other. -/
def nest (n : Nat) (f : Expr → Expr) (e : Expr) : Expr := n.fold (fun _ _ e => f e) e

/-- `least` and `most` are what stock Lean takes, of six versions, which is some heartbeats more or less from run to run. -/
def say (what : String) (n least most : Nat) : MetaM Unit :=
  let said := if 100 * n > 102 * most then s!"{n}, too many" else if 4 * n < 3 * least then s!"{n}, too few" else "right"
  IO.println s!"{what}: {said}"

axiom P : Nat → Prop
set_option maxRecDepth 100000
set_option maxHeartbeats 0

/- What 400 more offsets count in a comparison of two terms. -/
run_meta do
  withLocalDeclD `x (mkConst ``Nat) fun x => withLocalDeclD `y (mkConst ``Nat) fun y => do
    let ask (what : String) (least most : Nat) (q : Nat → MetaM Unit) := do
      q 400
      let a ← beats (q 400)
      let b ← beats (q 800)
      say what (b - a) least most
    let succ := mkApp (mkConst ``Nat.succ)
    let add := (mkApp2 (mkConst ``Nat.add) · (mkRawNatLit 1))
    let plus := (mkNatAdd · (mkNatLit 1))
    let p := mkApp (mkConst ``P)
    for (what, f, two, one) in [("succ", succ, (2006, 2334), (1196, 1607)), ("Nat.add", add, (5606, 6334), (3200, 4000)),
        ("+", plus, (0, 24411), (0, 12801))] do
      ask s!"{what}, two sides" two.1 two.2 fun n => do let _ ← isDefEq (nest n f x) (nest n f y)
      ask s!"{what}, one side" one.1 one.2 fun n => withNewMCtxDepth do
        let _ ← isDefEq (p (nest n f x)) (p (succ (← mkFreshExprMVar (mkConst ``Nat))))

class Reach (n : Nat) : Type
axiom next (n : Nat) [Reach n.succ] : Reach n
attribute [instance] next
inductive Tower | bottom | up (t : Tower)
class ReachT (n : Tower) : Type
axiom nextT (n : Tower) [ReachT n.up] : ReachT n
attribute [instance] nextT
set_option synthInstance.maxSize 100000
set_option synthInstance.maxHeartbeats 0

/- A search that goes up to an instance above, and back with an answer that grows at each step. -/
run_meta do
  let ask (what c : Name) (ty f : Expr) (k least most : Nat) :=
    withLocalDeclD `x ty fun x => withLocalDeclD `i (mkApp (mkConst c) (nest k (mkApp f) x)) fun _ => do
      let n ← beats do
        let some _ ← synthInstance? (mkApp (mkConst c) x) | throwError "not found"
      say s!"{what}, {k} steps" n least most
  ask `numbers ``Reach (mkConst ``Nat) (mkConst ``Nat.succ) 20 36856 39360
  ask `numbers ``Reach (mkConst ``Nat) (mkConst ``Nat.succ) 160 470000 495034
  ask `towers ``ReachT (mkConst ``Tower) (mkConst ``Tower.up) 20 49109 56236
  ask `towers ``ReachT (mkConst ``Tower) (mkConst ``Tower.up) 80 572024 677157

/- One that never ends stops at the limit. -/
class Never (n : Nat) : Type
axiom more (n : Nat) [Never n.succ] : Never n
attribute [instance] more
set_option synthInstance.maxHeartbeats 2000 in
example (n : Nat) : Never n := inferInstance
