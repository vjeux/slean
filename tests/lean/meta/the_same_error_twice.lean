import Lean
/-!
spec 027 FR64: an error's metavariables are declared in its message's context, those of a depth that ended with the error too: they
show by their names (`?α`), however many questions before it in this process took the same names. Each question here is asked three
times from the same state; a line that says "again" is an answer that differs from the one before.
-/
open Lean Meta

def thrice (what : String) (x : MetaM Expr) : MetaM Unit := do
  let core ← getThe Core.State
  let s ← get
  let mut before := ""
  for i in [0:3] do
    set core
    set s
    let r ← try pure s!"{← ppExpr (← x)}" catch e => e.toMessageData.toString
    if i == 0 then IO.println s!"{what}: {r}"
    else unless r == before do IO.println s!"{what}, asked again: {r}"
    before := r
  set core
  set s

run_meta
  withLocalDeclD `x (mkConst ``Nat) fun x => do
  withLocalDeclD `h (← mkEq x x) fun h => do
  for (n, t) in [("x", x), ("h", h), ("succ", mkConst ``Nat.succ)] do
    thrice s!"funext {n}" (mkFunExt t)
    thrice s!"trans {n}" (mkEqTrans h t)
    thrice s!"congr {n}" (mkCongr t t)
    thrice s!"congrArg {n}" (mkCongrArg t t)
    thrice s!"propext {n}" (mkPropExt t)
    thrice s!"mpr {n}" (mkEqMPR t t)
    thrice s!"map {n}" (mkAppM ``List.map #[t])
    thrice s!"optional {n}" (mkAppOptM ``List.foldl #[none, none, some t])
    thrice s!"elim {n}" (mkAppM ``Subsingleton.elim #[t, t])
    thrice s!"noConfusion {n}" (mkNoConfusion (mkConst ``Nat) t)
    thrice s!"rec {n}" (mkEqNDRec t t t)
    thrice s!"let {n}" (do check (.letE `y (mkSort 0) t (.bvar 0) false); return t)
    thrice s!"applied {n}" do
      let m ← mkFreshExprMVar (some (mkSort 0)) (userName := `goal)
      check (mkApp t m)
      return t
