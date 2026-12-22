import Lean
open Lean Meta

/-! spec 001 FR5: a comparison the native engine answers stops at the elaboration's
`maxHeartbeats` as Meta's does: past the limit, `isDefEq` fails with Lean's deterministic timeout
(here the limit, one heartbeat from the start of the process, is past before the comparison
begins), which names the step: `isDefEq`, or `whnf` in a reduction asked by itself. (It said
`«definitional equality»`, a name of no step of Lean's.)
The engine checked no limit: it answered `f (10 + 0 + 0 + 0) =?= 0` (`true`) where Lean times
out, and a comparison that runs away (a type class search nested in each of its unfoldings) ran
on for minutes where Lean stopped in seconds. -/

def f : Nat → Nat
  | 0 => 0
  | n + 1 => f n

/-- `f (n + 0 + 0 + 0)`: deep enough for the native engine to answer. -/
def big (n : Nat) : Expr :=
  mkApp (mkConst ``f)
    (mkNatAdd (mkNatAdd (mkNatAdd (mkNatLit n) (mkNatLit 0)) (mkNatLit 0)) (mkNatLit 0))

def attempt (n : Nat) : MetaM String :=
  tryCatchRuntimeEx
    (withTheReader Core.Context (fun c => { c with initHeartbeats := 0, maxHeartbeats := 1 }) do
      let b ← withTransparency .all <| isDefEq (big n) (mkNatLit 0)
      pure s!"answered {b}")
    (fun e => return ((← e.toMessageData.toString).splitOn "\n").head!)

def reduce (n : Nat) : MetaM String :=
  tryCatchRuntimeEx
    (withTheReader Core.Context (fun c => { c with initHeartbeats := 0, maxHeartbeats := 1 }) do
      let e ← withTransparency .all <| whnf (big n)
      pure s!"answered {e}")
    (fun e => return ((← e.toMessageData.toString).splitOn "\n").head!)

#eval show MetaM Unit from do
  for n in [10, 100000] do
    IO.println s!"{n}: {← attempt n}; {← reduce n}"
