import Lean
/-!
A theorem's turn comes while its check, begun ahead of it, isn't over: its thread waits for that, and keeps its worker, as in stock Lean, where it checks (spec 014 FR107, spec 010 FR110).
A program can go by that. There are two workers. One is at a task that spins for good, the other one checks `first`. Meanwhile somebody checks `long` ahead, which takes several times as
long. Then `long`'s turn comes, and until that's over no worker is left: `x`, `d` and `z` run after it, one after the other. If the turn gave its worker away, `x` would keep its promise
and `z` begin: so both workers would be busy for good as `long` gets in, and nobody would run `d`, which `z` looks for. (Exit code 11: it has come to its end; 13: `z` has looked for
fifteen seconds.)
-/
open Lean Meta Elab
set_option maxRecDepth 100000
set_option maxHeartbeats 0

def work (seed : Nat) : Nat → Bool
  | 0 => true
  | n + 1 => ((seed + n) * (seed + n) % 7 != 9) && work seed n
/-- 2 ^ n times as much. -/
def twice (seed : Nat) : Nat → Bool
  | 0 => work seed 1000
  | n + 1 => twice seed n && twice (seed + 1000 * 2 ^ n) n

/-- `false = !twice seed n`, by `rfl`. (Not `twice seed n = true`: a closed `Bool` beside `true` is run as a program by slean's kernel, too, and is done with in a tenth of the time.
Spec 014 FR111.) -/
def add (name : Name) (seed n : Nat) : MetaM Unit := do
  let type ← mkEq (mkConst ``Bool.false) (mkApp (mkConst ``not) (mkApp2 (mkConst ``twice) (mkNatLit seed) (mkNatLit n)))
  addDecl (.thmDecl { name, levelParams := [], type, value := ← mkEqRefl (mkConst ``Bool.false) })

def case : MetaM Unit := do
  let ran ← IO.mkRef false
  let kept ← IO.Promise.new (α := Unit)
  let spins ← BaseIO.asTask do
    repeat
      if ← IO.checkCanceled then break
  add `first 1 4
  let first := (← getEnv).checked
  add `long 1000000 6
  let turn := (← getEnv).checked
  let _ ← IO.wait first
  -- (by then `long`'s turn has come)
  IO.sleep 100
  let _x ← BaseIO.asTask do kept.resolve ()
  let _d ← BaseIO.mapTask (fun _ => ran.set true) turn
  let z ← BaseIO.mapTask (t := kept.result!) fun _ => do
    let start ← IO.monoMsNow
    repeat
      if ← ran.get then return true
      if (← IO.monoMsNow) > start + 15000 then return false
    return false
  let says : UInt8 := if ← IO.wait z then 11 else 13
  IO.cancel spins
  IO.Process.exit says

run_meta case
