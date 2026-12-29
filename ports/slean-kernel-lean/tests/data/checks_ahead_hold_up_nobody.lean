import Lean
/-!
Thirteen theorems with long checks, and behind them two tasks: one looks whether the other one has run (spec 014 FR107). In stock Lean a check begins in its turn, so the first of these
theorems takes one worker, and the others are there for the tasks. The process ends in the middle, with what it has seen as its exit code: 11, it ran before the first theorem was in; 12,
after that; 13, not in five seconds. (Its messages would be shown once the command is over, and this one never is.) `EXPONENT` is put in by whoever runs this: 14 for checks that never
end, as good as, and 7 for ones that take a second or two.

(The second task is queued once the first one has begun. Stock Lean counts a worker that it has woken as idle until that one runs, so for a task that's queued meanwhile it makes none:
on a machine with far more to do than processors both came to one worker, and stock Lean said 13 in half of its runs.)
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
  let ran ← IO.mkRef (none : Option Bool)
  add `first 100 (EXPONENT - 1)
  let first := (← getEnv).checked
  for i in [0:12] do add (.num `long i) i EXPONENT
  IO.sleep 200
  let begun ← IO.Promise.new (α := Unit)
  let looks ← BaseIO.asTask do
    begun.resolve ()
    let start ← IO.monoMsNow
    repeat
      if let some late ← ran.get then return if late then 12 else 11
      if (← IO.monoMsNow) > start + 5000 then return 13
    return 13
  let _ ← IO.wait begun.result!
  let does ← BaseIO.asTask do ran.set (some (← IO.hasFinished first))
  let says : UInt8 ← IO.wait looks
  IO.wait does
  IO.Process.exit says

run_meta case
