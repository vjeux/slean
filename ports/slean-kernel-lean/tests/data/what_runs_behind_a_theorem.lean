import Lean
/-!
Tasks that add theorems whose elaborator has to know what the kernel says of them (`Elab.async` off), each behind one that waits in the queue for its check. In stock Lean such a task
waits, too, and another worker takes what's queued meanwhile, with one thread as with many. Here that's the task that tells them that it's enough: it stands in the queue before those
checks, so that it runs before any of the tasks goes on, however fast the machine is. A task that goes on before its theorem's turn has come may not keep it from running.
-/
open Lean Meta Elab
set_option maxRecDepth 100000
def work (seed : Nat) : Nat → Bool
  | 0 => true
  | n + 1 => ((seed + n) * (seed + n) % 7 != 9) && work seed n
/-- Adds the theorem `name`; with `wait` its elaborator knows then what the kernel says. -/
def add (name : Name) (seed : Nat) (wait : Bool) : MetaM Unit := do
  let type ← mkEq (mkApp2 (mkConst ``work) (mkNatLit seed) (mkNatLit 100)) (mkConst ``Bool.true)
  let value ← mkDecideProof type
  withOptions (Elab.async.set · !wait) do addDecl <| .thmDecl { name, levelParams := [], type, value }
/-- `act` in four tasks, and a fifth one that tells them that it's enough. (After ten seconds they give up.) -/
def told (name : Name) (act : Name → BaseIO Bool → MetaM Unit) : MetaM Unit := do
  let enough ← IO.mkRef false
  let late ← IO.mkRef false
  let start ← IO.monoMsNow
  let ends : BaseIO Bool := do
    if ← enough.get then return true
    if (← IO.monoMsNow) < start + 10000 then return false
    late.set true
    return true
  let task ← Core.wrapAsync (cancelTk? := none) fun (i : Nat) => (act (.num name i) ends).run'
  let tasks ← (List.range 4).mapM fun i => (task i).asTask
  let last ← IO.asTask (enough.set true)
  for t in tasks do
    match ← IO.wait t with
    | .ok () => pure ()
    | .error e => logInfo m!"{name}: {e.toMessageData}"
  discard <| IO.wait last
  logInfo m!"{name}: {if ← late.get then "nobody told them" else "told"}"
-- One theorem that waits, and then nothing but looking whether it's enough.
run_meta told `one fun name ends => do
  add (.str name "queued") 1 (wait := false)
  add (.str name "waits") 2 (wait := true)
  while !(← ends) do pure ()
-- One theorem after another that waits, until it's enough.
run_meta told `many fun name ends => do
  let mut k := 0
  while !(← ends) do
    k := k + 1
    add (.num (.str name "queued") k) k (wait := false)
    add (.num (.str name "waits") k) (k + 1) (wait := true)
theorem after (n : Nat) (h : n < 3) : n < 5 := by omega
#print axioms after
