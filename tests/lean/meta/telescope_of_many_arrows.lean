import Lean
/-!
spec 023 FR112: a type that is reduced once for each of its arrows, `Arity n`. `forallTelescopeReducing` and `introN` walk
its `n` arrows in memory that grows with `n`. Until Dec 23, 2026, each step kept a copy of all the variables before it, so
30,000 arrows took 3.6 GB more than in stock Lean, and `#check` of a function of 60,000 arrows 17 GB instead of 1.9.
-/
open Lean Meta

def Arity : Nat → Type
  | 0 => Nat
  | n + 1 => Nat → Arity n

/-- The most memory this process has held, in MiB; 0 where the system has no such file. -/
def peak : IO Nat := do
  let path : System.FilePath := "/proc/self/status"
  unless ← path.pathExists do return 0
  let some line := (← IO.FS.lines path).find? (·.startsWith "VmHWM:") | return 0
  return (line.toList.filter Char.isDigit |> String.ofList).toNat! / 1024

/-- What `x` says, and whether it did it in less than 512 MiB on top of the most that the process held before it. -/
def within (x : MetaM MessageData) : MetaM Unit := do
  let before ← peak
  let said ← x
  logInfo m!"{said}, in less than 512 MiB more: {decide ((← peak) - before < 512)}"

def arity (n : Nat) : Expr := mkApp (mkConst ``Arity) (mkNatLit n)

-- (Each takes more arrows than the one before: with a copy at each step it would reach a new peak too.)
run_meta within do
  let goal := (← mkFreshExprMVar (arity 16000)).mvarId!
  let (xs, goal) ← goal.introN 16000
  return m!"{xs.size} variables, then {← goal.getType}"

run_meta within <| forallTelescopeReducing (arity 23000) fun xs type => return m!"{xs.size} variables, then {type}"

run_meta within <| forallBoundedTelescope (arity 30000) (some 29998) fun xs type => return m!"{xs.size} variables, then {type}"

-- An instance among the variables is found by what comes after it, whichever step brought it.
def Later : Nat → Type → Type
  | 0, α => Inhabited α → α → Nat
  | n + 1, α => Nat → Later n α

run_meta withLocalDeclD `α (.sort 1) fun α => do
  forallTelescopeReducing (mkApp2 (mkConst ``Later) (mkNatLit 3) α) fun xs type => do
    logInfo m!"{xs.size} variables, then {type}; {(← getLocalInstances).size} instance: {← synthInstance (← mkAppM ``Inhabited #[α])}"
  let goal := (← mkFreshExprMVar (mkApp2 (mkConst ``Later) (mkNatLit 3) α)).mvarId!
  let (xs, goal) ← goal.introN 5
  goal.withContext do
    logInfo m!"{xs.size} variables; {(← getLocalInstances).size} instance: {← synthInstance (← mkAppM ``Inhabited #[α])}"
