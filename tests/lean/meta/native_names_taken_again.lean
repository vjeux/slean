import Lean
/-! spec 027 FR43: a proof by `decide` whose term uses what is below it twice at each level. Each level is reduced once, and
found again the second time. Reducing one compares two functions, which takes a name for their variable, and finding it again
takes its names again: two for the first level, twice as many and two more for each next one. Those were taken one by one, so
that a proof by `decide` that stock Lean checks in 0.1 s took 24 (in linglib, three modules). -/

theorem same : (fun n : Nat => n + 0) = (fun n : Nat => n) := rfl

/-- Reducing it compares the functions of `same`. -/
def through (b : Bool) : Bool := Eq.rec (motive := fun _ _ => Bool) b same

def tower : Nat → Bool → Bool
  | 0, b => b
  | n + 1, b =>
    match through (tower n b), through (tower n b) with
    | true, true => true
    | _, _ => false

example : tower 10 true = true := by decide
example : tower 20 true = true := by decide
example : tower 28 true = true := by decide
example : tower 32 true = true := by decide
example : tower 60 true = true := by decide
example : tower 60 false = false := by decide

open Lean Meta in
/-- What an answer's names are counted as stops at 2^30 - 1, where stock Lean has no limit. Metavariables and variables made
before such a reduction and after it, below that number and past it, have names of their own all the same, and each has a
higher number than the ones before. -/
def allDifferent : MetaM Unit := do
  let nat := mkConst ``Nat
  let mut last := 0
  let mut names : NameSet := {}
  for levels in [0, 1, 2, 10, 27, 28, 29, 30, 31, 32, 33, 40, 60, 28, 33] do
    let before ← mkFreshExprMVar nat
    let tower := mkApp2 (mkConst ``tower) (mkNatLit levels) (mkConst ``true)
    -- alone, below a variable's binder, and compared with a metavariable
    let answer ← whnf tower
    let within ← withLocalDeclD `x nat fun x => do
      let applied := mkApp (mkLambda `y .default nat (mkApp2 (mkConst ``and) tower tower)) x
      return (← whnf applied, x.fvarId!.name)
    let compared ← mkFreshExprMVar (mkConst ``Bool)
    unless ← isDefEq compared (mkApp2 (mkConst ``and) tower tower) do throwError "not equal"
    let level ← mkFreshLevelMVar
    let after ← mkFreshExprMVar nat
    unless answer.isConstOf ``true && within.1.isConstOf ``true do throwError "{answer}, {within.1}"
    for n in [before.mvarId!.name, within.2, compared.mvarId!.name, level.mvarId!.name, after.mvarId!.name] do
      let .num _ i := n | throwError "a name without a number: {n}"
      if names.contains n then throwError "{n} was given twice"
      unless last < i do throwError "{n} comes after {last}"
      names := names.insert n
      last := i
  logInfo m!"{names.size} names, each higher than the one before"
#eval allDifferent
