import Lean
/-! spec 023 FR117: the equations of a definition whose `match` stands under a binder. Lean's `findMatchToSplit?` looks for
the `match` to split with `Expr.findExt?`, which asks about no partial application (`f a` in `f a b`). So a `match` that is
applied to more arguments under a binder, `fun m => (match r with …) (m * 2)`, is not split: the definition gets one equation,
and `rw` with it leaves the `match` in the goal. (slean 1.10.0 to 1.12.0 split it into an equation for each alternative, in
three of the seven below, and a proof of crypto-notes that Lean accepts was refused: `rw [f]` left a goal more.) -/
open Lean Meta

inductive R | a | b | c

def lead (x : Nat) : Nat := x - 1
def restAt (n : Nat) (f : Nat → Nat) : Nat → Nat := fun m => if m = 0 then n else f m

/-- Applied under a binder to a term that names the binder's variable: one equation. -/
def underApplied (r : R) : Nat → Nat := restAt 63 fun m => (match r with | .b => id | _ => lead) (m * 2)
/-- Under a binder, naming nothing of it: split. -/
def underBare (r : R) : Nat → Nat := restAt 63 fun _ => (match r with | .b => 1 | _ => 2)
/-- At the top, applied to the definition's own variable: split. -/
def atTop (r : R) (m : Nat) : Nat := (match r with | .b => id | _ => lead) (m * 2)
/-- Applied to two terms under two binders. -/
def underTwo (r : R) : Nat → Nat → Nat := fun m k => (match r with | .b => Nat.add | _ => Nat.mul) m (k + 1)
/-- Two discriminants under a binder, applied to its variable. -/
def twoDiscrs (r s : R) : Nat → Nat := restAt 1 fun m => (match r, s with | .a, .a => id | _, _ => lead) m
/-- Applied under a binder to a closed term: the application is no partial one. -/
def appliedClosed (r : R) : Nat → Nat := restAt 63 fun _ => (match r with | .b => id | _ => lead) 7
/-- A `match` in an alternative of another one, applied under a binder. -/
def nested (r s : R) : Nat → Nat :=
  restAt 2 fun m => (match r with | .a => (match s with | .b => id | _ => lead) | _ => id) (m + 1)

run_meta do
  for n in [``underApplied, ``underBare, ``atTop, ``underTwo, ``twoDiscrs, ``appliedClosed, ``nested] do
    let some eqs ← getEqnsFor? n | logInfo m!"{n}: no equations"
    logInfo m!"{n}: {eqs.size} equations"
    for e in eqs do
      logInfo m!"{e} : {(← getConstInfo e).type}"

/-- The proof that was refused, cut down: `rw` with the definition leaves the `match`, and `cases` three goals. -/
example (r : R) (m : Nat) : underApplied r m ≤ restAt 63 (fun m => (match r with | .b => id | _ => lead) (m * 2)) m := by
  rw [underApplied]
  cases r
  all_goals exact Nat.le_refl _
