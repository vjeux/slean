import Lean
/-! spec 027 FR27: `simp` makes a constant it needs (a function's `congr_simp` theorem) inside the
call, where it meets the function: however many the call needs (the native engine used to undo the
call, make one and run it again, at most 32 times, and then failed), and in Lean's order among the
constants the call's simprocs make. The second theorem of each pair finds them made or makes them
again on its own branch. -/
open Lean Elab Command Term Meta

/-! ## Order: `matcherPushArg` makes `_arg_pusher` before the call meets `next` and `step`. -/

def next (a : Array Nat) (i : Nat) (h : i < a.size) : Nat := a[i] + i
def step (a : Array Nat) (i : Nat) (h : i < a.size) : Nat := a[i] - i

set_option trace.Meta.realizeConst true in
def go (a : Array Nat) (i : Nat) (acc : Nat) : Nat × Nat :=
  if h : i < a.size then
    let c := step a i h
    if c = 0 then go a (i + 1) (acc + next a i h) else (acc, c)
  else (acc, i)
termination_by a.size - i

/-! ## Many functions in one call. -/

/-- `fns% p n`: the names `p0`, …, `p(n-1)`. -/
def fns (p : String) (n : Nat) : List Name := (List.range n).map fun i => .mkSimple s!"{p}{i}"

/-- `n` functions `p0`, … taking a proof about another argument. -/
def declare (p : String) (n : Nat) : CommandElabM Unit := do
  for f in fns p n, i in [0:n] do
    elabCommand <| ← `(def $(mkIdent f) (a : Array Nat) (i : Nat) (h : i < a.size) : Nat :=
      a[i] + $(quote i))

/-- `sum% p n a i h`: `p0 a i h + … + 0`. -/
elab "sum% " p:str n:num a:ident i:ident h:term:max : term => do
  let mut e ← `(0)
  for f in (fns p.getString n.getNat).reverse do e ← `($(mkIdent f) $a $i $h + $e)
  elabTerm e none

run_cmd declare "few" 40
theorem few₁ (a : Array Nat) (i j : Nat) (hij : i = j) (h : i < a.size) :
    sum% "few" 40 a i h = sum% "few" 40 a j (hij ▸ h) := by simp only [hij]
theorem few₂ (a : Array Nat) (i j : Nat) (hij : i = j) (h : i < a.size) :
    sum% "few" 40 a i h = sum% "few" 40 a j (hij ▸ h) := by simp only [hij]
#print axioms few₂

run_cmd declare "many" 300
set_option maxRecDepth 20000 in
theorem many₁ (a : Array Nat) (i j : Nat) (hij : i = j) (h : i < a.size) :
    sum% "many" 300 a i h = sum% "many" 300 a j (hij ▸ h) := by simp only [hij]
set_option maxRecDepth 20000 in
theorem many₂ (a : Array Nat) (i j : Nat) (hij : i = j) (h : i < a.size) :
    sum% "many" 300 a i h = sum% "many" 300 a j (hij ▸ h) := by simp only [hij]
#print axioms many₂
