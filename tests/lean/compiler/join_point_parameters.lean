import Lean

/-!
spec 001 DEC-9: Lean's compiler orders a join point's parameters by their variables' generated names, hash
first, so that the order depends on how many names were taken before. The functions below are the same but
for a word of text and the proofs before them, and stock Lean orders their join points' parameters
otherwise: what follows the first `if` only hands four of them on to what follows the second, which reads
one. slean takes other names, so its orders are other ones, and the comparison of the compiled code must see
that they are the same function.
-/

open Lean Meta

@[noinline] def first (n : Nat) : MetaM (Nat × Nat) := return (n, n + 1)
@[noinline] def second (n : Nat) : MetaM ((Nat × Nat) × Nat) := return ((n, n + 2), n)

def run0 (goal : Nat) (b : Bool) : MetaM Unit := do
  let calls ← IO.mkRef (#[1] : Array Nat)
  let result ← if b then pure (← first goal).1 else pure (← second goal).1.2
  IO.println s!"{if b then "first" else "second"}: {result}"
  for c in ← calls.get do IO.println s!"0: {c}"

example : 1 + 1 = 2 := by simp
def run1 (goal : Nat) (b : Bool) : MetaM Unit := do
  let calls ← IO.mkRef (#[1] : Array Nat)
  let result ← if b then pure (← first goal).1 else pure (← second goal).1.2
  IO.println s!"{if b then "first" else "second"}: {result}"
  for c in ← calls.get do IO.println s!"1: {c}"

example : 2 + 1 = 3 := by simp
def run2 (goal : Nat) (b : Bool) : MetaM Unit := do
  let calls ← IO.mkRef (#[1] : Array Nat)
  let result ← if b then pure (← first goal).1 else pure (← second goal).1.2
  IO.println s!"{if b then "first" else "second"}: {result}"
  for c in ← calls.get do IO.println s!"2: {c}"

example : 3 + 1 = 4 := by simp
def run3 (goal : Nat) (b : Bool) : MetaM Unit := do
  let calls ← IO.mkRef (#[1] : Array Nat)
  let result ← if b then pure (← first goal).1 else pure (← second goal).1.2
  IO.println s!"{if b then "first" else "second"}: {result}"
  for c in ← calls.get do IO.println s!"3: {c}"

example : 4 + 1 = 5 := by simp
def run4 (goal : Nat) (b : Bool) : MetaM Unit := do
  let calls ← IO.mkRef (#[1] : Array Nat)
  let result ← if b then pure (← first goal).1 else pure (← second goal).1.2
  IO.println s!"{if b then "first" else "second"}: {result}"
  for c in ← calls.get do IO.println s!"4: {c}"

example : 5 + 1 = 6 := by simp
def run5 (goal : Nat) (b : Bool) : MetaM Unit := do
  let calls ← IO.mkRef (#[1] : Array Nat)
  let result ← if b then pure (← first goal).1 else pure (← second goal).1.2
  IO.println s!"{if b then "first" else "second"}: {result}"
  for c in ← calls.get do IO.println s!"5: {c}"

example : 6 + 1 = 7 := by simp
def run6 (goal : Nat) (b : Bool) : MetaM Unit := do
  let calls ← IO.mkRef (#[1] : Array Nat)
  let result ← if b then pure (← first goal).1 else pure (← second goal).1.2
  IO.println s!"{if b then "first" else "second"}: {result}"
  for c in ← calls.get do IO.println s!"6: {c}"

example : 7 + 1 = 8 := by simp
def run7 (goal : Nat) (b : Bool) : MetaM Unit := do
  let calls ← IO.mkRef (#[1] : Array Nat)
  let result ← if b then pure (← first goal).1 else pure (← second goal).1.2
  IO.println s!"{if b then "first" else "second"}: {result}"
  for c in ← calls.get do IO.println s!"7: {c}"

run_meta do
  run0 3 true
  run7 3 false
