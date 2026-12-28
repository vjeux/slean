/-! `simp` with a lemma whose left side is a variable goes on until a limit stops it. The type of each new term is at a universe level that has
the one before it several times, so the levels' size doubles and more with each step, and what stops stock Lean is the heartbeats that its walks
over them take (`Level.normalize`, `hasAssignableLevelMVar`), in `simp` and in the check for looping lemmas behind it. Here the walks work out a
part once and count it as often as stock Lean's does (spec 001 FR5). Until Dec 28, 2026 they counted nothing: slean went on until the memory ended. -/

axiom F {α : Sort u} : Nat → α
axiom l {α : Sort u} {x : α} : x = F 3
axiom s {α : Sort u} (x : α) : x = id x
axiom t {α : Type u} (x : α) : x = (x, x).1
axiom d {α : Sort u} {β : Sort v} {x : α} : x = (F 2 : β → α) (F 1)
opaque f : Nat → Nat

set_option maxHeartbeats 200

example (n : Nat) : n = 7 := by simp only [l]
example (n : Nat) : n = 7 := by simp [l]
example (n : Nat) (h : n = 5) : n = 7 := by simp only [l] at h
example (n : Nat) : f n = 7 := by simp only [s]
example (n : Nat) : f n = 7 := by simp only [t]
example (n : Nat) : f n = 7 := by simp only [d]
example (n : Nat) : f n = f n := by first | (simp only [l]; done) | rfl
example (n : Nat) (h : f n = 7) : f n = 7 := by
  try simp only [l]
  exact h

set_option maxRecDepth 60 in
example (n : Nat) : n = 7 := by simp only [l]
set_option linter.loopingSimpArgs true in
example : f 1 = 7 := by simp only [show f 1 = 7 from F 4, l]
