import Lean

/-!
spec 017 FR23: the imported state of a pure extension (made by `registerSimpleScopedEnvExtension`
or `registerSimplePersistentEnvExtension`) is computed when a command first uses it, and that
command is not charged the heartbeats of computing it: the reference computes it at import, outside
every command. Under a heartbeat limit far below what building those states allocates (the simp
set alone is over 300,000 allocations), each command below is the first to use one (instances, the
simp set, `grind`'s, the match equations, `@[ext]`'s) and succeeds as in the reference. The limit is
set globally: `set_option ... in` opens a section, and a scope push computes every scoped
extension's state before its command runs.
-/

set_option maxHeartbeats 50

example (a b : Nat) (h : a = b) : b + 0 = a := by simp [h]

example : (inferInstance : Add Nat) = ⟨Nat.add⟩ := rfl

example (a b : Nat) (h : a ≤ b) (h' : b ≤ a) : a = b := by grind

def f : Nat → Nat
  | 0 => 1
  | n + 1 => f n + 1

example (x y : Nat × Nat) (h1 : x.1 = y.1) (h2 : x.2 = y.2) : x = y := by ext <;> assumption

set_option maxHeartbeats 200000

#check f
