/-! One declaration whose questions read what the first of them evaluated: `stuck 12000 1 = 5` by `rfl`
unfolds `digits` 12,000 steps deep, and each step's test is a question of its own (spec 027 FR54). -/

opaque hidden (n : Nat) : Nat

def digits : Nat → Nat → Nat → Nat
  | 0, _, sum => sum
  | n + 1, x, sum => digits n ((x * 1103 + 12345) % 65537) (sum + (x * 1103 + 12345) % 65537 % 100)

def stuck (n x : Nat) : Nat :=
  if digits n x 0 = 7 then 0 else hidden x

set_option maxRecDepth 1000000
set_option maxHeartbeats 0

#guard_msgs (drop error) in
example : stuck 12000 1 = 5 := rfl
