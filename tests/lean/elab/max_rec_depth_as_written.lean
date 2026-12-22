import Lean
/-! `maxRecDepth` is the limit as written, whatever its size (spec 027 FR48): a proof that Lean stops
under a limit below 512 is stopped here, and a limit of 2^32 or 2^64 is that and not its low bits.
GitHub issue 31's table, the same proof under limits from none to 2^70, and limits set where the
depth is past them already, which stop nothing (`withIncRecDepth` compares for equality). -/

open Lean Meta Elab Command

/-- Elaborates `c` under each limit, and says whether an error was logged. A command that ends inside
`set_option … in` leaves the limit to the next: each starts from the same state. -/
elab "#limits " ns:num+ " => " c:command : command => do
  let mut out := #[]
  for n in ns do
    let s ← get
    let c ← `(set_option maxRecDepth $n in $c:command)
    withoutModifyingEnv <| elabCommand c
    let errors := (← get).messages.toList.filter (·.severity matches .error)
    let deep ← errors.anyM fun m => return (← m.data.toString).contains "maximum recursion depth"
    set s
    out := out.push s!"{n.getNat}: {if deep then "stopped" else if errors.isEmpty then "passes" else "other error"}"
  logInfo m!"{", ".intercalate out.toList}"

#limits 128 => example : (List.replicate 100 true).length = 100 := by rfl
#limits 128 256 511 512 => example : (List.replicate 250 true).length = 250 := by rfl
#limits 128 512 1024 => example : (List.replicate 260 true).length = 260 := by rfl
#limits 1024 4096 => example : (List.replicate 600 true).length = 600 := by rfl

#limits 0 1 2 3 5 10 11 12 13 14 15 20 100 4294967296 => example : (List.replicate 3 true).length = 3 := by rfl
#limits 0 4294967295 4294967296 4294967301 9223372036854775807 9223372036854775808 18446744073709551615 18446744073709551616 18446744073709551621 1180591620717411303424 =>
  example : (List.replicate 600 true).length = 600 := by rfl
#limits 0 1023 1300 4294967296 18446744073709551616 => example : (List.replicate 600 true).length = 600 := rfl
#limits 0 100 1300 4294967296 18446744073709551616 => example : (List.replicate 300 true).length = 300 := by decide

/-! Within a proof or a term, whose depth the limit may be below. -/

#limits 512 => example : (List.replicate 600 true).length = 600 := by
  set_option maxRecDepth 18446744073709551616 in rfl
#limits 512 => example : (List.replicate 600 true).length = 600 :=
  set_option maxRecDepth 18446744073709551616 in rfl
#limits 512 => example : (List.replicate 600 true).length = 600 := by
  set_option maxRecDepth 1 in rfl
#limits 512 => example : (List.replicate 600 true).length = 600 := by
  set_option maxRecDepth 100 in rfl
#limits 512 => example : (List.replicate 600 true).length = 600 :=
  set_option maxRecDepth 1 in rfl
#limits 512 => example : (List.replicate 600 true).length = 600 := by
  set_option maxRecDepth 1 in decide
#limits 512 => example : (List.replicate 600 true).length = 600 ∧ (List.replicate 600 true).length = 600 := by
  constructor
  · set_option maxRecDepth 4096 in rfl
  · rfl
#limits 512 => example (a b : Nat) (h : a = b) : a + 0 = b := by
  set_option maxRecDepth 1 in simp [h]

/-! Type class searches and `simp`. -/

class Deep (n : Nat) where
instance : Deep 0 := ⟨⟩
instance [Deep n] : Deep (n + 1) := ⟨⟩
#limits 1 5 10 11 12 13 14 15 20 30 4294967296 => #synth Deep 3
#limits 10 20 30 4294967296 => #synth Deep 30
#limits 1 5 10 15 20 25 30 60 4294967296 => example (a b : Nat) (h : a = b) : a + 0 = b := by simp [h]
def nest : Nat → Prop → Prop | 0, p => p | n + 1, p => nest n p ∧ p
#limits 20 40 60 80 100 200 4294967296 18446744073709551616 => example (p : Prop) (h : p) : nest 40 p := by simp [nest, h]
#limits 20 40 60 80 100 200 4294967296 => example (p : Prop) (h : p) : nest 40 p := by simp only [nest, h, and_self]
#limits 20 40 60 80 100 200 4294967296 => example (a b : Nat) (h : a = b) : a * 1 + 0 = 1 * b := by rw [Nat.mul_one, h, Nat.one_mul]
