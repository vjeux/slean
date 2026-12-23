import Lean
/-!
spec 027 FR20, FR27: `Meta` and `simp` compute a power or a shift of literals as Lean's runtime does where `exponentiation.threshold`
and `shiftLeft.threshold` allow it, `0 <<< n` for any `n`. They leave an exponent or a shift past 32 bits, with a warning, whatever
the options say: the runtime would end the process.
-/

section
set_option exponentiation.threshold 100000000000000000000
example : 1 ^ 4294967296 = 1 := by decide
example : 1 ^ 18446744073709551616 = 1 := by simp only [Nat.reducePow]
example : 0 ^ 18446744073709551616 = 0 := by simp only [Nat.reducePow]
example : (1 : Int) ^ 18446744073709551616 = 1 := by simp only [Int.reducePow]
example : (0 : Int) ^ 4294967297 = 0 := by simp only [Int.reducePow]
example (x : Nat) : x + 1 ^ 4294967296 = x + 1 := by rfl
example : (-2 : Int) ^ 5 = -32 := by simp only [Int.reducePow]
example : (-2 : Int) ^ 6 = 64 := by simp only [Int.reducePow]
example : (6 ^ 100000) % 7 = 1 := by simp only [Nat.reducePow, Nat.reduceMod]
example : 2 ^ 100000 = 4 ^ 50000 := by simp only [Nat.reducePow]
example : Nat.powMod 1 18446744073709551616 0 = 1 := by simp only [Nat.reducePowMod]
example : Nat.powMod 3 100000 0 = 3 ^ 100000 := by simp only [Nat.reducePowMod, Nat.reducePow]
example : Nat.powMod 7 123456789012345678901234567890 1000007 = 432884 := by simp only [Nat.reducePowMod]
end

/-! A threshold of 0 allows the exponent 0 alone. -/
section
set_option exponentiation.threshold 0
example : 5 ^ 0 = 1 := by simp only [Nat.reducePow]
example : 5 ^ 1 = 5 := by simp only [Nat.reducePow]
example : 2 ^ 3 = 8 := by decide
end

example : 0 <<< 18446744073709551616 = 0 := by rfl
example : 1 <<< 2147483648 = 2 <<< 2147483647 := by rfl
example : (1 <<< 2147483648) >>> 2147483648 = 1 := by decide
example : (0#8) <<< 4294967296 = 0#8 := by decide

/-! Past 32 bits: in a process of its own, which goes on. (`decide` unfolds a power it may not compute: `3 ^ 4294967296` once, to
the power of 4294967295, which takes Lean a minute.) -/

#eval show IO Unit from do
  for (option, statement, tactic) in [
      ("", "1 <<< 4294967296 = 0", "decide"),
      ("", "1 <<< 18446744073709551616 = 0", "rfl"),
      ("", "(1#8) <<< 4294967296 = 0#8", "decide"),
      ("", "3 ^ 4294967296 = 0", "decide"),
      ("set_option exponentiation.threshold 5000000000 in\n", "3 ^ 4900000000 = 0", "decide"),
      ("set_option exponentiation.threshold 5000000000 in\n", "3 ^ 4294967296 = 0", "simp only [Nat.reducePow]"),
      ("set_option exponentiation.threshold 5000000000 in\n", "(-3 : Int) ^ 4294967297 = 0", "simp only [Int.reducePow]"),
      ("set_option exponentiation.threshold 5000000000 in\n", "Nat.powMod 3 4294967296 0 = 0", "simp only [Nat.reducePowMod]")] do
    IO.FS.writeFile "powers_and_shifts_child.lean" s!"{option}example : {statement} := by {tactic}\n#print \"goes on\"\n"
    let out ← IO.Process.output { cmd := (← IO.appPath).toString, args := #["powers_and_shifts_child.lean"] }
    IO.println s!"{statement} by {tactic}: exit code {out.exitCode}\n{out.stdout}{out.stderr}"
  IO.FS.removeFile "powers_and_shifts_child.lean"
