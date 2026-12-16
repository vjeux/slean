import Lean
open Lean Meta Elab Tactic

/-! `Sym.Simp.evalGround` used as a simproc value (`post := Sym.Simp.evalGround`): the file's
compiled code calls the private `evalGroundCore._redArg`, slean-sym's entry, on ground
arithmetic of the builtin types. Goals the simproc does not close show what it rewrote. -/

-- spec 002 FR3: each entry keeps its compiled ABI, so a compiled caller reaches the Rust port.

elab "ground_simp" : tactic => do
  let methods : Sym.Simp.Methods := { post := Sym.Simp.evalGround }
  liftMetaTactic1 fun mvarId => Sym.SymM.run do
    let mvarId ← Sym.preprocessMVar mvarId
    (← Sym.simpGoal mvarId methods).toOption

example : (2 + 3) * 4 - 1 = 19 := by ground_simp
example : (17 / 5) + (17 % 5) + 2 ^ 10 = 1029 := by ground_simp
example : Nat.gcd 12 18 = 6 := by ground_simp
example : (-7 : Int) * 3 + 2 = -19 := by ground_simp
example : Int.tdiv (-7) 2 = -3 := by ground_simp
example : (0xF0#8 &&& 0x3C#8) ||| 0x01#8 = 0x31#8 := by ground_simp
example : (5#4 + 14#4) = 3#4 := by ground_simp
example : (250 : UInt8) + 10 = 4 := by ground_simp
example : ((3 : Fin 5) + 4) = 2 := by ground_simp

/-- error: unsolved goals
x : Nat
⊢ x + 5 = 7 -/
#guard_msgs in
example (x : Nat) : x + (2 + 3) = 7 := by ground_simp
