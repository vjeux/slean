import Lean
open Lean Elab Command
example (a b : Nat) (h : a = b) : b = a := by simp [h]
theorem warned (n : Nat) : True := by trivial
theorem both (p q : Prop) (hp : p) (hq : q) : p ∧ q := by constructor <;> assumption
run_cmd logInfo m!"{(← attributeMapRef.get).size} {(← persistentEnvExtensionsRef.get).size} {(← inheritedTraceOptions.get).size} {(← lintersRef.get).size}"
#check zzz
#print axioms both
