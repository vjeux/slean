/-! The simp/dsimp configuration elaborators (elabSimpConfigCore, elabSimpConfigCtxCore,
elabDSimpConfigCore and the shared elabSimpConfigAux): options, `config := …`, user options and
their errors. -/

example (x : Nat) (h : x = 2) : x + 0 = 2 := by simp (config := { zeta := false }) [h]
example : (1 : Nat) + 1 = 2 := by simp +arith
example (x : Nat) (h : x = 2) : x = 2 := by simp (maxSteps := 100) [h]
example : True := by simp (userConfig := {})
example : True := by simp (user := 1)
example : True := by simp +user.unknownOption
example (x : Nat) : x + 0 = x := by dsimp (config := { zeta := true })
example (x : Nat) : x + 0 = x := by dsimp +zeta -beta
example : True := by dsimp (userConfig := {})
example : True := by simp (config := { zeta := 1 })
example (x : Nat) (h : x = 2) : x = 2 := by simp_all (config := { maxDischargeDepth := 1 })
example (p : Prop) (h : p) : p := by simp? (contextual := true) [h]
