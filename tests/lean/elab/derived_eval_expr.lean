import Lean
/-!
spec 002 FR17: `declare_config_elab`'s derived `EvalExpr` instances (lean-derive's, config_eval's
reader over each configuration's descriptor) evaluate a configuration given as a term: a
definition unfolds to its constructor and each field evaluates through its own instance; a term
that reduces to no constructor is the reader's error.
-/
def myDecideCfg : Lean.Parser.Tactic.DecideConfig := { kernel := true }
example : 2 + 2 = 4 := by decide (config := myDecideCfg)

def myOmegaCfg : Lean.Meta.Omega.OmegaConfig := { splitDisjunctions := false }
example (x : Nat) (h : x < 3) : x < 4 := by omega (config := myOmegaCfg)

def mySimpCfg : Lean.Meta.Simp.Config := { zeta := false, maxSteps := 1000 }
example : (fun x => x) 1 = 1 := by simp (config := mySimpCfg)

axiom someCfg : Lean.Parser.Tactic.DecideConfig
example : 2 + 2 = 4 := by decide (config := someCfg)

def myRwCfg : Lean.Meta.Rewrite.Config := { transparency := .reducible }
example (a b : Nat) (h : a = b) : b = a := by rw (config := myRwCfg) [h]
