import Lean
/-!
spec 002 FR17: the `EvalTerm` instances `ensure_eval_term_expr_instances` derives for
TransparencyMode, Occurrences and EtaStructMode (ApplyNewGoals has no tactic syntax) (Lean.Elab.ConfigEval.
MetaInstances; lean-derive's, config_eval's term reader over each type's descriptor): a
configuration field given as a constructor is read without elaboration, an unknown constructor
falls back to the elaborator's error.
-/
example (a b : Nat) (h : a = b) : b = a := by rw (config := { transparency := .instances }) [h]
example (a b : Nat) (h : a = b) : a + a = b + a := by rw (config := { occs := .pos [1] }) [h]
example : (fun x : Nat => x) 1 = 1 := by simp (config := { etaStruct := .notClasses })
example (a b : Nat) (h : a = b) : b = a := by rw (config := { transparency := .bogus }) [h]
