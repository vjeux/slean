import Std.Tactic.BVDecide
/-! `bv_decide`'s `(config := …)` and `+flag` options, elaborated by `elabBVDecideConfig`
(`declare_config_elab`, Lean/Meta/Tactic/BVDecide/Attr.lean): valid keys, a wrong value type and
an unknown key. -/

-- spec 002 FR20: every configuration elaborator runs on the shared engine (DEC-12).

example (x : BitVec 8) : x &&& 0 = 0 := by
  bv_decide (config := { timeout := 5, acNf := true })

example (x : BitVec 8) : x ||| 0 = x := by
  bv_decide +acNf -embeddedConstraintSubst

example (x : BitVec 8) : x &&& 0 = 0 := by
  bv_decide (config := { timeout := true })

example (x : BitVec 8) : x &&& 0 = 0 := by
  bv_decide (config := { notAField := 1 })

example (x : BitVec 8) : x &&& 0 = 0 := by
  bv_decide +notAFlag
