import Std.Tactic.BVDecide
-- env: SLEAN_RUST=Lean.Meta.Tactic.BVDecide.Attr
-- env: SLEAN_RUST=all,-Lean.Elab.ConfigEval.Types
/-!
`bv_decide`'s configuration (`elabBVDecideConfig`, slean-sym's port) runs on slean-elab's shared
engine through slean-core's hook whatever `SLEAN_RUST` switches off: the engine is registered by
`slean_elab::entry_points()` at start-up, not only by `Lean.Elab.ConfigEval.Types`' initializer
port. Before, either switch above aborted on the first `bv_decide` ("the configuration engine was
never registered").
-/

-- spec 002 FR20: every configuration elaborator runs on the shared engine (DEC-12).

example (x : BitVec 8) : x &&& 0 = 0 := by
  bv_decide (config := { timeout := 5, acNf := true })

example (x : BitVec 8) : x ||| 0 = x := by
  bv_decide +acNf

def main : IO Unit := IO.println "bv_decide configurations elaborated"
