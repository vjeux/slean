import Std.Tactic.BVDecide
/-! `bv_decide`'s configuration options through `elabBVDecideConfig` (`declare_config_elab`,
Lean/Meta/Tactic/BVDecide/Attr.lean): every option kind, the
whole-structure `config` key, enum values, errors, and `recover` (an error thrown, not logged,
under `first`). -/

-- spec 002 FR20: every configuration elaborator runs on the shared engine (DEC-12).

open Lean.Elab.Tactic.BVDecide

-- item syntax
example (x : BitVec 8) : x &&& 0 = 0 := by
  bv_decide (timeout := 3)

-- enum field through the structure instance (the `config` key)
example (x : BitVec 8) : x &&& 0 = 0 := by
  bv_decide (config := { solverMode := .counterexample })

-- enum item
example (x : BitVec 8) : x &&& 0 = 0 := by
  bv_decide (solverMode := .default)

-- unknown constructor
example (x : BitVec 8) : x &&& 0 = 0 := by
  bv_decide (solverMode := .bogus)

-- unknown constructor inside the structure
example (x : BitVec 8) : x &&& 0 = 0 := by
  bv_decide (config := { solverMode := .bogus })

-- a big Nat and several flags
example (x : BitVec 8) : x &&& 0 = 0 := by
  bv_decide -fixedInt -enums -structures (maxSteps := 2000000000)

-- a config constant
def myCfg : BVDecideConfig := { timeout := 7, acNf := true }

example (x : BitVec 8) : x &&& 0 = 0 := by
  bv_decide (config := myCfg)

-- a config expression
example (x : BitVec 8) : x &&& 0 = 0 := by
  bv_decide (config := { myCfg with trimProofs := false })

-- config then flag
example (x : BitVec 8) : x ||| 0 = x := by
  bv_decide (config := { timeout := 5 }) +acNf

-- flag then config (the later one wins)
example (x : BitVec 8) : x ||| 0 = x := by
  bv_decide +acNf (config := { acNf := false })

-- text LRAT, untrimmed
example (x y : BitVec 8) : x + y = y + x := by
  bv_decide (config := { trimProofs := false, binaryProofs := false })

-- uf, cegarRounds (of constants: before Lean v4.36.0 the error lists `f x` and `f y` in the order of their hashes)
opaque f : BitVec 4 → BitVec 4
opaque x : BitVec 4
opaque y : BitVec 4
example (h : x = y) : f x = f y := by
  bv_decide (config := { uf := true, cegarRounds := 3 })

-- wrong types
example (x : BitVec 8) : x &&& 0 = 0 := by
  bv_decide (timeout := "x")

example (x : BitVec 8) : x &&& 0 = 0 := by
  bv_decide (acNf := 3)

example (x : BitVec 8) : x &&& 0 = 0 := by
  bv_decide (config := 5)

-- negative Nat
example (x : BitVec 8) : x &&& 0 = 0 := by
  bv_decide (timeout := -1)

-- a flag on a Nat field
example (x : BitVec 8) : x &&& 0 = 0 := by
  bv_decide +timeout

-- an unknown flag without recover: `first` throws, so `skip` runs
example (x : BitVec 8) : x &&& 0 = 0 := by
  first | bv_decide +notAFlag | skip

-- an unknown item without recover
example (x : BitVec 8) : x &&& 0 = 0 := by
  first | bv_decide (notAField := 1) | skip

-- bv_normalize and bv_decide? with options
example (x : BitVec 8) : x &&& 0 = 0 := by
  bv_normalize (config := {acNf := true, shortCircuit := true})

example (x : BitVec 8) : x ||| 0 = x := by
  bv_normalize +notAFlag

-- grind mode
example (x : BitVec 8) : x &&& 0 = 0 := by
  grind -hom =>
    bv_decide -fixedInt (maxSteps := 100)

example (x : BitVec 8) : x &&& 0 = 0 := by
  grind -hom =>
    bv_decide +notAFlag

example (x : BitVec 8) : x &&& 0 = 0 := by
  sym =>
    bv_normalize (acNf := true)
