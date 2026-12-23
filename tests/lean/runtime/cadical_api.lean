-- min-lean: 4.36.0 (the module is new there)
import Lean.Cadical.Internal

/-! Lean's in-process CaDiCaL bindings (`Lean.Cadical.Internal`, src/runtime/cadical.cpp) through
the IR interpreter: every `@[extern]` slean-cadical ports over cadical-sys's CaDiCaL 2.1.2
(spec 028 DEC-3), with the answers Lean's own binding gives. What prints CaDiCaL's messages
(`usage`, `statistics`, `lookahead`'s `c ...` lines) is left out: slean's CaDiCaL is built `QUIET`. -/

open Lean.Cadical.Internal

def runApi : IO Unit := do
  IO.println s!"signature: {signature}"
  IO.println s!"options: {Solver.isValidOption "phase"} {Solver.isValidOption "nosuch"} {Solver.isPreprocessingOption "elim"} {Solver.isValidLongOption "--phase=0"} {Solver.isValidConfiguration "unsat"} {Solver.isValidConfiguration "nosuch"}"
  let s ← Solver.new
  IO.println s!"fresh: state {← s.state} status {(← s.status).toInt32} vars {← s.vars}"
  IO.println s!"configure: {← s.configure "plain"} set: {← s.set "phase" 0} get: {← s.get "phase"} long: {← s.setLongOption "--seed=7"} get seed: {← s.get "seed"}"
  IO.println s!"limits: {← s.isValidLimit "conflicts"} {← s.limit "conflicts" 1000} {← s.isValidLimit "nosuch"}"
  -- (x1 ∨ x2) ∧ ¬x1 ∧ (x2 ∨ x3 ∨ ¬x4)
  s.clause #[1, 2]
  s.add (-1); s.add 0
  s.clause #[2, 3, -4]
  s.resize 6
  s.freeze 3
  IO.println s!"loaded: vars {← s.vars} inconsistent {← s.inconsistent} frozen 3 {← s.frozen 3} frozen 4 {← s.frozen 4}"
  s.melt 3
  s.phase 3
  let r ← s.solve
  IO.println s!"solve: {(r).toInt32} status {(← s.status).toInt32} state {← s.state}"
  IO.println s!"model: {← s.val 1} {← s.val 2} fixed 1: {← s.fixed 1} active {← s.active} irredundant {← s.irredundant} redundant {← s.redundant}"
  IO.println s!"flippable 3: {← s.flippable 3}"
  s.unphase 3
  s.assume 1
  let r ← s.solve
  IO.println s!"assume 1: {r.toInt32} failed 1: {← s.failed 1}"
  s.conclude
  s.resetAssumptions
  s.constrain (-2); s.constrain 0
  let r ← s.solve
  IO.println s!"constrain ¬x2: {r.toInt32} constraint failed: {← s.constraintFailed}"
  s.resetConstraint
  let r ← s.simplify 1
  IO.println s!"simplify: {r.toInt32}"
  s.optimize 0
  s.terminate
  let t ← Solver.new
  t.clause #[1]
  t.clause #[-1]
  IO.println s!"contradiction: {(← t.solve).toInt32} inconsistent {← t.inconsistent}"

#eval runApi
