-- spec 014 FR15, FR29, FR78: a projection index past any structure's fields, past 32 bits too, is an
-- invalid projection, in a query and in a declaration, and one that a reduction makes is given back,
-- all as the reference has it.
import Lean
open Lean Meta

structure P where
  a : Nat
  b : Nat

def p : Expr := mkApp2 (mkConst ``P.mk) (mkRawNatLit 7) (mkRawNatLit 9)

def answer (r : Except Kernel.Exception Expr) : MetaM MessageData := do
  match r with
  | .ok t => return m!"{t}"
  | .error e => return m!"error {e.toMessageData {}}"

run_meta do
  for idx in [0, 1, 2, 4294967295, 4294967296, 4294967297] do
    let e := mkProj ``P idx p
    logInfo m!"check {idx}: {← answer (Kernel.check (← getEnv) {} e)}"
    logInfo m!"whnf {idx}: {← answer (Kernel.whnf (← getEnv) {} e)}"
    let beta := mkApp (.lam `x (mkConst ``P) (mkProj ``P idx (.bvar 0)) .default) p
    logInfo m!"whnf beta {idx}: {← answer (Kernel.whnf (← getEnv) {} beta)}"

run_meta do
  let value := mkProj ``P 4294967296 p
  let d := Declaration.defnDecl { name := `bad, levelParams := [], type := mkConst ``Nat, value, hints := .opaque, safety := .safe }
  try addDecl d catch e => logInfo m!"bad: {e.toMessageData}"
