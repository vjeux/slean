import Lean
-- env: SLEAN_RUST=none
-- env: SLEAN_RUST=all
/-!
Differential test of `Lean.Elab.WF.GuessLex.solve`, monad-generic, ported as `entry_solve_generic`
(crates/slean-sym/src/elab/pre_definition/wf/guess_lex.rs). Each `SleanElabDecl` declaration is a
Rust entry point (crates/slean-sym/src/selftest.rs): the plain one runs the port on the caller's
dictionary, the `Orig` one calls the generic compiled symbol through lean-calls (Lean's compiled
code under `SLEAN_RUST=none`, the generated entry otherwise). A direct call would be specialized at
its call site, so only these reach the generic code. Both search the same tables of relations
(one row per call, one column per measure) in a `StateM` that logs every evaluated call, and must
agree on the solution and on the log: which calls ran, in which order (the inner loop's `break`,
the outer loop's `continue`, the measure removed once it is chosen).
spec 022 FR10: generic code through dictionaries.
-/
open Lean Elab WF GuessLex

namespace SleanElabDecl
@[extern "l_SleanElabDecl_solve"]
opaque solve {m : Type → Type} {α : Type} [Monad m] (measures : Array α)
    (calls : Array (α → m GuessLexRel)) : m (Option (Array α)) := pure none
@[extern "l_SleanElabDecl_solveOrig"]
opaque solveOrig {m : Type → Type} {α : Type} [Monad m] (measures : Array α)
    (calls : Array (α → m GuessLexRel)) : m (Option (Array α)) := pure none
end SleanElabDecl

/-- Call `i`'s relation at measure `j`, read from the table and logged. -/
def call (table : Array (Array GuessLexRel)) (i : Nat) (j : Nat) :
    StateM (Array String) GuessLexRel := do
  let r := (table[i]?.bind (·[j]?)).getD .no_idea
  modify (·.push s!"{i}@{j}={r}")
  return r

def tables : List (Array (Array GuessLexRel)) := [
  #[],
  #[#[.lt]],
  #[#[.no_idea]],
  #[#[.lt, .no_idea]],
  #[#[.no_idea, .lt, .le], #[.eq, .lt, .no_idea]],
  #[#[.lt, .no_idea], #[.eq, .lt]],
  #[#[.le, .lt, .eq], #[.no_idea, .lt, .lt], #[.lt, .eq, .no_idea]],
  #[#[.eq, .eq], #[.le, .le]],
  #[#[.lt, .eq, .le], #[.le, .lt, .eq], #[.eq, .le, .lt]],
  #[#[.no_idea, .no_idea, .lt], #[.lt, .no_idea, .le], #[.eq, .lt, .no_idea]],
  #[#[.le, .no_idea, .lt, .eq], #[.lt, .le, .no_idea, .le], #[.no_idea, .lt, .le, .lt]]]

def run (port : Bool) (table : Array (Array GuessLexRel)) : String :=
  let width := (table[0]?.map (·.size)).getD 2
  let measures : Array Nat := (List.range width).toArray
  let calls : Array (Nat → StateM (Array String) GuessLexRel) :=
    (List.range table.size).toArray.map (call table)
  let (r, log) := (if port then SleanElabDecl.solve measures calls
    else SleanElabDecl.solveOrig measures calls).run #[]
  s!"{r} {log}"

def main : IO UInt32 := do
  let mut ok := true
  for t in tables do
    let a := run true t
    let b := run false t
    if a != b then
      IO.println s!"{t.map (·.toList)}:\n  port: {a}\n  orig: {b}"
      ok := false
  IO.println (if ok then "ok" else "FAILED")
  return if ok then 0 else 1
