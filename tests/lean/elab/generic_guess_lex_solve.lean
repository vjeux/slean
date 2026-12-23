import Lean
/-!
spec 023 FR50: `Lean.Elab.WF.GuessLex.solve`, monad-generic, run through the caller's dictionary. A
call of it in this file is specialized, so it is taken by its name (`evalConst`): in slean that is the
Rust port. It searches tables of relations (one row per call, one column per measure) in a `StateM`
that logs every evaluated call, and prints the solution and the log: which calls ran, in which order
(the inner loop's `break`, the outer loop's `continue`, the measure removed once it is chosen).
-/
open Lean Elab WF GuessLex

universe u
/-- The compiled code of the constant `c`, whose value is `f`. -/
unsafe def codeUnsafe {β : Type u} (f : β) (env : Environment) (c : Name) : β :=
  match env.evalConst NonScalar {} c (checkMeta := false) with
  | .ok g => unsafeCast g
  | .error e => @panic β ⟨f⟩ e
@[implemented_by codeUnsafe]
def code {β : Type u} (f : β) (_env : Environment) (_c : Name) : β := f
macro "compiled% " env:ident f:ident : term => `(@code _ @$f $env ``$f)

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

run_meta do
  let env ← getEnv
  for table in tables do
    let solve := compiled% env solve
    let width := (table[0]?.map (·.size)).getD 2
    let measures : Array Nat := (List.range width).toArray
    let calls : Array (Nat → StateM (Array String) GuessLexRel) :=
      (List.range table.size).toArray.map (call table)
    let (r, log) := (solve measures calls).run #[]
    IO.println s!"{table.map (·.toList)}: {r} {log}"
