import Lean
/-!
spec 001 FR6 (same traces): `Compiler.elimDeadBranches` traces of `UnreachableBranches.elimDead`,
ported to Rust: "Eliminating ... with" prints the assignment through `repr` of `(String × Value)`
pairs (`Array.repr`'s fill, `Value.toFormat`, choices included), and each alternative the analysis
proves unreachable is "Threw away". The assignment's pairs are in the order of a hash map keyed by
generated numbers, which may differ (spec 001 DEC-9), so they are sorted here.
-/
open Lean Elab Command

def f (b : Bool) (n : Nat) : Nat :=
  let x := if b then 1 else 2
  match x with
  | 0 => n + 10
  | 1 => n + 1
  | _ => n * 3

inductive T where | a | b | c

def mk (n : Nat) : T := if n == 0 then .a else .b

/-- `cmd` run with the trace on: its messages, the pairs of each assignment sorted. -/
def traced (cmd : Syntax) : CommandElabM Unit := do
  withScope (fun s => { s with
      opts := (s.opts.setBool `trace.Compiler.elimDeadBranches true).setBool `Elab.async false }) do
    elabCommand cmd
  let messages ← modifyGet fun s => (s.messages.toList, { s with messages := {} })
  for msg in messages do
    for line in (← msg.toString).splitOn "\n" do
      match line.splitOn "#[(" with
      | [head, pairs] =>
        let pairs := ((pairs.dropEnd 2).copy.splitOn "), (").toArray.qsort (· < ·)
        IO.println s!"{head}#[({"), (".intercalate pairs.toList})]"
      | _ => IO.println line

#eval show CommandElabM Unit from do
  traced (← `(def h (n : Nat) : Nat :=
    match mk n with
    | .a => 1
    | .b => 2
    | .c => 3))

#eval show CommandElabM Unit from do
  traced (← `(def g (b : Bool) (n : Nat) : Nat := f b n + 1))
