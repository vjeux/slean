import Lean
/-!
The simplifier's local-function occurrence information (spec 023 FR71): with the trace option
`trace.Compiler.simp.inline.info` on (an unregistered class, so set in the scope's options rather
than with `set_option`), the simplifier prints `FunDeclInfoMap.format`, one `binder ↦ repr info`
line per local function, under the name the last step gave it. The lines are in the order of a hash
map keyed by generated numbers, which may differ (spec 001 DEC-9), so each step's are sorted here.
-/
open Lean Elab Command in
#eval show CommandElabM Unit from do
  withScope (fun s => { s with
      opts := (s.opts.setBool `trace.Compiler.simp.inline.info true).setBool `Elab.async false }) do
    elabCommand (← `(def f (n : Nat) : Nat :=
      let g := fun x => x + n
      let h := fun x => x * 2
      let k := fun (p : Nat → Nat) => p n + 1
      g (h n) + h (g 1) + g 2 + k h))
  let messages ← modifyGet fun s => (s.messages.toList, { s with messages := {} })
  for msg in messages do
    let mut infos := #[]
    for line in (← msg.toString).splitOn "\n" do
      if line.contains '↦' then
        infos := infos.push line
      else
        for info in infos.qsort (· < ·) do IO.println info
        infos := #[]
        IO.println line
