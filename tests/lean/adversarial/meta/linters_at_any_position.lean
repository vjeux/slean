import Lean
open Lean Elab Command Parser
/-!
Positions that a program gives its syntax: any number (spec 002 FR39). The linters go by them, by which of two comes first and which lies in the
other: each is asked about a command and what was found out about it, as if it stood that far down in a file. (`unusedVariables` isn't:
stock Lean goes through all positions from the start and never comes back.)
-/
def movedInfo (at_ : Nat) : SourceInfo → SourceInfo
  | .original l p t e => .original l ⟨p.byteIdx + at_⟩ t ⟨e.byteIdx + at_⟩
  | .synthetic p e c => .synthetic ⟨p.byteIdx + at_⟩ ⟨e.byteIdx + at_⟩ c
  | .none => .none
partial def moved (at_ : Nat) : Syntax → Syntax
  | .node i k as => .node (movedInfo at_ i) k (as.map (moved at_))
  | .atom i s => .atom (movedInfo at_ i) s
  | .ident i r n p => .ident (movedInfo at_ i) r n p
  | .missing => .missing
def movedOf (at_ : Nat) : Info → Info
  | .ofTermInfo i => .ofTermInfo { i with stx := moved at_ i.stx }
  | .ofTacticInfo i => .ofTacticInfo { i with stx := moved at_ i.stx }
  | .ofCommandInfo i => .ofCommandInfo { i with stx := moved at_ i.stx }
  | .ofMacroExpansionInfo i => .ofMacroExpansionInfo { i with stx := moved at_ i.stx, output := moved at_ i.output }
  | i => i
partial def movedTree (at_ : Nat) : InfoTree → InfoTree
  | .context c t => .context c (movedTree at_ t)
  | .node i cs => .node (movedOf at_ i) (cs.map (movedTree at_))
  | t => t
def commands : List String := [
  "example : Nat → Bool → Nat → Option Nat → True := fun zero true succ none => trivial",
  "example (x y : Nat) : x + y = y + x := by\n  have a : x = x := by simp [Nat.mul_comm]\n  have b : y = y := by simp [Nat.mul_assoc]\n  simp [Nat.add_comm, Nat.succ_eq_add_one]",
  "example (p q : Prop) (h : p) (g : q) : p ∧ q := by\n  constructor <;> first | exact h | (exact g; skip) | skip | (skip; skip; skip)",
  "example : True ∧ True := by\n  first | trivial | skip | (first | skip | exact trivial)"]
#eval show CommandElabM Unit from do
  let asked := [`constructorNameAsVariable, `unusedSimpArgs, `unnecessarySeqFocusLinter, `unreachableTacticLinter]
  let linters := (← lintersRef.get).filter fun l => asked.contains (.mkSimple l.name.getString!)
  for c in commands do
    let .ok stx := runParserCategory (← getEnv) `command c | IO.println "no parse"
    let saved ← get
    modify fun s => { s with messages := {}, infoState := { enabled := true } }
    withReader ({ · with fileMap := FileMap.ofString c, snap? := none }) do
      withScope (fun s => { s with opts := s.opts.setBool `Elab.async false }) (elabCommand stx)
      -- (each tree with what it's in, as a command's end puts it there)
      let state := (← get).infoState
      let ctx : ContextInfo := { env := saved.env, fileMap := ← getFileMap, options := {}, ngen := {} }
      let trees := state.trees.map fun t => match t.substitute state.assignment with
        | .context c t => .context c t
        | t => .context (.commandCtx { ctx with env := saved.env }) t
      for at_ in [0, 1000, 2 ^ 63 - 40, 2 ^ 63, 2 ^ 64 - 40, 2 ^ 64, 2 ^ 200] do
        for l in linters do
          modify fun s => { s with messages := {}, infoState := { s.infoState with trees := trees.map (movedTree at_) } }
          withScope (fun s => { s with opts := (s.opts.setBool `linter.all true).setBool `linter.extra.unreachableTactic true }) do
            try l.run (moved at_ stx) catch e => IO.println s!"{l.name} throws {← e.toMessageData.toString}"
          let said ← (← get).messages.toList.mapM fun m =>
            return s!"{m.pos.line}:{m.pos.column} {((← m.data.toString).splitOn "\n").head!.take 60}"
          unless said.isEmpty do IO.println s!"{at_}, {l.name.getString!}: {(c.take 40).toString.quote}: {said}"
    set saved
