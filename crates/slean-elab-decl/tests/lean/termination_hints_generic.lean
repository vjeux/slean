import Lean
-- env: SLEAN_RUST=none
-- env: SLEAN_RUST=all
/-!
Differential test of `Lean.Elab.elabTerminationHints`, monad-generic, ported as
`elab_termination_hints_generic` (crates/slean-elab/src/pre_definition/termination_hint.rs). Each
`SleanElabDecl` declaration is a Rust entry point (crates/slean-elab-decl/src/selftest.rs): the
plain one runs the port on the caller's dictionaries, the `Orig` one calls the generic compiled
symbol through lean-calls (Lean's compiled code under `SLEAN_RUST=none`, the generated entry
otherwise). A direct call would be specialized at its call site, so only these reach the generic
code. Both run from the same state, in `CommandElabM` and in a `StateT Nat CoreM`, on the suffixes
of parsed definitions and on malformed ones built by hand, under a reference with a position and
one without, and must agree on the hints or on the exception and its reference.
spec 022 FR10: generic code through dictionaries.
-/
open Lean Elab Command

namespace SleanElabDecl
@[extern "l_SleanElabDecl_elabTerminationHints"]
opaque elabTerminationHints {m : Type → Type} [Monad m] [MonadError m]
    (stx : TSyntax ``Parser.Termination.suffix) : m TerminationHints := pure .none
@[extern "l_SleanElabDecl_elabTerminationHintsOrig"]
opaque elabTerminationHintsOrig {m : Type → Type} [Monad m] [MonadError m]
    (stx : TSyntax ``Parser.Termination.suffix) : m TerminationHints := pure .none
end SleanElabDecl

def parseCmd (s : String) : CommandElabM Syntax := do
  match Parser.runParserCategory (← getEnv) `command s with
  | .ok stx => pure stx
  | .error e => throwError e

/-- The hints, field by field. -/
def desc (h : TerminationHints) : String :=
  let tb := h.terminationBy?.map fun t =>
    s!"{t.ref.getKind} {t.structural} {t.vars.size} {t.body.raw.getKind} {t.synthetic}"
  let kind : PartialFixpointType → String
    | .partialFixpoint => "partial"
    | .coinductiveFixpoint => "coinductive"
    | .inductiveFixpoint => "inductive"
  let pf := h.partialFixpoint?.map fun p =>
    s!"{p.ref.getKind} {p.term?.map (·.raw.getKind)} {kind p.fixpointType}"
  let db := h.decreasingBy?.map fun d => s!"{d.ref.getKind} {d.tactic.raw.getKind}"
  s!"{h.ref.getKind} {h.terminationBy??.map (·.getKind)} {tb} {pf} {db} {h.extraParams} \
    {h.warnIfRedundant}"

/-- Runs `run true` (the port) and `run false` (the original) from the same state; their results
or exceptions (with their references) must agree. -/
def same (what : String) (run : Bool → CommandElabM String) : CommandElabM Bool := do
  let s ← get
  let go (port : Bool) : CommandElabM String := do
    try run port catch e =>
      pure s!"error {e.getRef.getKind} {e.getRef.getPos?.map (·.byteIdx)} \
        {← e.toMessageData.toString}"
  let a ← go true
  set s
  let b ← go false
  set s
  if a == b then return true
  IO.println s!"{what}:\n  port: {a}\n  orig: {b}"
  return false

def defs : List String := [
  "def f (n : Nat) : Nat := n",
  "def f (n : Nat) : Nat := n termination_by n",
  "def f (n : Nat) : Nat := n termination_by structural n",
  "def f : Nat → Nat := fun n => n termination_by x => x",
  "def f : Nat → Nat → Nat := fun n m => n termination_by structural x _ => x",
  "def f (n : Nat) : Nat := n termination_by => n",
  "def f (n : Nat) : Nat := n termination_by structural => n",
  "def f (n : Nat) : Nat := n termination_by?",
  "def f (n : Nat) : Nat := n decreasing_by simp",
  "def f (n : Nat) : Nat := n termination_by n decreasing_by all_goals simp",
  "def f (n : Nat) : Nat := n termination_by? decreasing_by omega",
  "def f (n : Nat) : Nat := n partial_fixpoint",
  "def f (n : Nat) : Nat := n partial_fixpoint monotonicity sorry",
  "def f (n : Nat) : Prop := True inductive_fixpoint",
  "def f (n : Nat) : Prop := True coinductive_fixpoint monotonicity id decreasing_by simp"]

def atom (s : String) : Syntax := .atom .none s

/-- Malformed suffixes: a terminator of the wrong kind, too many of them, a `decreasing_by` of the
wrong kind, the wrong node kind, and a missing suffix. -/
def malformed : List (String × Syntax) := [
  ("wrong termination kind",
    mkNode ``Parser.Termination.suffix #[mkNullNode #[atom "x"], mkNullNode]),
  ("two terminations",
    mkNode ``Parser.Termination.suffix #[mkNullNode #[atom "x", atom "y"], mkNullNode]),
  ("wrong decreasing_by kind",
    mkNode ``Parser.Termination.suffix #[mkNullNode, mkNullNode #[atom "y"]]),
  ("not a suffix", mkNode `foo #[mkNullNode, mkNullNode]),
  ("missing", .missing)]

def runBoth (what : String) (stx : Syntax) : CommandElabM Bool := do
  let stx : TSyntax ``Parser.Termination.suffix := ⟨stx⟩
  let a ← same what fun port => do
    return desc (← if port then SleanElabDecl.elabTerminationHints stx
      else SleanElabDecl.elabTerminationHintsOrig stx)
  -- the same through `StateT Nat CoreM`: other dictionaries, the state threaded through
  let b ← same s!"StateT {what}" fun port => do
    let (h, n) ← liftCoreM ((if port then
        SleanElabDecl.elabTerminationHints (m := StateT Nat CoreM) stx
      else SleanElabDecl.elabTerminationHintsOrig (m := StateT Nat CoreM) stx).run 4)
    return s!"{desc h} {n}"
  return a && b

def tests : CommandElabM Bool := do
  let mut ok := true
  let mut found := 0
  for d in defs do
    let cmd ← parseCmd d
    match cmd.find? (·.isOfKind ``Parser.Termination.suffix) with
    | some stx =>
      found := found + 1
      ok := (← runBoth d stx) && ok
      ok := (← withRef (.atom (.synthetic ⟨3⟩ ⟨4⟩) "outer") (runBoth s!"{d} (outer ref)" stx)) && ok
    | none => IO.println s!"no suffix in {d}"; ok := false
  for (what, stx) in malformed do
    ok := (← runBoth what stx) && ok
    ok := (← withRef (.atom (.synthetic ⟨7⟩ ⟨8⟩) "outer") (runBoth s!"{what} (outer ref)" stx)) && ok
  if found != defs.length then
    IO.println s!"suffixes found: {found} of {defs.length}"
    ok := false
  return ok

unsafe def main : IO UInt32 := do
  initSearchPath (← findSysroot)
  enableInitializersExecution
  let env ← importModules #[{ module := `Lean }] {} (loadExts := true)
  let ctx : Command.Context :=
    { fileName := "<elab-decl-selftest>", fileMap := default, snap? := none, cancelTk? := none }
  let r ← ((tests ctx).run' (Command.mkState env {} {})).toIO'
  match r with
  | .ok ok =>
    IO.println (if ok then "ok" else "FAILED")
    return if ok then 0 else 1
  | .error e =>
    IO.println s!"FAILED: exception {← e.toMessageData.toString}"
    return 1
