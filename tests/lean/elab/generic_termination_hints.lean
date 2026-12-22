import Lean
/-!
spec 023 FR50: `Lean.Elab.elabTerminationHints`, monad-generic, run through the caller's dictionaries.
A call of it in this file is specialized, so it is taken by its name (`evalConst`): in slean that is
the Rust port. It runs in `CommandElabM` and in a `StateT Nat CoreM`, on the suffixes of parsed
definitions and on malformed ones built by hand, under a reference with a position and one without,
and prints the hints, or the exception and its reference.
-/
open Lean Elab Command

universe u
/-- The compiled code of the constant `c`, whose value is `f`. -/
unsafe def codeUnsafe {β : Type u} (f : β) (env : Environment) (c : Name) : β :=
  match env.evalConst NonScalar {} c (checkMeta := false) with
  | .ok g => unsafeCast g
  | .error e => @panic β ⟨f⟩ e
@[implemented_by codeUnsafe]
def code {β : Type u} (f : β) (_env : Environment) (_c : Name) : β := f
macro "compiled% " env:ident f:ident : term => `(@code _ @$f $env ``$f)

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

def show' (what : String) (x : CommandElabM String) : CommandElabM Unit := do
  let r ← try x catch e =>
    pure s!"error {e.getRef.getKind} {e.getRef.getPos?.map (·.byteIdx)} {← e.toMessageData.toString}"
  IO.println s!"{what}: {r}"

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

def runBoth (what : String) (stx : Syntax) : CommandElabM Unit := do
  let env ← getEnv
  let stx : TSyntax ``Parser.Termination.suffix := ⟨stx⟩
  let elabTerminationHints := compiled% env elabTerminationHints
  show' what do return desc (← elabTerminationHints stx)
  -- the same through `StateT Nat CoreM`: other dictionaries, the state threaded through
  let elabTerminationHints := compiled% env elabTerminationHints
  show' s!"StateT {what}" do
    let (h, n) ← liftCoreM ((elabTerminationHints (m := StateT Nat CoreM) stx).run 4)
    return s!"{desc h} {n}"

run_cmd do
  for d in defs do
    let some stx := (← parseCmd d).find? (·.isOfKind ``Parser.Termination.suffix)
      | throwError "no suffix in {d}"
    runBoth d stx
    withRef (.atom (.synthetic ⟨3⟩ ⟨4⟩) "outer") (runBoth s!"{d} (outer ref)" stx)
  for (what, stx) in malformed do
    runBoth what stx
    withRef (.atom (.synthetic ⟨7⟩ ⟨8⟩) "outer") (runBoth s!"{what} (outer ref)" stx)
