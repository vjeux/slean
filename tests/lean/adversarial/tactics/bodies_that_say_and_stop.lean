import Lean
/-!
spec 023 FR46: each tactic, term and declaration that runs tactics of the user's, with a body that ends in each of the ways there are: it says
which goals are left and stops (`done`), fails with words of its own, says something and goes on, leaves goals, or closes them by `sorry`.
Which errors are told, how often and where, and whether the declaration is there with `sorryAx`, goes by who catches the end of the body and
what they take back. A goal that's closed by `sorry` without a word is a file that passes and proves nothing.
-/
open Lean Elab Command

/-- The bodies: `□` stands in for them. -/
def bodies : List String :=
  ["done", "skip", "fail \"no\"", "(trace \"on\"; done)", "(constructor; done)", "exact (by done)", "exact nothing", "sorry", "(first | done | skip)",
   "(try done)", "all_goals done", "stop done"]

/-- What takes them, as declarations. -/
def takers : List String := [
  "theorem t (n : Nat) : n = n ∧ True := by □",
  "theorem t (n : Nat) : n = n ∧ True := by\n  induction n with □",
  "theorem t (n : Nat) : n = n ∧ True := by\n  cases n with □",
  "theorem t (n : Nat) : n = n ∧ True := by\n  induction n with\n  | zero => □\n  | succ n ih => □",
  "theorem t (n : Nat) : n = n ∧ True := by\n  cases n with\n  | _ => □",
  "theorem t (n : Nat) : n = n ∧ True := by\n  constructor\n  · □\n  · □",
  "theorem t (n : Nat) : n = n ∧ True := by\n  constructor\n  case left => □\n  case right => □",
  "theorem t (n : Nat) : n = n ∧ True := by\n  constructor\n  case' left => □\n  all_goals □",
  "theorem t (n : Nat) : n = n ∧ True := by\n  constructor\n  next => □\n  next => □",
  "theorem t (n : Nat) : n = n ∧ True := by constructor <;> □",
  "theorem t (n : Nat) : n = n ∧ True := by constructor; all_goals □",
  "theorem t (n : Nat) : n = n ∧ True := by constructor; any_goals □",
  "theorem t (n : Nat) : n = n ∧ True := by constructor; focus □; all_goals □",
  "theorem t (n : Nat) : n = n ∧ True := by first | □ | □",
  "theorem t (n : Nat) : n = n ∧ True := by try □",
  "theorem t (n : Nat) : n = n ∧ True := by repeat' □",
  "theorem t (n : Nat) : n = n ∧ True := by repeat1' □",
  "theorem t (n : Nat) : n = n ∧ True := by iterate 2 □",
  "theorem t (n : Nat) : n = n ∧ True := by fail_if_success □",
  "theorem t (n : Nat) : n = n ∧ True := by set_option pp.all true in □",
  "theorem t (n : Nat) : n = n ∧ True := by open Nat in □",
  "theorem t (n : Nat) : n = n ∧ True := by unhygienic □",
  "theorem t (n : Nat) : n = n ∧ True := by with_reducible □",
  "theorem t (n : Nat) : n = n ∧ True := by classical □",
  "theorem t (n : Nat) : n = n ∧ True := by show_term □",
  "theorem t (n : Nat) : n = n ∧ True := by\n  have : 1 = 1 := by □\n  exact ⟨rfl, trivial⟩",
  "theorem t (n : Nat) : n = n ∧ True := by\n  suffices True ∧ n = n by □\n  □",
  "theorem t (n : Nat) : n = n ∧ True := by\n  suffices h : True ∧ n = n from by □\n  exact ⟨trivial, rfl⟩",
  "theorem t (n : Nat) : n = n ∧ True := by\n  show True ∧ True\n  □",
  "theorem t (n : Nat) : n = n ∧ True := by\n  refine ⟨?_, by □⟩\n  □",
  "theorem t (n : Nat) : n = n ∧ True := by\n  refine ⟨by □, by □⟩",
  "theorem t (n : Nat) : n = n ∧ True := by\n  by_cases h : n = 0\n  · □\n  · □",
  "theorem t (n : Nat) : n = n ∧ True := by\n  if h : n = 0 then □ else □",
  "theorem t (n : Nat) : n = n ∧ True := by\n  match n with\n  | 0 => □\n  | n + 1 => □",
  "theorem t (n : Nat) : n = n ∧ True := by\n  rcases n with _ | n\n  all_goals □",
  "theorem t (n : Nat) : n = n ∧ True := by\n  obtain ⟨m, h⟩ : ∃ m, m = n := by □\n  exact ⟨rfl, trivial⟩",
  "theorem t (n : Nat) (h : (if n = 0 then 1 else 2) = 1) : n = n ∧ True := by\n  split at h\n  · □\n  · □",
  "theorem t (n : Nat) : n = n ∧ True := by\n  apply And.intro\n  all_goals first | □ | trivial",
  "theorem t (n : Nat) : n = n ∧ True := by\n  calc n = n ∧ True\n    _ ↔ n = n ∧ True := by □",
  "theorem t (n : Nat) : n = n ∧ True :=\n  have h : n = n := calc\n    n = n := by □\n    _ = n := by □\n  ⟨h, trivial⟩",
  "theorem t (n : Nat) : n = n ∧ True := by\n  conv => □",
  "theorem t (n : Nat) : n = n ∧ True := by\n  conv => lhs; tactic => □\n  □",
  "theorem t (n : Nat) : n = n ∧ True := by\n  conv => rhs; tactic' => □\n  □",
  "theorem t (n : Nat) (f : Nat → Nat) (h : n > 0 → f n = n) : f n = n ∧ True := by\n  simp (discharger := □) only [h]",
  "theorem t (n : Nat) : n = n ∧ True := by\n  exists by □",
  "theorem t (n : Nat) : n = n ∧ True := by\n  exact ⟨rfl, show True from by □⟩",
  "theorem t (n : Nat) : n = n ∧ True := by\n  let x := 1; have y : x = 1 := by □\n  □",
  "theorem t (n : Nat) : n = n ∧ True := by\n  rw [show n = n + 0 from by □]\n  □",
  "theorem t (n : Nat) : n = n ∧ True := by\n  grind => □",
  "theorem t (n : Nat) : n = n ∧ True := by\n  grind =>\n    have : 1 = 1 := by □",
  "theorem t (n : Nat) (h : n > 1) : #[1, 2, 3][n]? = none ∨ True := by\n  · □",
  "def t (a : Array Nat) (i : Nat) : Nat := a[i]'(by □)",
  "def t (n : Nat) : Fin (n + 1) := ⟨n, by □⟩",
  "def t : Nat → Nat\n  | 0 => 0\n  | n + 1 => t (n / 2)\ntermination_by n => n\ndecreasing_by □",
  "def t (n : Nat) : Nat := if h : n = 0 then 0 else t (n / 2)\ndecreasing_by all_goals □",
  "def t (n : Nat) : Nat := t (n + 1)\npartial_fixpoint monotonicity by □",
  "instance t : Inhabited (Fin 3) where\n  default := ⟨2, by □⟩",
  "theorem t (n : Nat) : n = n ∧ True := ⟨?a, ?b⟩\nwhere finally\n  case a => □\n  case b => □",
  "theorem t (n : Nat) : n = n ∧ True := by\n  nomatch (by □ : False)",
  "theorem t (n : Nat) (h : p ∨ q) : q ∨ p := by\n  cases h with □",
  "theorem t (n : Nat) (h : n = 0) : n = n ∧ True := by\n  induction n, h using t0 with □",
  "theorem t (xs : List Nat) : xs = xs ∧ True := by\n  induction xs generalizing with □\n  | nil => exact ⟨rfl, trivial⟩",
  "theorem t (n : Nat) : n = n ∧ True := by\n  fun_induction t1 n with □",
  "theorem t (n : Nat) : n = n ∧ True := by\n  fun_cases t1 n with □"]

theorem t0 {motive : (n : Nat) → n = 0 → Prop} (only : motive 0 rfl) : (n : Nat) → (h : n = 0) → motive n h
  | _, rfl => only
def t1 : Nat → Nat
  | 0 => 0
  | n + 1 => t1 n

/-- Elaborates `text` alone, and gives what's told, with the axioms of `t` if it's there by then. -/
def tells (text : String) : CommandElabM String := do
  let stx ← match Parser.runParserCategory (← getEnv) `command text with
    | .error e => return s!"  it doesn't parse: {e}"
    | .ok stx => pure stx
  let map := text.toFileMap
  let before ← get
  -- (a proof that's done on a task tells what it has to elsewhere)
  let scopes := before.scopes.map fun s => { s with opts := Elab.async.set s.opts false }
  set { before with messages := {}, scopes }
  withReader ({ · with fileMap := map, fileName := "t" }) (elabCommandTopLevel stx)
  let mut out := ""
  for m in (← get).messages.toList do
    let said := (← m.data.toString).trimAscii.copy
    let said := (said.splitOn "\n").head!
    out := out ++ s!"  {m.pos.line}:{m.pos.column} {if m.severity == .error then "error" else if m.severity == .warning then "warning" else "info"}: {said}\n"
  let there := (← getEnv).contains `t
  let axioms ← if there then liftCoreM (collectAxioms `t) else pure #[]
  set before
  return out ++ s!"  {if there then s!"there, by {axioms.qsort Name.lt}" else "not there"}"

/-- What's told of `taker` by all bodies: those that it tells the same of together. -/
def ofAll (taker : String) : CommandElabM String := do
  let mut told : Array (String × List String) := #[]
  for b in bodies do
    let said ← tells (taker.replace "□" b)
    match told.findIdx? (·.1 == said) with
    | some i => told := told.modify i fun (s, bs) => (s, bs ++ [b])
    | none => told := told.push (said, [b])
  return "\n".intercalate (told.toList.map fun (s, bs) => s!" {bs}\n{s}")

run_cmd
  for taker in takers do
    IO.println s!"{taker}\n{← ofAll taker}\n"

-- (`repeat` with a body that always succeeds goes on to the step limit, and where it's noticed goes by the steps counted by then)
run_cmd
  for b in bodies do
    unless b ∈ ["skip", "(first | done | skip)", "(try done)", "stop done"] do
      IO.println s!"repeat {b}\n{← tells s!"theorem t (n : Nat) : n = n ∧ True := by repeat {b}"}"
