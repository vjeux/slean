import Lean
/-!
Differential test of the safe ports of `Lean.Meta.Tactic.Apply` and `Lean.Meta.Tactic.Constructor`
(crates/slean-tactic/src/meta/tactic/{apply,constructor}.rs). Each `SleanTactic` declaration is a
Rust entry point (crates/slean-tactic/src/selftest.rs) running the port; its counterpart is the
Lean function called by name, which reaches the port through its generated entry. Both run from the same state on fresh goals: `apply` with lemmas that
need extra arguments, instance arguments, dependent goals, every `newGoals` mode,
`synthAssignedInstances`, `allowSynthFailures` and `approx`, failures (the error message is
compared), `applyConst`, `applyN`, `splitAnd`, `exfalso`, `nthConstructor`, `iffOfEq`, `propext`,
`proofIrrelHeq`, `subsingletonElim`, `constructor` and `existsIntro`. Their results (the new
goals with their contexts and tags, the assignment of the goal) and exceptions must agree.
-/
open Lean Meta Elab

namespace SleanTactic
@[extern "l_SleanTactic_apply"]
opaque apply (g : MVarId) (e : Expr) (cfg : ApplyConfig) : MetaM (List MVarId) := pure []
@[extern "l_SleanTactic_applyConst"]
opaque applyConst (g : MVarId) (c : Name) (cfg : ApplyConfig) : MetaM (List MVarId) := pure []
@[extern "l_SleanTactic_applyN"]
opaque applyN (g : MVarId) (e : Expr) (n : Nat) (approx : Nat) : MetaM (List MVarId) := pure []
@[extern "l_SleanTactic_splitAnd"]
opaque splitAnd (g : MVarId) : MetaM (List MVarId) := pure []
@[extern "l_SleanTactic_exfalso"]
opaque exfalso (g : MVarId) : MetaM MVarId := pure g
@[extern "l_SleanTactic_nthConstructor"]
opaque nthConstructor (name : Name) (idx : Nat) (expected : Option Nat) (g : MVarId) :
    MetaM (List MVarId) := pure []
@[extern "l_SleanTactic_iffOfEq"]
opaque iffOfEq (g : MVarId) : MetaM MVarId := pure g
@[extern "l_SleanTactic_propext"]
opaque propext (g : MVarId) : MetaM MVarId := pure g
@[extern "l_SleanTactic_proofIrrelHeq"]
opaque proofIrrelHeq (g : MVarId) : MetaM Bool := pure false
@[extern "l_SleanTactic_subsingletonElim"]
opaque subsingletonElim (g : MVarId) : MetaM Bool := pure false
@[extern "l_SleanTactic_constructorCore"]
opaque constructorCore (g : MVarId) (cfg : ApplyConfig) (findAll : Nat) :
    MetaM (List MVarId × Array Name) := pure ([], #[])
@[extern "l_SleanTactic_existsIntro"]
opaque existsIntro (g : MVarId) (w : Expr) : MetaM MVarId := pure g
end SleanTactic

def parseTerm (s : String) : TermElabM Expr := do
  let stx ← match Parser.runParserCategory (← getEnv) `term s with
    | .ok stx => pure stx
    | .error e => throwError e
  let e ← Term.elabTerm stx none
  Term.synthesizeSyntheticMVarsNoPostponing
  instantiateMVars e

/-- The goals with their tags and contexts, and the original goal's assignment. -/
def showGoals (g : MVarId) (gs : List MVarId) : MetaM String := do
  -- In the goal's context: its hypotheses print by name (fresh free variable ids differ
  -- between the two runs, as `restore` keeps the name generator).
  let mut out ← g.withContext do
    return s!"assigned: {← ppExpr (← instantiateMVars (mkMVar g))}"
  for g' in gs do
    out := out ++ s!"\n[{← g'.getTag}] {← ppGoal g'}"
  return out

def same (what : String) (run : Bool → MetaM String) : MetaM Bool := do
  let s ← saveState
  let go (port : Bool) : MetaM String := do
    try run port catch e => pure s!"error {← e.toMessageData.toString}"
  let a ← go true
  s.restore
  let b ← go false
  s.restore
  if a == b then return true
  IO.println s!"{what}:\n  port: {a}\n  lean: {b}"
  return false

/-- A goal of type `t` (parsed), with tag `main`, in a context with hypotheses `hyps`. -/
def mkGoal (hyps : List (String × String)) (t : String) : TermElabM MVarId := do
  let rec go : List (String × String) → TermElabM Expr
    | [] => parseTerm t
    | (n, ty) :: rest => do
      let ty ← parseTerm ty
      withLocalDeclD n.toName ty fun x => do mkForallFVars #[x] (← go rest)
  let ty ← go hyps
  let g := (← mkFreshExprMVar (some ty) .syntheticOpaque `main).mvarId!
  let (_, g) ← g.introNP hyps.length
  return g

/-- Goals and the terms `apply` is tried with (terms elaborate in the goal's context). -/
def applyCases : List (List (String × String) × String × String) := [
  ([], "1 = 1", "@rfl Nat 1"),
  ([], "1 = 1", "@Eq.refl"),
  ([], "∀ n : Nat, n + 0 = n", "Nat.add_zero"),
  ([], "2 ≤ 5", "@Nat.le_trans"),
  ([("h₁", "1 ≤ 2"), ("h₂", "2 ≤ 3")], "1 ≤ 3", "@Nat.le_trans"),
  ([], "True ∧ True", "@And.intro"),
  ([], "∃ n : Nat, n = 2", "@Exists.intro"),
  ([], "(1 : Nat) + 1 = 2", "@Eq.mpr"),
  ([], "1 = 2", "@rfl Nat 1"),
  ([], "Inhabited Nat", "@Inhabited.mk"),
  ([("x", "Nat"), ("y", "Nat")], "x + y = y + x", "Nat.add_comm"),
  ([], "List.length ([] : List Nat) = 0", "@List.length_nil"),
  ([], "(0 : Nat) < 1", "@Nat.lt_of_lt_of_le"),
  ([], "Nat", "@Nat.succ"),
  ([("p", "Prop"), ("q", "Prop"), ("hp", "p"), ("hq", "q")], "p ∧ q", "@And.intro"),
  ([("α", "Type"), ("inst", "Inhabited α")], "α", "@Inhabited.default"),
  ([], "Decidable (1 = 1)", "@instDecidableEqNat"),
  ([], "(3 : Int) = 3", "@Eq.refl Int")]

def configs : List (String × ApplyConfig) := [
  ("default", {}),
  ("nonDependentOnly", { newGoals := .nonDependentOnly }),
  ("all", { newGoals := .all }),
  ("synthAssignedInstances := false", { synthAssignedInstances := false }),
  ("allowSynthFailures", { allowSynthFailures := true }),
  ("approx := false", { approx := false })]

def propGoals : List (List (String × String) × String) := [
  ([], "True ∧ (1 = 1 ∧ 2 = 2)"),
  ([], "(True ∧ True) ∧ True"),
  ([], "1 = 1"),
  ([], "(1 = 1) = (2 = 2)"),
  ([], "(1 = 1) ↔ (2 = 2)"),
  ([], "HEq (rfl : 1 = 1) (rfl : 1 = 1)"),
  ([], "HEq (1 : Nat) (1 : Nat)"),
  ([("a", "Unit"), ("b", "Unit")], "a = b"),
  ([("a", "Nat"), ("b", "Nat")], "a = b"),
  ([], "Nat"),
  ([], "Option Nat"),
  ([], "∃ n : Nat, n = 1"),
  ([], "Nat × Bool"),
  ([], "(fun x => x) 1 = 1")]

open SleanTactic in
def tests : TermElabM Bool := do
  let mut ok := true
  for (hyps, t, term) in applyCases do
    for (cname, cfg) in configs do
      ok := (← same s!"apply {t} / {term} / {cname}" fun port => do
        let g ← (mkGoal hyps t).run'
        g.withContext do
          let e ← (parseTerm term).run'
          let gs ← if port then apply g e cfg else g.apply e cfg
          showGoals g gs) && ok
    ok := (← same s!"applyN {t} / {term}" fun port => do
      let g ← (mkGoal hyps t).run'
      g.withContext do
        let e ← (parseTerm term).run'
        let gs ← if port then applyN g e 1 1 else g.applyN e 1
        showGoals g gs) && ok
  for c in [``Nat.le_refl, ``And.intro, ``rfl, ``True.intro, ``Nat.succ_le_succ] do
    for (hyps, t, _) in applyCases do
      ok := (← same s!"applyConst {t} / {c}" fun port => do
        let g ← (mkGoal hyps t).run'
        g.withContext do
          let gs ← if port then applyConst g c {} else g.applyConst c {}
          showGoals g gs) && ok
  for (hyps, t) in propGoals do
    let fresh : MetaM MVarId := (mkGoal hyps t).run'
    ok := (← same s!"splitAnd {t}" fun port => do
      let g ← fresh
      let gs ← if port then splitAnd g else g.splitAnd
      showGoals g gs) && ok
    ok := (← same s!"exfalso {t}" fun port => do
      let g ← fresh
      let g' ← if port then exfalso g else g.exfalso
      showGoals g [g']) && ok
    for (idx, expected) in [(0, none), (1, none), (0, some 1), (1, some 2), (3, none)] do
      ok := (← same s!"nthConstructor {t} / {idx} / {expected}" fun port => do
        let g ← fresh
        let gs ← if port then nthConstructor `ctor idx expected g
          else Lean.MVarId.nthConstructor `ctor idx expected g
        showGoals g gs) && ok
    ok := (← same s!"iffOfEq {t}" fun port => do
      let g ← fresh
      let g' ← if port then iffOfEq g else g.iffOfEq
      showGoals g [g']) && ok
    ok := (← same s!"propext {t}" fun port => do
      let g ← fresh
      let g' ← if port then propext g else g.propext
      showGoals g [g']) && ok
    ok := (← same s!"proofIrrelHeq {t}" fun port => do
      let g ← fresh
      let b ← if port then proofIrrelHeq g else g.proofIrrelHeq
      return s!"{b} {← showGoals g []}") && ok
    ok := (← same s!"subsingletonElim {t}" fun port => do
      let g ← fresh
      let b ← if port then subsingletonElim g else g.subsingletonElim
      return s!"{b} {← showGoals g []}") && ok
    for (cname, cfg) in configs do
      for findAll in [true, false] do
        ok := (← same s!"constructorCore {t} / {cname} / {findAll}" fun port => do
          let g ← fresh
          let (gs, ctors) ← if port then constructorCore g cfg (if findAll then 1 else 0)
            else g.constructorCore cfg findAll
          return s!"{ctors} {← showGoals g gs}") && ok
    for w in ["1", "2", "true"] do
      ok := (← same s!"existsIntro {t} / {w}" fun port => do
        let g ← fresh
        g.withContext do
          let w ← (parseTerm w).run'
          let g' ← if port then existsIntro g w else g.existsIntro w
          showGoals g [g']) && ok
  return ok

unsafe def main : IO UInt32 := do
  initSearchPath (← findSysroot)
  -- Notations such as `=` come from parser extensions, loaded with the initializers.
  enableInitializersExecution
  let env ← importModules #[{ module := `Lean }] {} (loadExts := true)
  let (ok, _) ← (MetaM.run' (Term.TermElabM.run' tests)).toIO
    { fileName := "<tactic-selftest>", fileMap := default } { env }
  IO.println (if ok then "ok" else "FAILED")
  return if ok then 0 else 1
