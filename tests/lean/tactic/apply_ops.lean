import Lean
/-!
spec 023 FR107: `Lean.Meta.Tactic.Apply` and `Lean.Meta.Tactic.Constructor`, each function called by its name on
fresh goals of the same types: `apply` with lemmas that need extra arguments, instances and dependent goals, under
every `newGoals` mode, `synthAssignedInstances`, `allowSynthFailures` and `approx`; `applyConst`, `applyN`, `splitAnd`,
`exfalso`, `nthConstructor`, `iffOfEq`, `propext`, `proofIrrelHeq`, `subsingletonElim`, `constructorCore` and
`existsIntro`. Each line has the goal's new value, the new goals with their tags and contexts, or the error.
-/
open Lean Meta Elab

def parseTerm (s : String) : TermElabM Expr := do
  let stx ← match Parser.runParserCategory (← getEnv) `term s with
    | .ok stx => pure stx
    | .error e => throwError e
  let e ← Term.elabTerm stx none
  Term.synthesizeSyntheticMVarsNoPostponing
  instantiateMVars e

def showGoals (g : MVarId) (gs : List MVarId) : MetaM String := do
  let mut out ← g.withContext do
    return s!"assigned: {← ppExpr (← instantiateMVars (mkMVar g))}"
  for g' in gs do
    out := out ++ s!"\n  [{← g'.getTag}] {← ppGoal g'}"
  return out

def case (what : String) (run : MetaM String) : MetaM Unit := do
  let s ← saveState
  let r ← try run catch e => pure s!"error {← e.toMessageData.toString}"
  s.restore
  IO.println s!"{what}: {r}"

/-- A goal of type `t` with tag `main`, in a context with hypotheses `hyps`. -/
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

set_option maxHeartbeats 0

run_meta
  for (hyps, t, term) in applyCases do
    for (cname, cfg) in configs do
      case s!"apply {t} / {term} / {cname}" do
        let g ← (mkGoal hyps t).run'
        g.withContext do showGoals g (← g.apply (← (parseTerm term).run') cfg)
    case s!"applyN {t} / {term}" do
      let g ← (mkGoal hyps t).run'
      g.withContext do showGoals g (← g.applyN (← (parseTerm term).run') 1)

run_meta
  for c in [``Nat.le_refl, ``And.intro, ``rfl, ``True.intro, ``Nat.succ_le_succ] do
    for (hyps, t, _) in applyCases do
      case s!"applyConst {t} / {c}" do
        let g ← (mkGoal hyps t).run'
        g.withContext do showGoals g (← g.applyConst c {})

run_meta
  for (hyps, t) in propGoals do
    let fresh : MetaM MVarId := (mkGoal hyps t).run'
    case s!"splitAnd {t}" do let g ← fresh; showGoals g (← g.splitAnd)
    case s!"exfalso {t}" do let g ← fresh; showGoals g [← g.exfalso]
    for (idx, expected) in [(0, none), (1, none), (0, some 1), (1, some 2), (3, none)] do
      case s!"nthConstructor {t} / {idx} / {expected}" do
        let g ← fresh
        showGoals g (← Lean.MVarId.nthConstructor `ctor idx expected g)
    case s!"iffOfEq {t}" do let g ← fresh; showGoals g [← g.iffOfEq]
    case s!"propext {t}" do let g ← fresh; showGoals g [← g.propext]
    case s!"proofIrrelHeq {t}" do let g ← fresh; return s!"{← g.proofIrrelHeq} {← showGoals g []}"
    case s!"subsingletonElim {t}" do let g ← fresh; return s!"{← g.subsingletonElim} {← showGoals g []}"
    for (cname, cfg) in configs do
      for findAll in [true, false] do
        case s!"constructorCore {t} / {cname} / {findAll}" do
          let g ← fresh
          let (gs, ctors) ← g.constructorCore cfg findAll
          return s!"{ctors} {← showGoals g gs}"
    for w in ["1", "2", "true"] do
      case s!"existsIntro {t} / {w}" do
        let g ← fresh
        g.withContext do showGoals g [← g.existsIntro (← (parseTerm w).run')]

/-! `applyN` and `splitAnd` inside Lean's own code: the theorems a structure gets, and `split`. -/
structure Point where
  (x y z : Nat)
  (h : x = y ∧ y = z)
inductive Tree (α : Type) where
  | leaf (a : α) (n : Fin 3)
  | node (l r : Tree α) (f : Nat → α)
set_option pp.proofs true in
#print Point.mk.inj
set_option pp.proofs true in
#print Point.mk.injEq
#check @Tree.node.inj
#print axioms Tree.node.injEq
theorem split_match (n : Nat) (h : n ≠ 0) : (match n with | 0 => false | _ + 1 => true) = true := by
  split
  · contradiction
  · rfl
theorem split_if (n : Nat) : (if n = 0 then 1 else if n = 1 then 2 else 3) ≠ 0 := by
  split
  next => decide
  next => split <;> decide
#print split_match
#print split_if
