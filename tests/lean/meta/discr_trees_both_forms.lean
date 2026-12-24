import Lean
/-! spec 027 FR66, spec 023 FR40: a term's keys and what a discrimination tree finds for it are worked out by one source,
for Lean's own terms (`mkPath`, `getMatch` and the others called by name) and for the engine's (`simp`, instances). Each term
here goes both ways, and so do patterns with every kind of key. As stock Lean says. -/
open Lean Meta Elab Term

namespace BothForms

def f (n : Nat) : Nat := n
def g (a b : Nat) : Nat := a + b
@[reducible] def red (n : Nat) : Nat := f n
structure Pt where
  x : Nat
  y : Nat → Nat
class Op (α : Type) where
  op : α → α → α
instance : Op Nat := ⟨g⟩
def big : Nat := 36893488147419103232

axiom ax_lit : f 7 = 0
axiom ax_big : f 36893488147419103232 = 1
axiom ax_zero : f Nat.zero = 2
axiom ax_succ (n : Nat) : f (n + 1) = 3
axiom ax_str : f ("abc".length) = 4
axiom ax_fun (h : Nat → Nat) : g (h 0) (h 1) = 5
axiom ax_arrow (p q : Prop) : (p → q) = (¬p ∨ q)
axiom ax_proj (p : Pt) : f p.x = 6
axiom ax_proj_app (p : Pt) (n : Nat) : f (p.y n) = 7
axiom ax_op (a b : Nat) : Op.op a b = g a b
axiom ax_no_index (a : Nat) : g (no_index (f a)) 9 = 8
axiom ax_eta : (fun n => f n) = id
axiom ax_part : g 3 = f
axiom ax_no_index_arrow (p : Nat → Prop) : (∀ n, p (f n)) = p 0

def rules : List Name :=
  [``ax_lit, ``ax_big, ``ax_zero, ``ax_succ, ``ax_str, ``ax_fun, ``ax_arrow, ``ax_proj, ``ax_proj_app, ``ax_op,
   ``ax_no_index, ``ax_eta, ``ax_part, ``ax_no_index_arrow]

def terms : TermElabM (List Expr) := do
  let stx ← [
    ← `(f 7), ← `(f (OfNat.ofNat 7)), ← `(f 8), ← `(f 36893488147419103232), ← `(f 36893488147419103233), ← `(f 0),
    ← `(f Nat.zero), ← `(f (Nat.succ (Nat.succ Nat.zero))), ← `(fun n : Nat => f (n + 1)), ← `(fun n : Nat => f (Nat.succ n)),
    ← `(f "abc".length), ← `(g 1 2), ← `(g 3 9), ← `(g (red 3) 9), ← `(g 3), ← `(red 7), ← `(Op.op 1 2),
    ← `(True → False), ← `(∀ n : Nat, n = n), ← `(fun p : Pt => f p.x), ← `(fun p : Pt => f (p.y 4)), ← `(fun n => f n),
    ← `(f (Pt.mk 1 id).x), ← `(fun n : Nat => f (match n with | 0 => 7 | _ + 1 => 8)), ← `(Type), ← `("a"), ← `(5),
    ← `(fun (a : Nat) (_ : a = 7) => f a)].mapM fun (s : TSyntax `term) => do
      let e ← elabTermAndSynthesize s none
      instantiateMVars e
  return stx

/-- The keys, a variable by its own name: the numbers of generated names are nobody's to rely on. -/
def shown (keys : Array DiscrTree.Key) : MetaM MessageData := do
  return m!"{← keys.mapM fun
    | .fvar x n => return m!"{mkFVar x}/{n}"
    | k => return m!"{k.format}"}"

/-- What the tree finds for `e`, in each of the ways. -/
def found (d : DiscrTree Name) (e : Expr) : MetaM Unit := do
  let ask (what : String) (k : MetaM MessageData) : MetaM Unit := do
    let r ← try k catch ex => do
      match ex with
      | .internal .. => pure m!"stuck"
      | _ => pure ex.toMessageData
    logInfo m!"  {what}: {r}"
  ask "keys" do shown (← DiscrTree.mkPath e)
  ask "keys without arguments" do shown (← DiscrTree.mkPath e true)
  ask "match" do return m!"{← d.getMatch e}"
  ask "with extra" do return m!"{(← d.getMatchWithExtra e).map fun (n, k) => (n, k)}"
  ask "liberal" do
    let (r, n) ← d.getMatchLiberal e
    return m!"{r}, {n}"
  ask "unify" do return m!"{← d.getUnify e}"
  ask "unify, stuck" do withConfig (fun c => { c with isDefEqStuckEx := true }) do return m!"{← d.getUnify e}"

/-- `simp` with every rule, and what it used: the engine looks the term up. -/
def simped (e : Expr) (index : Bool) : MetaM Unit := do
  let mut thms : SimpTheorems := {}
  for r in rules do thms ← thms.addConst r
  let ctx ← Simp.mkContext { index, maxSteps := 1000 } #[thms] (← getSimpCongrTheorems)
  try
    let (r, stats) ← simp e ctx
    let used := stats.usedTheorems.toArray.map fun o => o.key
    logInfo m!"  simp, index := {index}: {r.expr}, by {used}"
  catch _ => logInfo m!"  simp, index := {index}: no progress"

run_elab do
  let mut d : DiscrTree Name := {}
  for r in rules do
    let (_, _, ty) ← forallMetaTelescope (← getConstInfo r).type
    let some (_, lhs, _) := ty.eq? | throwError "an equation"
    let keys ← DiscrTree.mkPath lhs
    logInfo m!"{r}: {keys.map DiscrTree.Key.format}"
    d := d.insertKeyValue keys r
  for e in ← terms do
    logInfo m!"{e}"
    found d e
    simped e true
    simped e false
    -- under its binders, and with metavariables for them
    if e.isLambda then
      lambdaTelescope e fun _ b => do
        logInfo m!" {b}"
        found d b
        simped b true
      let (_, _, b) ← lambdaMetaTelescope e
      logInfo m!" with metavariables"
      found d b
      simped b true

/-! A hypothesis as a rule: its keys name variables, of the context and of the binders that `simp` opens. -/
example (a b : Nat) (h : f a = b) (h' : ∀ n, g n a = f n) : g b (f a) + g (f a) a = g b b + f b := by
  simp only [h, h']

example (P : Nat → Prop) (a : Nat) (h : P 0) : (∀ x, x = 0 → g x a = a → P (g x a) → P (g x a) ∧ x = 0) := by
  simp +contextual

example (p q : Prop) : (p → q → (p ∧ q)) ∧ (q → p ∨ q) := by simp +contextual

example (a b : Nat) : (a = b → f a = f b) ∧ (f a = 3 → f a + 1 = 4) := by
  constructor
  · simp +contextual
  · simp +contextual

/-! Two hypotheses with the same keys: the later one is tried first. -/
example (a : Nat) : f a = 1 → f a = 2 → f a = 2 := by
  intro h h'
  simp only [h]
  trace_state
  rw [h] at h'
  exact h'

/-! Where several hypotheses match, the place that each has in the tree says which is tried first. -/
opaque h : Nat → Nat → Nat
opaque P : Nat → Prop
example : (∀ n, h n n = 1) → (∀ n, h 5 n = 2) → (∀ n, h n 5 = 3) → P (h 5 5) := by
  simp +contextual
  trace_state
  sorry
example (a b : Nat) : h a b = 1 → h b a = 2 → (∀ n, h n b = 3) → (∀ n, h a n = 4) → P (h a b) ∧ P (h b a) := by
  simp +contextual
  trace_state
  sorry
example (a b : Nat) (h' : ∀ n, h n b = 3) :
    h a a = 7 → (∀ n, h b n = 4) → (∀ n, h n a = 5) → P (h b b) ∧ P (h b a) ∧ P (h a a) := by
  simp +contextual [h']
  trace_state
  sorry

/-! A matcher with a metavariable for its discriminant is stuck, and one that hasn't all of its arguments is no
matcher's application (`isMatcherAppCore?`): there is no instance then. -/
def pick (n : Nat) : Nat → Type := match n with | 0 => fun _ => Nat | _ + 1 => fun _ => String
class Has (α : Nat → Type) where val : Nat
instance : Has (fun _ => Nat) := ⟨1⟩
run_elab do
  let n ← mkFreshExprMVar (mkConst ``Nat)
  let some v ← unfoldDefinition? (mkApp (mkConst ``pick) n) | throwError "no definition"
  let part := mkAppN v.getAppFn v.getAppArgs.pop
  for e in [mkApp (mkConst ``Has) v, mkApp (mkConst ``Has) part] do
    match ← trySynthInstance e with
    | .some i => logInfo m!"{i}"
    | .none => logInfo "none"
    | .undef => logInfo "stuck"

/-! A star reads no key, but working one out unfolds a `let` variable, which `simp?` then names. -/
axiom h_zero (a b : Nat) : h a b = 0
axiom h_f_zero (a b : Nat) : h (f a) b = 0
example (y : Nat) : let x := y; h x 1 = 0 := by
  intro x
  simp? [↓h_zero, x]
example (y : Nat) : let x := y; h (f 1) x = 0 := by
  intro x
  simp? [↓h_f_zero, x]
example (y : Nat) : let x := y; h y 1 = 0 := by
  intro x
  simp? [↓h_zero, x]

/-! The lazy trees (`exact?`): an arrow has two arguments there, and a pattern's variables match anything. -/
theorem lazy_rule (p : Nat → Prop) (h : ∀ n, p n → p (f n)) (hp : p 0) : p (f 0) := by
  exact?

end BothForms
