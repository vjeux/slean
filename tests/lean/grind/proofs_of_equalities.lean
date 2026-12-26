import Lean
/-! The proofs that `grind` reads off its E-graph (spec 027 FR26): each kind of step, the names and metavariables that it takes, and
what it throws. The proofs are printed whole, binders' names included. -/
open Lean Meta Elab Tactic

/-- Runs the tactic; says what it took, and what the proof is. -/
elab "shows " t:tactic : tactic => do
  let goal ← getMainGoal
  let (s, m) := (← getThe Core.State, ← getMCtx)
  evalTactic t
  let (s2, m2) := (← getThe Core.State, ← getMCtx)
  let took := m!"{s2.ngen.idx - s.ngen.idx} names, {s2.nextMacroScope - s.nextMacroScope} scopes, {m2.mvarCounter - m.mvarCounter} metavariables"
  let proof ← instantiateMVars (mkMVar goal)
  -- (`grind` puts its proof into a theorem of its own.)
  let proof ← match proof.getAppFn with
    | .const c us => pure <| (← getConstInfo c).instantiateValueLevelParams! us (allowOpaque := true)
    | _ => pure proof
  logInfo m!"{took}\n{proof}"

set_option pp.explicit true
set_option pp.maxSteps 100000
set_option pp.deepTerms true
set_option pp.proofs true

-- `mkEqTrans` and `mkEqSymm` along a path, from both ends to a term in between
example (a b c d e : Nat) (h1 : b = a) (h2 : b = c) (h3 : d = c) (h4 : d = e) : a = e := by shows grind
-- `mkCongrArg`, `mkCongr`, `mkCongrFun`
example (a b c d : Nat) (f : Nat → Nat → Nat) (h : a = b) (h2 : c = d) : f a c = f b d := by shows grind
example (a b c : Nat) (f : Nat → Nat → Nat) (h : a = b) : f a c = f b c := by shows grind
example (a b : Nat) (f : Nat → Nat) (h : a = b) : f (f (f a)) = f (f (f b)) := by shows grind
-- another function: `mkEqNDRec`, whose motive binds a name of its own
example (f g : Nat → Nat → Nat) (a b : Nat) (h : f = g) (h2 : a = b) : f a b = g b a := by shows grind
-- `HEq`: `mkHCongrWithArity`, `mkHEqTrans`, `mkEqOfHEq`
example (n m : Nat) (v : Vector Nat n) (w : Vector Nat m) (h : n = m) (h2 : v ≍ w) (f : (k : Nat) → Vector Nat k → Nat) :
    f n v = f m w := by shows grind
example (α β : Type) (a : α) (b : β) (f : (γ : Type) → γ → Nat) (h : α = β) (h2 : a ≍ b) : f α a = f β b := by shows grind
-- `Eq` itself, as it stands and turned around
example (a b c d : Nat) (h : a = c) (h2 : b = d) : (a = b) = (c = d) := by shows grind
example (a b c d : Nat) (h : a = d) (h2 : b = c) : (a = b) = (c = d) := by shows grind
-- an implication: `implies_congr` at two levels
example (p q r s : Prop) (f : Prop → Nat) (h : p = q) (h2 : r = s) : f (p → r) = f (q → s) := by shows grind
-- proofs and instances inside terms
example (xs ys : List Nat) (h : xs = ys) (i : Nat) (hi : i < xs.length) : xs[i] = ys[i]'(h ▸ hi) := by shows grind
example (p q : Prop) [Decidable p] [Decidable q] (h : p = q) (a b : Nat) : (if p then a else b) = (if q then a else b) := by
  shows grind

opaque twice : Nat → Nat → Nat

/-- `k` below `x₀ = y₀`, `xᵢ₊₁ = twice xᵢ xᵢ` and `yᵢ₊₁ = twice yᵢ yᵢ`, given `xₙ = yₙ`. -/
def withDoubled : Nat → Expr → Expr → (Expr → MetaM Unit) → MetaM Unit
  | 0, x, y, k => do k (← mkEq x y)
  | n + 1, x, y, k => do
    withLocalDeclD `x (mkConst ``Nat) fun x' => withLocalDeclD `y (mkConst ``Nat) fun y' => do
    withLocalDeclD `h (← mkEq x' (mkApp2 (mkConst ``twice) x x)) fun _ => do
    withLocalDeclD `h (← mkEq y' (mkApp2 (mkConst ``twice) y y)) fun _ => withDoubled n x' y' k

-- a proof of more than `2^n` steps, as each part of it is built twice: the limit ends it, and nothing else does before
def proveDoubled (n : Nat) : MetaM Unit := do
  withLocalDeclD `x (mkConst ``Nat) fun x => withLocalDeclD `y (mkConst ``Nat) fun y => do
  withLocalDeclD `h (← mkEq x y) fun _ => withDoubled n x y fun goal => do
    let goal ← mkFreshExprSyntheticOpaqueMVar goal
    let ended ← try
        let (left, _) ← Elab.runTactic goal.mvarId! (← `(tactic| grind))
        pure s!"{left.length} goals left"
      catch ex =>
        let parts := (← ex.toMessageData.toString).splitOn "maximum number of heartbeats"
        pure s!"the limit ends it: {decide (parts.length > 1)}"
    logInfo m!"{n}: {ended}"
run_meta proveDoubled 6
set_option maxHeartbeats 20000 in
run_meta proveDoubled 40

-- each step for itself where something is traced: `mkAppM`'s lines, in order
set_option trace.Meta.appBuilder true in
set_option pp.explicit false in
example (a b c : Nat) (f : Nat → Nat) (h : a = b) (h2 : b = c) : f a = f c := by grind

-- the depth of the recursion ends it where the proof is as deep
set_option maxRecDepth 60 in
example (a b : Nat) (f : Nat → Nat) (h : a = b) : f (f (f (f (f (f (f (f a))))))) = f (f (f (f (f (f (f (f b))))))) := by grind
