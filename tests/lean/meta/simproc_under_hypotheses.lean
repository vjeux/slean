import Lean
open Lean Meta Simp

/-! A simproc of a program's own that asks `simp` for a subterm, where `simp` adds hypotheses on its way down
(`contextual`) or its discharger finds them in the context: what was found with a hypothesis isn't taken where it's
gone, nor what was found without it where it's there (`withFreshCache`, spec 027 FR27). -/

/-- `if c then a else b` where `simp` decides `c`. -/
simproc_decl myIte (ite _ _ _) := fun e => do
  let_expr f@ite α c i a b ← e | return .continue
  let r ← simp c
  let us := f.constLevels!
  if r.expr.isTrue then
    return .visit { expr := a, proof? := some (mkApp6 (mkConst ``ite_cond_eq_true us) α c i a b (← r.getProof)) }
  if r.expr.isFalse then
    return .visit { expr := b, proof? := some (mkApp6 (mkConst ``ite_cond_eq_false us) α c i a b (← r.getProof)) }
  return .continue

section contextual
variable (a b c x y : Nat)

-- without the hypothesis, then with it
example : (if a = b then x else y) = 7 ∨ (a = b → (if a = b then x else y) = x) := by
  simp +contextual only [↓myIte]
  trace_state
  exact .inr fun _ => trivial
-- with it, then without it
example (h : (if a = b then x else y) = 7) :
    (a = b → (if a = b then x else y) = x) ∧ (if a = b then x else y) = 7 := by
  simp +contextual only [↓myIte]
  trace_state
  exact ⟨fun _ => trivial, h⟩
-- with it, then with its negation
example : (a = b → (if a = b then x else y) = x) ∧ (¬ a = b → (if a = b then x else y) = y) := by
  simp +contextual only [↓myIte, implies_true, and_self]
example : (a = b → (if a = b then x else y) = x) ∧ (¬ a = b → (if a = b then x else y) = y) := by
  simp +contextual [↓myIte, -reduceIte]
-- a second hypothesis inside the first one's reach
example : a = b → (if b = c then x else y) = 7 ∨ (b = c → (if b = c then x else y) = x) ∨ (if a = b then x else y) = x := by
  simp +contextual only [↓myIte]
  trace_state
  exact fun _ => .inr (.inr trivial)
-- under an `∃` and a `fun`, whose variables are no hypotheses
example : (∃ z, (if a = b then x else z) = 7) ∨ (a = b → (fun z => if a = b then x else z) = fun _ => x) := by
  simp +contextual only [↓myIte]
  trace_state
  exact .inr fun _ => trivial
end contextual

section discharger
opaque P : Nat → Prop
opaque f : Nat → Nat
axiom f_of_P (n : Nat) (h : P n) : f n = 0

variable (n x y : Nat)

-- the discharger finds the hypothesis under the `fun`, and not after it
example (h : (if f n = 0 then x else y) = 7) :
    (fun (_ : P n) => if f n = 0 then x else y) = (fun _ => x) ∧ (if f n = 0 then x else y) = 7 := by
  simp (disch := assumption) only [↓myIte, f_of_P]
  trace_state
  exact ⟨trivial, h⟩
-- the other way around
example : (if f n = 0 then x else y) = 7 ∨ (fun (_ : P n) => if f n = 0 then x else y) = (fun _ => x) := by
  simp (disch := assumption) only [↓myIte, f_of_P]
  trace_state
  exact .inr trivial
example [Decidable (P n)] : (P n → (if f n = 0 then x else y) = x) ∧ (¬ P n → (if P n then x else y) = y) := by
  simp +contextual only [↓myIte, f_of_P]
  trace_state
  exact ⟨fun _ => trivial, fun _ => trivial⟩
end discharger

/-! A simproc that adds a hypothesis itself, and simplifies the same term before it and under it. Lean's code puts the
cache back after, so the result from under the hypothesis is gone. -/

def tag (_p : Prop) (t : Nat) : Nat := t

/-- Looks at `tag p t`: simplifies `t`, then `t` again under `h : p`, and rewrites nothing. -/
def look (under : Array Expr → SimpM Unit → SimpM Unit) : Simproc := fun e => do
  let_expr tag p t := e | return .continue
  let _ ← Simp.simp t
  withLocalDeclD `h p fun h => do under #[h] do discard <| Simp.simp t
  return .continue

def withThem (hs : Array Expr) (k : SimpM Unit) : SimpM Unit := do
  let s ← hs.foldlM (init := ← Simp.getSimpTheorems) fun s h => s.addTheorem (.fvar h.fvarId!) h
  Simp.withSimpTheorems s k

simproc_decl lookNew (tag _ _) := look fun hs k => Simp.withNewLemmas hs k
simproc_decl lookFresh (tag _ _) := look fun hs k => Simp.withFreshCache <| withThem hs k
simproc_decl lookPreserved (tag _ _) := look fun hs k => Simp.withPreservedCache <| withThem hs k
simproc_decl lookByHand (tag _ _) := look fun hs k => do
  let c := (← get).cache
  modify fun s => { s with cache := {} }
  withThem hs k
  modify fun s => { s with cache := c }

section own
variable (f : Nat → Nat) (a b : Nat)

example : tag (a = b) (f a) = f a := by
  simp +contextual only [↓lookNew]
example : tag (a = b) (f a) = f a := by
  simp only [↓lookFresh]
example : tag (a = b) (f a) = f a := by
  simp only [↓lookPreserved]
example : tag (a = b) (f a) = f a := by
  simp only [↓lookByHand]
example (h : f a = 7) : f a = 7 ∧ (tag (a = b) (f a) = 7 → True) ∧ f a = 7 := by
  simp +contextual only [↓lookNew]
end own
