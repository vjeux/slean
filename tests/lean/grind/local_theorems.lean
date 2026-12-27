import Lean
/-!
spec 027 FR79: a local theorem that `grind` finds several patterns in has one proof, which it shares for each of them. The proof names what hypotheses said
before their reducible constants were unfolded, so it's repaired each time (`Sym.repairAndShare`), and Lean takes a name for each binder that it opens
there. slean repairs it once. What's printed: whether the goal is closed, the theorems that are activated, how many names were taken by the end, and with `diagnostics` how often
each constant was unfolded.
-/
open Lean Meta Elab Tactic

/-- `t`, and how many names it took. -/
elab "counted " t:tacticSeq : tactic => do
  let before := (← getNGen).idx
  let r ← try evalTactic t; pure "closed" catch e => pure s!"error: {(← e.toMessageData.toString).take 60}"
  logInfo m!"{r}, {(← getNGen).idx - before} names"
  unless (← getUnsolvedGoals).isEmpty do evalTactic (← `(tactic| all_goals sorry))

namespace LocalTheorems

axiom A : Type
axiom f : A → A → A
axiom g : A → A
axiom p : A → A → Prop
axiom q : A → Prop

abbrev Rel (r : A → A → Prop) := ∀ x y, r x y → r y x
abbrev both (x y : A) := p x y ∧ p y x
@[reducible] def idem (h : A → A) := ∀ x, h (h x) = h x
abbrev all (P : A → Prop) := ∀ x, P x
abbrev step (x : A) := f x (g x)
@[reducible] def pre : Nat → A → Prop
  | 0, x => q x
  | n + 1, x => q (g x) ∧ pre n x
structure Both where (l r : A)
abbrev swap (s : Both) : Both := ⟨s.r, s.l⟩

example (h : all fun x => p (step x) (g x) ∧ q (f x x)) (a : A) (k : ¬ p (step a) (g a)) : False := by counted grind
example (h : ∀ x y, both x y → f x y = f y x) (a b : A) (k : p a b) (l : p b a) : f a b = f b a := by counted grind
example (h : ∀ x y, both x y → f x y = f y x ∧ g x = g y) (a b : A) (k : both a b) : g (f a b) = g (f b a) := by counted grind
example (h : Rel p) (k : all fun x => p x (g x) → q (step x)) (a : A) (l : p (g a) a) : q (f a (g a)) := by counted grind
example (h : idem g) (i : ∀ x, q (g x) → both x (g x)) (a : A) (k : q (g (g a))) : p (g a) (g a) := by counted grind
example (h : ∀ x, q x → all fun y => q y → f x y = step y ∧ f y x = step x) (a b : A) (k : q a) (l : q b) : f a b = f b (g b) := by counted grind
example (h : ∀ x, pre 2 x → f x x = x) (a : A) (k : q (g a)) (l : q a) : f a a = a := by counted grind
example (h : ∀ x, pre 1 x ↔ p x (step x)) (a : A) (k : p a (f a (g a))) : q a := by counted grind
example (h : ∀ s : Both, p s.l s.r → p (swap s).l (swap s).r) (a b : A) (k : p a b) : p b a := by counted grind
example (h : (∀ x y, both x y → f x y = x) ∨ (∀ x y, both x y → f x y = y)) (a b : A) (k : both a b) (l : a = b) : f a b = a := by counted grind
example (h : ∀ x y z, both x y → both y z → f x (f y z) = f (f x y) z) (a b c : A) (k : both a b) (l : both b c) (m : f a b = c) :
    f a (f b c) = f c c := by counted grind
example (h : ∀ x, (∀ y, both x y → q y) → q (step x)) (a : A) (k : all fun y => q y) : q (f a (g a)) := by counted grind
example (h : ∀ x y, both x y → f x y = f y x) (a b : A) (k : p a b) : f a b = f b a := by counted grind
example (n : Nat) (u v : Nat → Nat) (h : ∀ i, i < n → (let j := i + 1; u j = v i ∧ v j = u i)) (k : 3 < n) : u 4 = v 3 := by counted grind
example (l : List Nat) (h : ∀ i (_ : i < l.length), l[i]! = i ∧ 0 ≤ i) (k : 2 < l.length) : l[2]! = 2 := by counted grind

set_option trace.grind.ematch true in
example (h : ∀ x y, both x y → f x y = f y x ∧ g x = g y) (a b : A) (k : both a b) : g (f a b) = g (f b a) := by counted grind
set_option trace.sym.issues true in
example (h : ∀ s : Both, p (swap s).l s.r → q s.l) (a : A) (k : p a a) : q a := by counted grind
set_option diagnostics true in
set_option diagnostics.threshold 0 in
example (h : ∀ x y, both x y → f x y = f y x ∧ g x = g y) (a b : A) (k : both a b) : g (f a b) = g (f b a) := by counted grind

theorem kept (h : ∀ x y, both x y → f x y = f y x ∧ g x = g y) (a b : A) (k : both a b) : g (f a b) = g (f b a) := by grind
set_option pp.proofs true in
set_option pp.funBinderTypes true in
#print kept

-- Whether a binder's type is a class is asked when it's opened: a closed `match` is reduced for that, which takes names, but the first time alone, since
-- `Meta` keeps what comes out.
inductive Which where | one | two | three
def Plain (w : Which) : Type := match w with | .one => A | .two => Nat | .three => Unit
def Holds (w : Which) : Prop := match w with | .one => ∀ x, q x | .two => True | .three => False
def Below (x y : A) : Prop := p x y
abbrev Of (w : Which) : Type := match w with | .one => A | .two => Nat | .three => Unit

example (h : ∀ x y : (match Which.one with | .one => A | .two => Nat | .three => Unit), both x y → f x y = f y x) (a b : A) (k : p a b) (l : p b a) :
    f a b = f b a := by counted grind
example (h : ∀ x y : (match Which.one with | .one => A | .two => Nat | .three => Unit), both x y → f x y = f y x ∧ g x = g y) (a b : A) (k : both a b) :
    g (f a b) = g (f b a) := by counted grind
example (h : ∀ x y : A, (match Which.one with | .one => ∀ z : A, q z | .two => True | .three => False) → both x y → f x y = f y x ∧ g x = g y) (a b : A)
    (k : both a b) (l : ∀ z, q z) : g (f a b) = g (f b a) := by counted grind
example (h : ∀ x y : A, (match Which.two with | .one => ∀ z : A, q z | .two => True | .three => False) → both x y → f x y = f y x ∧ g x = g y)
    (h' : ∀ x y : A, (match Which.two with | .one => ∀ z : A, q z | .two => True | .three => False) → both x y → f (g x) y = f y x ∧ g x = g y) (a b : A)
    (k : both a b) : g (f a b) = g (f b a) := by counted grind
example (h : ∀ x y : A, Holds .two → both x y → f x y = f y x ∧ g x = g y) (a b : A) (k : both a b) (l : Holds .two) : g (f a b) = g (f b a) := by counted grind
example (h : ∀ x y : A, (∀ z, Below x z → Below z y) → both x y → f x y = f y x ∧ g x = g y) (a b : A) (k : both a b) (l : ∀ z, Below a z → Below z b) :
    g (f a b) = g (f b a) := by counted grind
example (h : ∀ x y : A, (∀ _ : Plain .one, Holds .two) → both x y → f x y = f y x ∧ g x = g y) (a b : A) (k : both a b) (l : Holds .two) :
    g (f a b) = g (f b a) := by counted grind
example (h : ∀ x y : Of .one, both x y → f x y = f y x ∧ g x = g y) (i : ∀ x y : Of .one, both x y → f (g x) y = g x) (a b : A) (k : both a b) :
    g (f a b) = g (f b a) := by counted grind
example (h : ∀ x y : A, both x y → (∀ z : Of .one, both x z → q z) → f x y = f y x ∧ g x = g y) (a b : A) (k : both a b) (l : ∀ z, q z) :
    g (f a b) = g (f b a) := by counted grind

end LocalTheorems
