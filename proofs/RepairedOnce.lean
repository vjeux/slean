/-!
# A term repaired again is the same, and takes as many names (spec 027 FR79, spec 006 FR19)

`grind` finds several patterns in a hypothesis `∀ x, …`, and each becomes a theorem with the hypothesis' proof, the same one. A theorem's proof is
shared (`Sym.shareCommon`), and where it has reducible constants, as a proof has that says what the hypothesis was before it was simplified, it's
repaired first: `Meta.transform` goes through all of it, opens each binder with a new variable, puts a constant's value in its place, and closes
the binder again. slean does that for the first pattern, and has the answer for the others.

What has to hold: **whoever goes through the term again, later, gets the same term, and has taken as many names of the generator's**
(`again`). The names have to be right: they're a part of what comes later.

## The model

A term has variables, which are numbers here: the generator's, one after the other. `visit` is `Meta.transform`: a table of what it has seen, whose
keys are terms with their binders open, the step (`step`), and else the parts, the arguments of an application one after the other and a run of
binders at once (`visitLam`). A `let`'s value goes with its type, and metadata and a projection are applications of a constant here. It's given fuel, of
which nothing depends on how much there is. `ren ρ` gives each variable another name.

`moved`: with other names for the variables, the walk does the same with other names. `no_new`: no variable that's opened on the way is in the answer.
From these two it follows, as the second walk's names are the first one's, all moved up by the same number.

## What's taken for granted

- A step goes by the names of variables only in so far as it puts them where they belong, brings none of its own, and takes no name: that's `Step`.
- Whoever opens a binder asks whether its type is a class, and a constant's value or that can take a name, too, or say something, and another time
  not, once `Meta`'s caches have the answer. slean counts the binders that were opened (`MetaT::opened`), and where the walk took a name more than
  that, or said something, the answer isn't kept (`share_common_again`).
- The term has no metavariable and the environment is the same (both are asked), so the same goes into it.
- Sharing the answer gives the term that's there already: a table that only grows finds what it has found, and whoever asks puts no state back in between.

| here | in the code | as read |
|---|---|---|
| `visit` | `ports/slean-lean/src/meta/transform.rs` `MetaT::visit` | `51cfdda5` |
| `visitLam` | `ports/slean-lean/src/meta/transform.rs` `MetaT::visit_lambda` | `abd826c4` |
| `visitLam` for `∀` | `ports/slean-lean/src/meta/transform.rs` `MetaT::visit_forall` | `9b9798b0` |
| `visitLam` for a `let` | `ports/slean-lean/src/meta/transform.rs` `MetaT::visit_let` | `b88730fd` |
| `visitArgs`, in `visit` | `ports/slean-lean/src/meta/transform.rs` `MetaT::visit_app` | `b4240ea2` |
| `step`, a constant's value in its place | `ports/slean-lean/src/sym/sym_m.rs` `unfold_reducible_head` | `64462f80` |
| `step`, a projection's function in its place | `ports/slean-lean/src/sym/sym_m.rs` `projections_folded` | `0e20f2ff` |
| three walks, one after the other | `ports/slean-lean/src/sym/sym_m.rs` `repaired` | `bebb9398` |
| `again`, and what's asked for it | `ports/slean-lean/src/sym/sym_m.rs` `share_common_again` | `29d91214` |
-/

namespace RepairedOnce

/-- A term as `Expr` has it. `X`: what else a node has. A `lam` stands for a `fun` and for a `∀`, `x` says for which. -/
inductive Tm (X : Type) where
  | bvar (i : Nat)
  | var (x : Nat)
  | const (c : X)
  | app (f a : Tm X)
  | lam (x : X) (t b : Tm X)
  deriving DecidableEq

variable {X : Type} [DecidableEq X]

namespace Tm

/-- Another name for each variable. -/
def ren (ρ : Nat → Nat) : Tm X → Tm X
  | bvar i => bvar i
  | var x => var (ρ x)
  | const c => const c
  | app f a => app (f.ren ρ) (a.ren ρ)
  | lam x t b => lam x (t.ren ρ) (b.ren ρ)

/-- `P` of each variable. -/
def All (P : Nat → Prop) : Tm X → Prop
  | bvar _ | const _ => True
  | var x => P x
  | app f a => f.All P ∧ a.All P
  | lam _ t b => t.All P ∧ b.All P

/-- `instantiateRev`: the variables `xs` for the loose ones from `k` on, the last one opened for `#k`. -/
def fill (xs : List Nat) : Nat → Tm X → Tm X
  | k, bvar i => if i < k then bvar i else match xs[i - k]? with
    | some x => var x
    | none => bvar i
  | _, var x => var x
  | _, const c => const c
  | k, app f a => app (f.fill xs k) (a.fill xs k)
  | k, lam x t b => lam x (t.fill xs k) (b.fill xs (k + 1))

/-- The variable `x` made the loose one `#k`. -/
def close (x : Nat) : Nat → Tm X → Tm X
  | _, bvar i => bvar i
  | k, var y => if y = x then bvar k else var y
  | _, const c => const c
  | k, app f a => app (f.close x k) (a.close x k)
  | k, lam y t b => lam y (t.close x k) (b.close x (k + 1))

def head : Tm X → Tm X
  | app f _ => f.head
  | e => e

def args : Tm X → List (Tm X)
  | app f a => f.args ++ [a]
  | _ => []

/-- `mkAppN` -/
def apps (f : Tm X) (as : List (Tm X)) : Tm X := as.foldl app f

end Tm

open Tm

/-- `mkLambdaFVars`: the variables that were opened, the last one first, each with what it's called and its type. -/
def bind : List (Nat × X × Tm X) → Tm X → Tm X
  | [], b => b
  | (x, n, t) :: xs, b => bind xs (lam n t (b.close x 0))

/-- The generator's next name, and what the walk has seen. -/
structure St (X : Type) where
  next : Nat
  seen : List (Tm X × Tm X)

def find (e : Tm X) (seen : List (Tm X × Tm X)) : Option (Tm X) := (seen.find? (·.1 = e)).map (·.2)

mutual
/-- `transform.visit` -/
def visit (step : Tm X → Option (Tm X)) : Nat → Tm X → St X → Tm X × St X
  | 0, e, s => (e, s)
  | fuel + 1, e, s =>
    match find e s.seen with
    | some r => (r, s)
    | none =>
      let (r, s) := match step e with
        | some v => visit step fuel v s
        | none => match e with
          | lam .. => visitLam step fuel [] e s
          | app .. =>
            let (f, s) := visit step fuel e.head s
            let (as, s) := visitArgs step fuel e.args s
            (f.apps as, s)
          | e => (e, s)
      (r, { s with seen := (e, r) :: s.seen })
/-- The arguments, the first one first. -/
def visitArgs (step : Tm X → Option (Tm X)) : Nat → List (Tm X) → St X → List (Tm X) × St X
  | 0, as, s => (as, s)
  | _ + 1, [], s => ([], s)
  | fuel + 1, a :: as, s =>
    let (a, s) := visit step fuel a s
    let (as, s) := visitArgs step fuel as s
    (a :: as, s)
/-- `transform.visitLambda`, `xs` opened so far. -/
def visitLam (step : Tm X → Option (Tm X)) : Nat → List (Nat × X × Tm X) → Tm X → St X → Tm X × St X
  | 0, _, e, s => (e, s)
  | fuel + 1, xs, .lam n t b, s =>
    let (t, s) := visit step fuel (t.fill (xs.map (·.1)) 0) s
    visitLam step fuel ((s.next, n, t) :: xs) b { s with next := s.next + 1 }
  | fuel + 1, xs, e, s =>
    let (e, s) := visit step fuel (e.fill (xs.map (·.1)) 0) s
    (bind xs e, s)
end

/-- What's asked of a step: it does the same whatever the variables are called, and brings none. -/
structure Step (step : Tm X → Option (Tm X)) : Prop where
  ren (ρ : Nat → Nat) (h : ∀ x y, ρ x = ρ y → x = y) (e : Tm X) : step (e.ren ρ) = (step e).map (Tm.ren ρ)
  all (P : Nat → Prop) (e v : Tm X) : step e = some v → e.All P → v.All P

namespace Tm

variable {ρ : Nat → Nat} (inj : ∀ x y, ρ x = ρ y → x = y)

omit [DecidableEq X] in
theorem ren_fill (xs : List Nat) (k : Nat) (e : Tm X) : (e.fill xs k).ren ρ = (e.ren ρ).fill (xs.map ρ) k := by
  induction e generalizing k with
  | bvar i =>
    simp only [fill, ren, List.getElem?_map]
    split
    · rfl
    · cases xs[i - k]? <;> rfl
  | var | const => rfl
  | app f a hf ha => simp [fill, ren, hf, ha]
  | lam x t b ht hb => simp [fill, ren, ht, hb]

include inj in
omit [DecidableEq X] in
theorem ren_close (x k : Nat) (e : Tm X) : (e.close x k).ren ρ = (e.ren ρ).close (ρ x) k := by
  induction e generalizing k with
  | bvar | const => rfl
  | var y =>
    simp only [close, ren]
    by_cases h : y = x
    · simp [h, ren]
    · simp only [h, ↓reduceIte, ren, show ¬ρ y = ρ x from fun h' => h (inj _ _ h')]
  | app f a hf ha => simp [close, ren, hf, ha]
  | lam y t b ht hb => simp [close, ren, ht, hb]

include inj in
omit [DecidableEq X] in
theorem ren_inj (a b : Tm X) (h : a.ren ρ = b.ren ρ) : a = b := by
  induction a generalizing b <;> cases b <;> simp_all [ren] <;> grind

omit [DecidableEq X] in
theorem ren_head (e : Tm X) : (e.ren ρ).head = e.head.ren ρ := by
  induction e <;> simp_all [head, ren]

omit [DecidableEq X] in
theorem ren_args (e : Tm X) : (e.ren ρ).args = e.args.map (ren ρ) := by
  induction e <;> simp_all [args, ren]

omit [DecidableEq X] in
theorem ren_apps (f : Tm X) (as : List (Tm X)) : (f.apps as).ren ρ = (f.ren ρ).apps (as.map (ren ρ)) := by
  induction as generalizing f with
  | nil => rfl
  | cons a as ih => exact ih (.app f a)

omit [DecidableEq X] in
theorem ren_id {e : Tm X} (h : e.All fun x => ρ x = x) : e.ren ρ = e := by
  induction e <;> simp_all [ren, All]

variable {P Q : Nat → Prop}

omit [DecidableEq X] in
theorem All.imp {e : Tm X} (h : e.All P) (w : ∀ x, P x → Q x) : e.All Q := by
  induction e <;> simp_all [All]

omit [DecidableEq X] in
theorem all_fill {xs : List Nat} {k : Nat} {e : Tm X} (h : e.All P) (hx : ∀ x ∈ xs, P x) : (e.fill xs k).All P := by
  induction e generalizing k with
  | bvar i =>
    simp only [fill]
    split
    · trivial
    · split
      · next x hi => exact hx x (List.mem_of_getElem? hi)
      · trivial
  | var | const => exact h
  | app f a hf ha => exact ⟨hf h.1, ha h.2⟩
  | lam x t b ht hb => exact ⟨ht h.1, hb h.2⟩

omit [DecidableEq X] in
theorem all_close {x k : Nat} {e : Tm X} (h : e.All fun y => P y ∨ y = x) : (e.close x k).All P := by
  induction e generalizing k with
  | bvar | const => trivial
  | var y =>
    simp only [close]
    split
    · trivial
    · next n => exact h.resolve_right n
  | app f a hf ha => exact ⟨hf h.1, ha h.2⟩
  | lam y t b ht hb => exact ⟨ht h.1, hb h.2⟩

omit [DecidableEq X] in
theorem all_head {e : Tm X} (h : e.All P) : e.head.All P := by
  induction e <;> simp_all [head, All]

omit [DecidableEq X] in
theorem all_args {e : Tm X} (h : e.All P) : ∀ a ∈ e.args, a.All P := by
  induction e <;> simp_all [args, All] <;> grind

omit [DecidableEq X] in
theorem all_apps {f : Tm X} {as : List (Tm X)} (h : f.All P) (ha : ∀ a ∈ as, a.All P) : (f.apps as).All P := by
  induction as generalizing f with
  | nil => exact h
  | cons a as ih => exact ih (f := .app f a) ⟨h, ha a (by simp)⟩ fun b hb => ha b (by simp [hb])

end Tm

/-- Other names in a state. -/
def St.ren (ρ : Nat → Nat) (s : St X) : St X where
  next := ρ s.next
  seen := s.seen.map fun p => (p.1.ren ρ, p.2.ren ρ)

theorem find_ren {ρ : Nat → Nat} (inj : ∀ x y, ρ x = ρ y → x = y) (e : Tm X) (seen : List (Tm X × Tm X)) :
    find (e.ren ρ) (seen.map fun p => (p.1.ren ρ, p.2.ren ρ)) = (find e seen).map (Tm.ren ρ) := by
  induction seen with
  | nil => rfl
  | cons p seen ih =>
    simp only [find, List.map_cons, List.find?_cons] at *
    by_cases h : p.1 = e
    · simp [h]
    · simp only [h, decide_false, show ¬p.1.ren ρ = e.ren ρ from fun h' => h (ren_inj inj _ _ h'), ih]

omit [DecidableEq X] in
theorem ren_bind {ρ : Nat → Nat} (inj : ∀ x y, ρ x = ρ y → x = y) (xs : List (Nat × X × Tm X)) (b : Tm X) :
    (bind xs b).ren ρ = bind (xs.map fun x => (ρ x.1, x.2.1, x.2.2.ren ρ)) (b.ren ρ) := by
  induction xs generalizing b with
  | nil => rfl
  | cons x xs ih => simp [bind, ih, Tm.ren, ren_close inj]

omit [DecidableEq X] in
theorem lam_or_not (e : Tm X) : (∃ x t b, e = .lam x t b) ∨ ∀ x t b, e ≠ .lam x t b := by
  cases e <;> simp

/-- Where the run of binders ends. -/
theorem visitLam_end (step : Tm X → Option (Tm X)) (fuel : Nat) (xs : List (Nat × X × Tm X)) (s : St X) {e : Tm X} (he : ∀ x t b, e ≠ .lam x t b) :
    visitLam step (fuel + 1) xs e s = (bind xs (visit step fuel (e.fill (xs.map (·.1)) 0) s).1, (visit step fuel (e.fill (xs.map (·.1)) 0) s).2) := by
  cases e with
  | lam x t b => exact absurd rfl (he x t b)
  | _ => rfl

/-- **With other names for the variables, the walk does the same with other names**, if the ones that it takes itself follow each other. -/
theorem moved {step : Tm X → Option (Tm X)} (hs : Step step) {ρ : Nat → Nat} (inj : ∀ x y, ρ x = ρ y → x = y) (n : Nat)
    (up : ∀ x, n ≤ x → ρ (x + 1) = ρ x + 1) (fuel : Nat) :
    (∀ e (s : St X), n ≤ s.next → visit step fuel (e.ren ρ) (s.ren ρ) = ((visit step fuel e s).1.ren ρ, (visit step fuel e s).2.ren ρ) ∧
      n ≤ (visit step fuel e s).2.next) ∧
    (∀ as (s : St X), n ≤ s.next → visitArgs step fuel (as.map (Tm.ren ρ)) (s.ren ρ) =
      ((visitArgs step fuel as s).1.map (Tm.ren ρ), (visitArgs step fuel as s).2.ren ρ) ∧ n ≤ (visitArgs step fuel as s).2.next) ∧
    (∀ xs e (s : St X), n ≤ s.next → visitLam step fuel (xs.map fun x => (ρ x.1, x.2.1, x.2.2.ren ρ)) (e.ren ρ) (s.ren ρ) =
      ((visitLam step fuel xs e s).1.ren ρ, (visitLam step fuel xs e s).2.ren ρ) ∧ n ≤ (visitLam step fuel xs e s).2.next) := by
  induction fuel with
  | zero => exact ⟨fun _ _ h => ⟨rfl, h⟩, fun _ _ h => ⟨rfl, h⟩, fun _ _ _ h => ⟨rfl, h⟩⟩
  | succ fuel ih =>
    obtain ⟨iv, ia, il⟩ := ih
    refine ⟨fun e s h => ?_, fun as s h => ?_, fun xs e s h => ?_⟩
    · simp only [visit]
      have := find_ren inj e s.seen
      rw [show (s.ren ρ).seen = s.seen.map fun p => (p.1.ren ρ, p.2.ren ρ) from rfl, this]
      cases find e s.seen with
      | some r => exact ⟨rfl, h⟩
      | none =>
        simp only [Option.map_none, hs.ren ρ inj e]
        cases step e with
        | some v =>
          have := iv v s h
          simp only [Option.map_some, this.1]
          exact ⟨rfl, this.2⟩
        | none =>
          simp only [Option.map_none]
          cases e with
          | bvar | var | const => exact ⟨by simp [Tm.ren, St.ren], h⟩
          | lam x t b =>
            have := il [] (.lam x t b) s h
            simp only [List.map_nil] at this
            simp only [Tm.ren] at this ⊢
            simp only [this.1]
            exact ⟨rfl, this.2⟩
          | app f a =>
            have hf := iv (Tm.app f a).head s h
            have hargs := ia (Tm.app f a).args _ hf.2
            simp only [Tm.ren]
            rw [show (Tm.app (f.ren ρ) (a.ren ρ)) = (Tm.app f a).ren ρ from rfl, ren_head, ren_args]
            simp only [hf.1, hargs.1, ← ren_apps]
            exact ⟨by simp [St.ren], hargs.2⟩
    · cases as with
      | nil => exact ⟨rfl, h⟩
      | cons a as =>
        have ha := iv a s h
        have has := ia as _ ha.2
        simp only [visitArgs, List.map_cons, ha.1, has.1]
        exact ⟨trivial, has.2⟩
    · have names : (xs.map fun x => (ρ x.1, x.2.1, x.2.2.ren ρ)).map (·.1) = (xs.map (·.1)).map ρ := by simp
      have last (e : Tm X) := iv (e.fill (xs.map (·.1)) 0) s h
      rcases lam_or_not e with ⟨x, t, b, rfl⟩ | he
      · have ht := last t
        simp only [visitLam, Tm.ren, names, ← ren_fill, ht.1]
        generalize visit step fuel (t.fill (xs.map (·.1)) 0) s = q at ht ⊢
        have hb := il ((q.2.next, x, q.1) :: xs) b { q.2 with next := q.2.next + 1 } (Nat.le_succ_of_le ht.2)
        simpa only [List.map_cons, St.ren, up _ ht.2] using hb
      · have he' : ∀ x t b, e.ren ρ ≠ .lam x t b := by cases e <;> simp_all [Tm.ren]
        rw [visitLam_end step fuel xs s he, visitLam_end step fuel _ _ he', names, ← ren_fill, (last e).1, ren_bind inj]
        exact ⟨rfl, (last e).2⟩

/-- What's kept has no variable that its key hasn't. -/
def Right (seen : List (Tm X × Tm X)) : Prop := ∀ p ∈ seen, ∀ P : Nat → Prop, p.1.All P → p.2.All P

theorem find_right {e r : Tm X} {seen : List (Tm X × Tm X)} (hr : Right seen) (h : find e seen = some r) {P : Nat → Prop} (he : e.All P) :
    r.All P := by
  simp only [find, Option.map_eq_some_iff] at h
  obtain ⟨p, hp, rfl⟩ := h
  have := List.find?_some hp
  simp only [decide_eq_true_eq] at this
  exact hr p (List.mem_of_find?_eq_some hp) P (this ▸ he)

/-- The type of each variable that was opened has only earlier ones, and those with `P`. -/
def Typed (P : Nat → Prop) : List (Nat × X × Tm X) → Prop
  | [] => True
  | x :: xs => x.2.2.All (fun y => P y ∨ y ∈ xs.map (·.1)) ∧ Typed P xs

omit [DecidableEq X] in
theorem all_bind {P : Nat → Prop} (xs : List (Nat × X × Tm X)) (b : Tm X) (hb : b.All fun y => P y ∨ y ∈ xs.map (·.1)) (ht : Typed P xs) :
    (bind xs b).All P := by
  induction xs generalizing b with
  | nil => exact hb.imp fun x hx => by simpa using hx
  | cons x xs ih =>
    refine ih _ ⟨ht.1, all_close (hb.imp fun y hy => ?_)⟩ ht.2
    simp only [List.map_cons, List.mem_cons] at hy
    rcases hy with hy | hy | hy
    · exact .inl (.inl hy)
    · exact .inr hy
    · exact .inl (.inr hy)

/-- **The answer has no variable that the term hasn't**: none of those that were opened on the way. -/
theorem no_new {step : Tm X → Option (Tm X)} (hs : Step step) (fuel : Nat) :
    (∀ e (s : St X), Right s.seen → Right (visit step fuel e s).2.seen ∧ ∀ P : Nat → Prop, e.All P → (visit step fuel e s).1.All P) ∧
    (∀ as (s : St X), Right s.seen → Right (visitArgs step fuel as s).2.seen ∧
      ∀ P : Nat → Prop, (∀ a ∈ as, a.All P) → ∀ a ∈ (visitArgs step fuel as s).1, a.All P) ∧
    (∀ xs e (s : St X), Right s.seen → Right (visitLam step fuel xs e s).2.seen ∧
      ∀ P : Nat → Prop, e.All P → Typed P xs → (visitLam step fuel xs e s).1.All P) := by
  induction fuel with
  | zero => exact ⟨fun _ _ h => ⟨h, fun _ => id⟩, fun _ _ h => ⟨h, fun _ => id⟩, fun _ _ _ h => ⟨h, fun _ he _ => he⟩⟩
  | succ fuel ih =>
    obtain ⟨iv, ia, il⟩ := ih
    refine ⟨fun e s h => ?_, fun as s h => ?_, fun xs e s h => ?_⟩
    · simp only [visit]
      split
      · next r hr => exact ⟨h, fun P he => find_right h hr he⟩
      · next hr =>
        have : ∀ q : Tm X × St X, Right q.2.seen → (∀ P : Nat → Prop, e.All P → q.1.All P) →
            Right ((e, q.1) :: q.2.seen) ∧ ∀ P : Nat → Prop, e.All P → q.1.All P :=
          fun q hq hp => ⟨fun p hm => (List.mem_cons.1 hm).elim (fun h => h ▸ hp) (hq p), hp⟩
        apply this
        all_goals clear this
        all_goals split
        · next v hv => exact (iv v s h).1
        · split
          · exact (il [] _ s h).1
          · exact (ia _ _ (iv _ s h).1).1
          · exact h
        · next v hv => exact fun P he => (iv v s h).2 P (hs.all P e v hv he)
        · split
          · exact fun P he => (il [] _ s h).2 P he trivial
          · exact fun P he => all_apps ((iv _ s h).2 P (all_head he)) ((ia _ _ (iv _ s h).1).2 P (all_args he))
          · exact fun P he => he
    · cases as with
      | nil => exact ⟨h, fun _ => id⟩
      | cons a as =>
        have ha := iv a s h
        have has := ia as _ ha.1
        refine ⟨has.1, fun P hp b hb => ?_⟩
        rcases List.mem_cons.1 hb with rfl | hb
        · exact ha.2 P (hp a (by simp))
        · exact has.2 P (fun c hc => hp c (by simp [hc])) b hb
    · have at_ (e : Tm X) := iv (e.fill (xs.map (·.1)) 0) s h
      have opened {P : Nat → Prop} {e : Tm X} (he : e.All P) : (e.fill (xs.map (·.1)) 0).All fun y => P y ∨ y ∈ xs.map (·.1) :=
        all_fill (he.imp fun _ => .inl) fun _ => .inr
      rcases lam_or_not e with ⟨n, t, b, rfl⟩ | he
      · have ht := at_ t
        simp only [visitLam]
        generalize visit step fuel (t.fill (xs.map (·.1)) 0) s = q at ht ⊢
        have hb := il ((q.2.next, n, q.1) :: xs) b { q.2 with next := q.2.next + 1 } ht.1
        exact ⟨hb.1, fun P he hx => hb.2 P he.2 ⟨ht.2 _ (opened he.1), hx⟩⟩
      · rw [visitLam_end step fuel xs s he]
        exact ⟨(at_ e).1, fun P he hx => all_bind xs _ ((at_ e).2 _ (opened he)) hx⟩

/-- **The same term gone through again, from a later name on, gives the same and takes as many names.** -/
theorem again {step : Tm X → Option (Tm X)} (hs : Step step) (fuel : Nat) (e : Tm X) (n m : Nat) (he : e.All (· < n)) (hm : n ≤ m) :
    (visit step fuel e ⟨m, []⟩).1 = (visit step fuel e ⟨n, []⟩).1 ∧
    (visit step fuel e ⟨m, []⟩).2.next = (visit step fuel e ⟨n, []⟩).2.next + (m - n) := by
  let ρ (x : Nat) := if x < n then x else x + (m - n)
  have inj : ∀ x y, ρ x = ρ y → x = y := by intro x y; simp only [ρ]; split <;> split <;> omega
  have old : ∀ x, x < n → ρ x = x := fun x h => by simp [ρ, h]
  have new : ∀ x, n ≤ x → ρ x = x + (m - n) := fun x h => by simp [ρ, Nat.not_lt.2 h]
  have h := (moved hs inj n (fun x h => by rw [new x h, new _ (by omega)]; omega) fuel).1 e ⟨n, []⟩ (Nat.le_refl n)
  have start : (St.ren ρ ⟨n, []⟩ : St X) = ⟨m, []⟩ := by simp only [St.ren, List.map_nil, new n (Nat.le_refl n)]; congr 1; omega
  rw [ren_id (he.imp old), start] at h
  have hr := ((no_new hs fuel).1 e ⟨n, []⟩ fun _ h => by cases h).2 _ he
  rw [h.1]
  exact ⟨ren_id (hr.imp old), new _ h.2⟩

/-! ## Controls: what the conditions are for -/

/-- `Rel r` is `∀ x, r x`: a step that unfolds it, with nothing of its own. -/
def unfoldRel : Tm Nat → Option (Tm Nat)
  | .app (.const 7) r => some (.lam 0 (.const 1) (.app r (.bvar 0)))
  | _ => none

theorem unfoldRel_step : Step unfoldRel where
  ren ρ _ e := by
    match e with
    | .app (.const c) r =>
      by_cases h : c = 7
      · subst h; rfl
      · simp [Tm.ren, unfoldRel, h]
    | .app (.bvar _) _ | .app (.var _) _ | .app (.app ..) _ | .app (.lam ..) _ | .bvar _ | .var _ | .const _ | .lam .. => rfl
  all P e v h he := by
    unfold unfoldRel at h
    split at h
    · cases h
      exact ⟨trivial, he.2, trivial⟩
    · cases h

/-- A proof `fun h : Rel p => fun y : Rel p => h y`, with names from 5 on, and from 9 on. -/
def proof : Tm Nat := .lam 2 (.app (.const 7) (.const 3)) (.lam 4 (.app (.const 7) (.const 3)) (.app (.bvar 1) (.bvar 0)))

/-- It's another term, eight steps on; the same one from both; and three names are taken: one for `x` in `Rel p`, which is seen a second time, and one
for each `fun`. -/
example : (visit unfoldRel 9 proof ⟨5, []⟩).1 ≠ proof ∧ (visit unfoldRel 9 proof ⟨9, []⟩).1 = (visit unfoldRel 9 proof ⟨5, []⟩).1 ∧
    (visit unfoldRel 9 proof ⟨5, []⟩).2.next = 8 ∧ (visit unfoldRel 9 proof ⟨9, []⟩).2.next = 12 := by decide

/-- A step that goes by a variable's name (`Step.ren` isn't so) gives another term from another name on. -/
def odd : Tm Nat → Option (Tm Nat)
  | .var x => if x % 2 = 1 then some (.const x) else none
  | _ => none
example : (visit odd 5 (.lam 0 (.const 1) (.bvar 0)) ⟨5, []⟩).1 ≠ (visit odd 5 (.lam 0 (.const 1) (.bvar 0)) ⟨6, []⟩).1 := by decide

/-- A step that puts a variable of its own in (`Step.all` isn't so): the answer can have one that the generator gives later. -/
def own : Tm Nat → Option (Tm Nat)
  | .const 7 => some (.var 6)
  | _ => none
example : (visit own 5 (.lam 0 (.const 1) (.lam 0 (.const 1) (.const 7))) ⟨5, []⟩).1 ≠
    (visit own 5 (.lam 0 (.const 1) (.lam 0 (.const 1) (.const 7))) ⟨9, []⟩).1 := by decide

/-- A term with a variable that the generator hasn't given yet (`he` isn't so). -/
example : (visit (fun _ => none) 5 (.lam 0 (.const 1) (.var 5)) ⟨5, []⟩).1 ≠
    (visit (fun _ => none) 5 (.lam 0 (.const 1) (.var 5) : Tm Nat) ⟨9, []⟩).1 := by decide

end RepairedOnce

#print axioms RepairedOnce.moved
#print axioms RepairedOnce.no_new
#print axioms RepairedOnce.again
#print axioms RepairedOnce.unfoldRel_step
