/-!
# A lambda applied to arguments on the way of a reduction is kept by nobody (`engines/slean-kernel/src/nbe/whnf.rs`, spec 014 FR109)

Lean's kernel keeps the form of each term that it comes by when it reduces one, also of a lambda applied to arguments that an unfolding, a
recursor's rule or a step of beta made a moment ago. Nearly nobody asks for such a one again, and there are millions in a proof by `decide`. slean's
kernel passes them: it doesn't look for their form, and keeps none for them. Where one comes again it takes the steps from it again, up to the next term that has
a form; and one that an application of a constant leads to, by its unfolding or by its recursor's step, has its form there: at the application.

What Lean's kernel finds in its table can differ from what the steps would give now, for a comparison may have found two types equal since. This
file proves that a check of slean's says what Lean's says all the same, for any rules, any questions, and whatever else a check knows and changes.

## The model

A check is a program (`Prog`): it asks questions whose answers Lean's kernel keeps (the form of a term, by `whnf_core` or by `whnf`, or a term's
type; `full` is false for `whnf_core` under `cheap_proj`, which keeps nothing), and it reads and changes the rest of what the check knows (`act`: the pairs
found equal, the variables). `Stock` has Lean's way: it asks the table first, and puts each answer there. `Ours` has slean's:

- `pass`: a state, that is a lambda applied to arguments. The steps from it come first, then what they lead to: a form, or the next question. Some
  are kept (each 64th in a row, and those that are values), the others aren't (`T₃ = T₂`).
- `late`, `found`: where they lead to a step that can come out otherwise another time (`Goes.differs`), the state is asked for just before that step,
  and kept. Lean's kernel asked before the steps: so what's found counts only if nothing was put into the table since (the number is 0).
- `miss`, `late`: an answer is kept if there's none, or the same.
- `known`: what a program comes to is taken from elsewhere, where the table gives it already (`Re`: each of its questions has an answer there, or is a
  state that leads to one that has). That's an application of a constant from which a state was passed before, in full: its form is kept there, for Lean
  keeps none for it. `known_later` says that the table gives just this form from then on, and `Re.both_modes` that it's the same under `cheap_proj`.
  Nothing is put into the table by it.

In every other case slean's check stops and is made again from nothing by Lean's way (`Vk::with_lean_s_depth`): `Ours` has no rule for it, so nothing is
claimed of such a run. The same where it comes to the limit of nested calls: it can make more of them than Lean's, never fewer.

`steady`: the steps from a state ask only for forms and types, in full, and go by nothing else: beta, a recursor that isn't K-like (its major
premise's form and type), a quotient's eliminator, metadata, a `let`'s variable (what one stands for is given once and stays, FR85). The code sees to
it: whoever asks for a comparison or for a form by `whnf_core` while such a step is under way makes the check be made again with everything kept
(`Vk::asks_what_can_differ`). What a form or a type was found by isn't asked by the step itself: that answer is kept (`Vk::with_kept_answer`). The step
of a recursor from which a form is kept (`known`) is held to the same.

Taken as given: a step goes by nothing else that changes in a check. And two values are one term if they have one key, but for the names
of bound variables, by which no step goes: where terms are shown or go into a declaration, everything is kept (`proofs/kernel-key`).

`Ours.right`: to each run of slean's there's one of Lean's with the same answer. `as_lean_says`: from nothing, Lean's kernel has just this answer, a yes
or an error. `why_one_is_kept`: without the late question the answer would be another one.
`as_lean_says_after_the_machine`: where a closed `Bool` was left to the machine and nobody has asked a table since, Lean's kernel has just this answer, too, or
ends at a limit. `why_nobody_asks_after_the_machine`: whoever asked could hear another one.

## The tie

`cargo xtask kernel-exports` checks each declaration of stock Lean's `Init` and `Std` both ways and compares every answer that was kept (spec 014 FR109).
The functions that this is about, as they were when it was last read against them (spec 003 FR35):

| here | in the code | as read |
|---|---|---|
| `Ours` | `engines/slean-kernel/src/nbe/whnf.rs` `Vk::whnf_core_steps` | `3b00333c` |
| `Ours`: where the count of nested calls is put back | `engines/slean-kernel/src/nbe/whnf.rs` `Vk::whnf_core_from` | `b7a289a0` |
| what's a state | `engines/slean-kernel/src/nbe/whnf.rs` `Vk::applied` | `6ee2c2e5` |
| where everything is kept: `Stock` | `engines/slean-kernel/src/nbe/whnf.rs` `Vk::keeps_all` | `8ecf9ac5` |
| `Goes.differs` | `engines/slean-kernel/src/nbe/whnf.rs` `Vk::can_differ` | `71faaa97` |
| `steady` | `engines/slean-kernel/src/nbe/whnf.rs` `Vk::asks_what_can_differ` | `3890eb90` |
| `steady`: who asks that: a comparison | `engines/slean-kernel/src/nbe/conv.rs` `Vk::def_eq_inside` | `154ccfa4` |
| `steady`: a form or a type that's kept | `engines/slean-kernel/src/nbe/whnf.rs` `Vk::with_kept_answer` | `8b1def77` |
| `ask true`: a form by `whnf` | `engines/slean-kernel/src/nbe/whnf.rs` `Vk::whnf` | `4ad62c1d` |
| `ask true`: a type | `engines/slean-kernel/src/nbe/infer.rs` `Vk::type_of` | `3e4b0c57` |
| `keep`, and where `Ours` has no rule | `engines/slean-kernel/src/nbe/tables.rs` `Vk::keep` | `90666a22` |
| `found`, `late`: the state's key | `engines/slean-kernel/src/nbe/whnf.rs` `Vk::key_of_applied` | `15689bf6` |
| `known`: what's kept for an application of a constant | `engines/slean-kernel/src/nbe/tables.rs` `Vk::keep_reduct_form` | `70b380d7` |
| `known`: where it's asked for | `engines/slean-kernel/src/nbe/tables.rs` `Vk::reduct_form` | `ce2844d4` |
| `known`: an unfolding that has it | `engines/slean-kernel/src/nbe/whnf.rs` `Vk::unfold_with` | `93470107` |
| `known`: a form in full, unfolding after unfolding | `engines/slean-kernel/src/nbe/whnf.rs` `Vk::whnf_to_succ` | `4fe38481` |
| `step`: beta | `engines/slean-kernel/src/nbe/whnf.rs` `Vk::beta` | `64a13f5c` |
| `step`: a recursor's rule: the form of its major premise | `engines/slean-kernel/src/nbe/whnf.rs` `Vk::reduce_ind_rec` | `f407351f` |
| the same: what it gives with that form | `engines/slean-kernel/src/nbe/whnf.rs` `Vk::with_major` | `945d2e14` |
| `step`: a quotient's | `engines/slean-kernel/src/nbe/whnf.rs` `Vk::reduce_quot` | `9de739a2` |
| where a state comes from: an unfolding | `engines/slean-kernel/src/nbe/whnf.rs` `Vk::unfold_miss` | `3d8adc32` |
| the check made again | `engines/slean-kernel/src/nbe/decl.rs` `Vk::with_lean_s_depth` | `8047e57b` |
| `Cut.here`: a question that's left | `engines/slean-kernel/src/nbe/closed.rs` `Vk::may_be_left` | `dd18cf42` |
| `Rest`: nobody asks a table | `engines/slean-kernel/src/nbe/tables.rs` `Vk::ask` | `53f3c252` |
| `Rest`: the pairs found equal | `engines/slean-kernel/src/nbe/tables.rs` `Vk::equal_before` | `03a740da` |
| `Rest`: those found different | `engines/slean-kernel/src/nbe/tables.rs` `Vk::different_before` | `637de3c6` |
| `Rest`: a form, a form in full, a type | `engines/slean-kernel/src/nbe/tables.rs` `Vk::found_form` | `90485bf6` |
| the same | `engines/slean-kernel/src/nbe/tables.rs` `Vk::found_whnf` | `4f6aa8c0` |
| the same | `engines/slean-kernel/src/nbe/tables.rs` `Vk::found_type` | `d09e0735` |
| whose answer counts after such a rest, and the check made again where somebody asks | `engines/slean-kernel/src/nbe/closed.rs` `Vk::with_the_rules` | `7b454635` |
-/

set_option linter.unusedSectionVars false

namespace States

/-- Where the steps from a state lead: to a form, to the next question, whose answer is the state's as well, or to a step that can come out
otherwise another time. -/
inductive Goes (Q A : Type) | form (a : A) | next (q : Q) | differs

/-- What a check does: it asks questions whose answers are kept (`full`) or not, and reads and changes the rest of what it knows. -/
inductive Prog (Q A E W : Type) where
  | done (a : A)
  | fail (e : E)
  | ask (full : Bool) (q : Q) (k : A → Prog Q A E W)
  | act (f : W → W) (k : W → Prog Q A E W)

variable {Q A E W : Type}

namespace Prog
def bind : Prog Q A E W → (A → Prog Q A E W) → Prog Q A E W
  | done a, f => f a
  | fail e, _ => fail e
  | ask c q k, f => ask c q fun a => (k a).bind f
  | act g k, f => act g fun w => (k w).bind f

/-- It asks nothing but questions whose answers are kept, and sees nothing else. -/
inductive Steady : Prog Q A E W → Prop
  | done a : Steady (done a)
  | fail e : Steady (fail e)
  | ask q k : (∀ a, Steady (k a)) → Steady (ask true q k)
end Prog
open Prog

/-- The kernel's rules: of a state the steps from it, which are steady, where they lead, and what comes after them where they lead to a step that
can differ; of any other question all that's done for it. -/
structure Rules (Q A E W : Type) where
  isState : Q → Bool
  step : Q → Prog Q A E W
  goes : A → Goes Q A
  rest : Bool → Q → A → Prog Q A E W
  plain : Bool → Q → Prog Q A E W
  steady : ∀ q, Steady (step q)

def Rules.cont (R : Rules Q A E W) (c : Bool) (y : A) : Option (Prog Q A E W) :=
  match R.goes y with
  | .form a => some (.done a)
  | .next q => some (.ask c q .done)
  | .differs => none

def Rules.body (R : Rules Q A E W) (c : Bool) (q : Q) : Prog Q A E W :=
  if R.isState q then (R.step q).bind fun y => (R.cont c y).getD (R.rest c q y) else R.plain c q

theorem Rules.body_state {R : Rules Q A E W} {c q} (k : R.isState q = true) :
    R.body c q = (R.step q).bind fun y => (R.cont c y).getD (R.rest c q y) := by simp [Rules.body, k]

theorem Rules.body_plain {R : Rules Q A E W} {c q} (k : R.isState q = false) : R.body c q = R.plain c q := by simp [Rules.body, k]

abbrev Table (Q A : Type) := Q → Option A

def entry [DecidableEq Q] (T : Table Q A) (q : Q) (a : A) : Table Q A := fun q' => if q' = q then some a else T q'

/-- `insert` of Lean's tables: what's there stays. -/
def keep [DecidableEq Q] (c : Bool) (T : Table Q A) (q : Q) (a : A) : Table Q A :=
  if c = true ∧ T q = none then entry T q a else T

variable [DecidableEq Q] (R : Rules Q A E W)

/-- Lean's kernel. -/
inductive Stock : Table Q A × W → Prog Q A E W → Table Q A × W → Except E A → Prop
  | done s a : Stock s (.done a) s (.ok a)
  | fail s e : Stock s (.fail e) s (.error e)
  | act {T w f k s r} : Stock (T, f w) (k w) s r → Stock (T, w) (.act f k) s r
  | hit {T w c q k a s r} : T q = some a → Stock (T, w) (k a) s r → Stock (T, w) (.ask c q k) s r
  | miss {T w c q k T₁ w₁ a s r} : T q = none → Stock (T, w) (R.body c q) (T₁, w₁) (.ok a) →
      Stock (keep c T₁ q a, w₁) (k a) s r → Stock (T, w) (.ask c q k) s r
  | missFail {T w c q k s e} : T q = none → Stock (T, w) (R.body c q) s (.error e) → Stock (T, w) (.ask c q k) s (.error e)

/-- What a program gives by the table alone, where the states that are passed are found by what they lead to. -/
inductive Re (T : Table Q A) : Prog Q A E W → A → Prop
  | done a : Re T (.done a) a
  | hit {c q k a b} : T q = some a → Re T (k a) b → Re T (.ask c q k) b
  | pass {c q k y p a b} : T q = none → R.isState q = true → Re T (R.step q) y → R.cont c y = some p → Re T p a →
      Re T (k a) b → Re T (.ask c q k) b

/-- slean's. The number: how many answers were put into the table. -/
inductive Ours : Table Q A × W → Prog Q A E W → Table Q A × W → Except E A → Nat → Prop
  | done s a : Ours s (.done a) s (.ok a) 0
  | fail s e : Ours s (.fail e) s (.error e) 0
  | act {T w f k s r n} : Ours (T, f w) (k w) s r n → Ours (T, w) (.act f k) s r n
  | seq {s c q k s₁ a s₂ r n m} : Ours s (.ask c q .done) s₁ (.ok a) n → Ours s₁ (k a) s₂ r m → Ours s (.ask c q k) s₂ r (n + m)
  | seqFail {s c q k s₁ e n} : Ours s (.ask c q .done) s₁ (.error e) n → Ours s (.ask c q k) s₁ (.error e) n
  | hit {T w c q a} : T q = some a → Ours (T, w) (.ask c q .done) (T, w) (.ok a) 0
  | miss {T w c q T₁ w₁ a n} : R.isState q = false → T q = none → Ours (T, w) (R.plain c q) (T₁, w₁) (.ok a) n →
      (c = true → T₁ q = none ∨ T₁ q = some a) → Ours (T, w) (.ask c q .done) (keep c T₁ q a, w₁) (.ok a) (n + 1)
  | missFail {T w c q s e n} : R.isState q = false → T q = none → Ours (T, w) (R.plain c q) s (.error e) n →
      Ours (T, w) (.ask c q .done) s (.error e) n
  | pass {s c q s₁ y p T₂ w₂ a T₃ n m l} : R.isState q = true → Ours s (R.step q) s₁ (.ok y) n → R.cont c y = some p →
      Ours s₁ p (T₂, w₂) (.ok a) m → (T₃ = T₂ ∨ (c = true ∧ T₂ q = none ∧ T₃ = entry T₂ q a ∧ l ≠ 0)) →
      Ours s (.ask c q .done) (T₃, w₂) (.ok a) (n + m + l)
  | passFail {s c q s₁ e n} : R.isState q = true → Ours s (R.step q) s₁ (.error e) n → Ours s (.ask c q .done) s₁ (.error e) n
  | passFail' {s c q s₁ y p s₂ e n m} : R.isState q = true → Ours s (R.step q) s₁ (.ok y) n → R.cont c y = some p →
      Ours s₁ p s₂ (.error e) m → Ours s (.ask c q .done) s₂ (.error e) (n + m)
  | found {s c q T₁ w₁ y a} : R.isState q = true → Ours s (R.step q) (T₁, w₁) (.ok y) 0 → R.cont c y = none → T₁ q = some a →
      Ours s (.ask c q .done) (T₁, w₁) (.ok a) 0
  | late {s c q T₁ w₁ y T₂ w₂ a n m} : R.isState q = true → s.1 q = none → Ours s (R.step q) (T₁, w₁) (.ok y) n → R.cont c y = none →
      Ours (T₁, w₁) (R.rest c q y) (T₂, w₂) (.ok a) m → (c = true → T₂ q = none ∨ T₂ q = some a) →
      Ours s (.ask c q .done) (keep c T₂ q a, w₂) (.ok a) (n + m + 1)
  | lateFail {s c q T₁ w₁ y s₂ e n m} : R.isState q = true → s.1 q = none → Ours s (R.step q) (T₁, w₁) (.ok y) n → R.cont c y = none →
      Ours (T₁, w₁) (R.rest c q y) s₂ (.error e) m → Ours s (.ask c q .done) s₂ (.error e) (n + m)
  | known {T w p a k s r n} : Re R T p a → Ours (T, w) (k a) s r n → Ours (T, w) (p.bind k) s r n

/-- What each entry for a state rests on is there. -/
def Good (T : Table Q A) : Prop := ∀ q a, T q = some a → R.isState q = true →
  ∃ y, Re R T (R.step q) y ∧ ∀ p, R.cont true y = some p → Re R T p a

/-- The table alone says what the answer is: no state, or one that leads to a step that can differ. -/
def Kept (T : Table Q A) (q : Q) : Prop := R.isState q = false ∨ ∃ y, Re R T (R.step q) y ∧ R.goes y = .differs

/-- Two tables by which every program gives the same. -/
def Same (T T' : Table Q A) : Prop := ∀ p b, Re R T p b ↔ Re R T' p b

variable {R}

theorem cont_none {c y} : R.cont c y = none ↔ R.goes y = .differs := by
  unfold Rules.cont; cases R.goes y <;> simp

theorem cont_steady {y p} (h : R.cont true y = some p) : Steady p := by
  unfold Rules.cont at h
  cases e : R.goes y <;> rw [e] at h <;> cases h
  · exact .done _
  · exact .ask _ _ fun _ => .done _

theorem Re.det {T : Table Q A} {p b b'} (h : Re R T p b) (h' : Re R T p b') : b = b' := by
  induction h generalizing b' with
  | done a => cases h'; rfl
  | hit e _ ih =>
    cases h' with
    | hit e' h' => rw [e] at e'; cases e'; exact ih h'
    | pass e' => rw [e] at e'; cases e'
  | pass e _ _ ct _ _ i₁ i₂ i₃ =>
    cases h' with
    | hit e' => rw [e] at e'; cases e'
    | pass _ _ s ct' a k => cases i₁ s; cases ct.symm.trans ct'; cases i₂ a; exact i₃ k

theorem Re.mode {T : Table Q A} {p b} (h : Re R T p b) : ∀ {c q k} c', p = .ask c q k → Re R T (.ask c' q k) b := by
  induction h with
  | done a => intro _ _ _ _ e; cases e
  | hit e h _ => intro _ _ _ c' e'; cases e'; exact .hit e h
  | @pass c q k y p a b e s h₁ ct h₂ h₃ _ i₂ _ =>
    intro _ _ _ c' e'; cases e'
    unfold Rules.cont at ct
    cases g : R.goes y with
    | form x => rw [g] at ct; cases ct; exact .pass e s h₁ (by unfold Rules.cont; rw [g]) h₂ h₃
    | next x => rw [g] at ct; cases ct; exact .pass e s h₁ (by unfold Rules.cont; rw [g]) (i₂ c' rfl) h₃
    | differs => rw [g] at ct; cases ct

theorem cont_mode {c y p} (ct : R.cont c y = some p) (c' : Bool) :
    ∃ p', R.cont c' y = some p' ∧ ∀ (T : Table Q A) b, Re R T p b ↔ Re R T p' b := by
  unfold Rules.cont at ct ⊢
  cases g : R.goes y with
  | form x => rw [g] at ct; cases ct; exact ⟨_, rfl, fun _ _ => Iff.rfl⟩
  | next x => rw [g] at ct; cases ct; exact ⟨_, rfl, fun _ _ => ⟨fun h => h.mode c' rfl, fun h => h.mode c rfl⟩⟩
  | differs => rw [g] at ct; cases ct

theorem Re.seq {T : Table Q A} {c q k a b} (h : Re R T (.ask c q .done) a) (h' : Re R T (k a) b) : Re R T (.ask c q k) b := by
  cases h with
  | hit e h => cases h; exact .hit e h'
  | pass e s h₁ ct h₂ h₃ => cases h₃; exact .pass e s h₁ ct h₂ h'

theorem Re.split {T : Table Q A} {c q k b} (h : Re R T (.ask c q k) b) : ∃ a, Re R T (.ask c q .done) a ∧ Re R T (k a) b := by
  cases h with
  | hit e h => exact ⟨_, .hit e (.done _), h⟩
  | pass e s h₁ ct h₂ h₃ => exact ⟨_, .pass e s h₁ ct h₂ (.done _), h₃⟩

theorem Re.bind {T : Table Q A} {p : Prog Q A E W} {k a b} (h : Re R T p a) (h' : Re R T (k a) b) : Re R T (p.bind k) b := by
  induction h with
  | done a => exact h'
  | hit e _ ih => exact .hit e (ih h')
  | pass e s h₁ ct h₂ _ _ _ ih => exact .pass e s h₁ ct h₂ (ih h')

theorem Re.unbind {T : Table Q A} {p : Prog Q A E W} {k a b} (h : Re R T p a) (h' : Re R T (p.bind k) b) : Re R T (k a) b := by
  induction h with
  | done a => exact h'
  | hit e _ ih =>
    cases h' with
    | hit e' h' => rw [e] at e'; cases e'; exact ih h'
    | pass e' => rw [e] at e'; cases e'
  | pass e _ h₁ ct h₂ _ _ _ ih =>
    cases h' with
    | hit e' => rw [e] at e'; cases e'
    | pass _ _ h₁' ct' h₂' h' => cases h₁.det h₁'; cases ct.symm.trans ct'; cases h₂.det h₂'; exact ih h'

theorem Re.steady {T : Table Q A} {p : Prog Q A E W} {k a} (h : Re R T p a) (h' : Steady (p.bind k)) : Steady (k a) := by
  induction h with
  | done a => exact h'
  | hit _ _ ih => cases h' with | ask _ _ h' => exact ih (h' _)
  | pass _ _ _ _ _ _ _ _ ih => cases h' with | ask _ _ h' => exact ih (h' _)

/-- What's found in full is what's found under `cheap_proj`, for steps that lead to a state. -/
theorem Re.both_modes {T : Table Q A} {p : Prog Q A E W} (st : Steady p) (c : Bool) {to : A → Q} {a} :
    Re R T (p.bind fun y => .ask true (to y) .done) a → Re R T (p.bind fun y => .ask c (to y) .done) a := by
  induction st with
  | done y => exact fun h => h.mode c rfl
  | fail e => intro h; cases h
  | ask q k _ ih =>
    intro h
    cases h with
    | hit e h => exact .hit e (ih _ h)
    | pass e s h₁ ct h₂ h₃ => exact .pass e s h₁ ct h₂ (ih _ h₃)

theorem Re.table {T : Table Q A} {c q a} (h : Re R T (.ask c q .done) a) (n : Kept R T q) : T q = some a := by
  cases h with
  | hit e h => cases h; exact e
  | pass _ s h₁ ct =>
    rcases n with n | ⟨y, r, d⟩
    · rw [s] at n; cases n
    · cases h₁.det r; rw [cont_none.2 d] at ct; cases ct

/-- The answer for a state that's passed: by what a table has for it, or by what it leads to. -/
theorem Good.passed {T : Table Q A} (g : Good R T) {c q y p a} (s : R.isState q = true) (h₁ : Re R T (R.step q) y) (ct : R.cont c y = some p) :
    Re R T (.ask c q .done) a ↔ Re R T p a := by
  obtain ⟨p', ct', m⟩ := cont_mode ct true
  constructor
  · intro h
    cases h with
    | hit e h => cases h; obtain ⟨y', r, f⟩ := g _ _ e s; cases h₁.det r; exact (m _ _).2 (f _ ct')
    | pass e _ r ct₂ h₂ h₃ => cases h₃; cases h₁.det r; cases ct.symm.trans ct₂; exact h₂
  · intro h₂
    cases e : T q with
    | none => exact .pass e s h₁ ct h₂ (.done _)
    | some a' =>
      obtain ⟨y', r, f⟩ := g _ _ e s
      cases h₁.det r
      cases h₂.det ((m _ _).2 (f _ ct'))
      exact .hit e (.done _)

theorem Good.begins {T : Table Q A} (g : Good R T) {c q a} (s : R.isState q = true) (h : Re R T (.ask c q .done) a) : ∃ y, Re R T (R.step q) y := by
  cases h with
  | hit e h => obtain ⟨y, r, _⟩ := g _ _ e s; exact ⟨y, r⟩
  | pass _ _ h₁ => exact ⟨_, h₁⟩

/-- One more entry changes nothing of what was found, if it's what the table gave already or for a question that it alone answers. -/
theorem Re.put {T : Table Q A} {q a} (n : T q = none) (h : Kept R T q ∨ Re R T (.ask true q .done) a) {p b}
    (r : Re R T p b) : Re R (entry T q a) p b := by
  induction r with
  | done a => exact .done a
  | @hit c q' k a' b e _ ih =>
    have : q' ≠ q := fun x => by subst x; rw [n] at e; cases e
    exact .hit (by simp [entry, this, e]) ih
  | @pass c q' k y p a' b e s h₁ ct h₂ _ i₁ i₂ i₃ =>
    by_cases x : q' = q
    · subst x
      have its := Re.pass e s h₁ ct h₂ (.done _)
      rcases h with h | h
      · rw [its.table h] at n; cases n
      · cases h.det (its.mode true rfl); exact .hit (by simp [entry]) i₃
    · exact .pass (by simp [entry, x, e]) s i₁ ct i₂ i₃

theorem Re.unput {T : Table Q A} {q a} (n : T q = none) (h : Re R T (.ask true q .done) a) {p b}
    (r : Re R (entry T q a) p b) : Re R T p b := by
  induction r with
  | done a => exact .done a
  | @hit c q' k a' b e _ ih =>
    by_cases x : q' = q
    · subst x
      simp only [entry, ite_true, Option.some.injEq] at e
      subst e
      exact (h.mode c rfl).seq ih
    · exact .hit (by simpa [entry, x] using e) ih
  | @pass c q' k y p a' b e s _ ct _ _ i₁ i₂ i₃ =>
    have x : q' ≠ q := fun x => by subst x; simp [entry] at e
    exact .pass (by simpa [entry, x] using e) s i₁ ct i₂ i₃

theorem Good.put {T : Table Q A} (g : Good R T) {q a} (n : T q = none) (h : Kept R T q ∨ Re R T (.ask true q .done) a) :
    Good R (entry T q a) := by
  intro q' a' e s
  by_cases x : q' = q
  · subst x
    simp only [entry, ite_true, Option.some.injEq] at e
    subst e
    rcases id h with (k | ⟨y, r, d⟩) | r
    · rw [s] at k; cases k
    · exact ⟨y, r.put n h, fun p ct => by rw [cont_none.2 d] at ct; cases ct⟩
    · obtain ⟨y, r₁⟩ := g.begins s r
      exact ⟨y, r₁.put n h, fun p ct => ((g.passed s r₁ ct).1 r).put n h⟩
  · have e : T q' = some a' := by simpa [entry, x] using e
    obtain ⟨y, r, f⟩ := g _ _ e s
    exact ⟨y, r.put n h, fun p ct => (f p ct).put n h⟩

theorem Same.put_passed {T : Table Q A} {q a} (n : T q = none) (h : Re R T (.ask true q .done) a) : Same R T (entry T q a) :=
  fun _ _ => ⟨Re.put n (.inr h), Re.unput n h⟩

theorem Kept.same {T T' : Table Q A} {q} (k : Kept R T q) (s : Same R T T') : Kept R T' q :=
  k.imp id fun ⟨y, r, d⟩ => ⟨y, (s _ _).1 r, d⟩

theorem Same.table {T T' : Table Q A} (s : Same R T T') {q} (k : Kept R T q) : T q = T' q := by
  cases e : T q with
  | some a => exact (((s _ _).1 (Re.hit (c := true) e (.done a))).table (k.same s)).symm
  | none =>
    cases e' : T' q with
    | none => rfl
    | some a => rw [((s _ _).2 (Re.hit (c := true) e' (.done a))).table k] at e; cases e

theorem half {T T' : Table Q A} (s : Same R T T') {q a} (k : Kept R T q) (n' : T' q = none) (g' : Good R (entry T' q a)) {p b}
    (r : Re R (entry T q a) p b) : Re R (entry T' q a) p b := by
  induction r with
  | done a => exact .done a
  | @hit c q' k' a' b e _ ih =>
    by_cases x : q' = q
    · subst x; exact .hit (by simpa [entry] using e) ih
    · have e : T q' = some a' := by simpa [entry, x] using e
      exact (((s _ _).1 (Re.hit (c := c) e (.done a'))).put n' (.inl (k.same s))).seq ih
  | pass _ h _ ct _ _ i₁ i₂ i₃ => exact ((g'.passed h i₁ ct).2 i₂).seq i₃

theorem Same.put_both {T T' : Table Q A} (s : Same R T T') {q a} (k : Kept R T q) (n : T q = none) (g : Good R (entry T q a))
    (g' : Good R (entry T' q a)) : Same R (entry T q a) (entry T' q a) :=
  fun _ _ => ⟨half s k ((s.table k).symm.trans n) g', half (fun p b => (s p b).symm) (k.same s) n g⟩

theorem Same.symm {T T' : Table Q A} (s : Same R T T') : Same R T' T := fun p b => (s p b).symm
theorem Same.trans {T T' T'' : Table Q A} (s : Same R T T') (s' : Same R T' T'') : Same R T T'' := fun p b => (s p b).trans (s' p b)
theorem Same.rfl {T : Table Q A} : Same R T T := fun _ _ => Iff.rfl

theorem keep_good {T : Table Q A} (g : Good R T) {c q a} (h : c = true → Kept R T q ∨ Re R T (.ask true q .done) a) : Good R (keep c T q a) := by
  unfold keep; split
  · next h' => exact g.put h'.2 (h h'.1)
  · exact g

theorem keep_mono {T : Table Q A} {c q a} (h : c = true → Kept R T q ∨ Re R T (.ask true q .done) a) {p b} (r : Re R T p b) :
    Re R (keep c T q a) p b := by
  unfold keep; split
  · next h' => exact r.put h'.2 (h h'.1)
  · exact r

theorem keep_same {T : Table Q A} {c q a} (h : Re R T (.ask true q .done) a) : Same R T (keep c T q a) := by
  unfold keep; split
  · next h' => exact .put_passed h'.2 h
  · exact .rfl

theorem keep_has {T : Table Q A} {q a} (h : T q = none ∨ T q = some a) : keep true T q a q = some a := by
  unfold keep
  rcases h with h | h <;> simp [h, entry]

theorem keep_there {T : Table Q A} {c q a q' a'} (h : T q' = some a') : keep c T q a q' = some a' := by
  unfold keep; split
  · next h' =>
    have : q' ≠ q := fun x => by subst x; rw [h] at h'; cases h'.2
    simp [entry, this, h]
  · exact h

theorem keep_both {T T' : Table Q A} (s : Same R T T') {c q a} (k : Kept R T q) (g : Good R T) (g' : Good R T') :
    Same R (keep c T q a) (keep c T' q a) := by
  unfold keep; rw [← s.table k]; split
  · next h => exact s.put_both k h.2 (g.put h.2 (.inl k)) (g'.put ((s.table k).symm.trans h.2) (.inl (k.same s)))
  · exact s

/-- What a run of slean's leaves: a good table that gives all that it gave; and for a steady program that ended well also what the run gave,
and the very state that there was, if nothing was put into the table. -/
theorem Ours.leaves {s : Table Q A × W} {p s' r n} (h : Ours R s p s' r n) : Good R s.1 →
    Good R s'.1 ∧ (∀ p b, Re R s.1 p b → Re R s'.1 p b) ∧ (Steady p → ∀ b, r = .ok b → Re R s'.1 p b ∧ (n = 0 → s' = s)) := by
  induction h with
  | done s a => exact fun g => ⟨g, fun _ _ h => h, fun _ b e => by cases e; exact ⟨.done _, fun _ => rfl⟩⟩
  | fail s e => exact fun g => ⟨g, fun _ _ h => h, fun _ b e => by cases e⟩
  | act _ ih => exact fun g => ⟨(ih g).1, (ih g).2.1, fun h => by cases h⟩
  | seq _ _ i₁ i₂ =>
    intro g
    obtain ⟨g₁, m₁, r₁⟩ := i₁ g
    obtain ⟨g₂, m₂, r₂⟩ := i₂ g₁
    refine ⟨g₂, fun _ _ h => m₂ _ _ (m₁ _ _ h), fun h b e => ?_⟩
    cases h with
    | ask q k h =>
      obtain ⟨x, z⟩ := r₁ (.ask _ _ fun _ => .done _) _ rfl
      obtain ⟨x', z'⟩ := r₂ (h _) b e
      exact ⟨(m₂ _ _ x).seq x', fun n => (z' (by omega)).trans (z (by omega))⟩
  | seqFail _ ih => exact fun g => ⟨(ih g).1, (ih g).2.1, fun _ b e => by cases e⟩
  | hit e => exact fun g => ⟨g, fun _ _ h => h, fun _ b e' => by cases e'; exact ⟨.hit e (.done _), fun _ => rfl⟩⟩
  | miss k _ _ there ih =>
    intro g
    obtain ⟨g₁, m₁, _⟩ := ih g
    refine ⟨keep_good g₁ fun _ => .inl (.inl k), fun _ _ h => keep_mono (fun _ => .inl (.inl k)) (m₁ _ _ h), fun h b e => ?_⟩
    cases e; cases h
    exact ⟨.hit (keep_has (there rfl)) (.done _), fun e => absurd e (Nat.succ_ne_zero _)⟩
  | missFail _ _ _ ih => exact fun g => ⟨(ih g).1, (ih g).2.1, fun _ b e => by cases e⟩
  | pass k _ ct _ kept i₁ i₂ =>
    intro g
    obtain ⟨g₁, m₁, r₁⟩ := i₁ g
    obtain ⟨g₂, m₂, r₂⟩ := i₂ g₁
    obtain ⟨x, z⟩ := r₁ (R.steady _) _ rfl
    rcases kept with rfl | ⟨rfl, no, rfl, l0⟩
    · refine ⟨g₂, fun _ _ h => m₂ _ _ (m₁ _ _ h), fun h b e => ?_⟩
      cases e; cases h
      obtain ⟨x', z'⟩ := r₂ (cont_steady ct) _ rfl
      exact ⟨(g₂.passed k (m₂ _ _ x) ct).2 x', fun n => (z' (by omega)).trans (z (by omega))⟩
    · have its := (g₂.passed k (m₂ _ _ x) ct).2 (r₂ (cont_steady ct) _ rfl).1
      exact ⟨g₂.put no (.inr its), fun _ _ h => (m₂ _ _ (m₁ _ _ h)).put no (.inr its),
        fun _ b e => by cases e; exact ⟨its.put no (.inr its), fun e => by omega⟩⟩
  | passFail _ _ ih => exact fun g => ⟨(ih g).1, (ih g).2.1, fun _ b e => by cases e⟩
  | passFail' _ _ _ _ i₁ i₂ =>
    exact fun g => let ⟨g₁, m₁, _⟩ := i₁ g; let ⟨g₂, m₂, _⟩ := i₂ g₁; ⟨g₂, fun _ _ h => m₂ _ _ (m₁ _ _ h), fun _ b e => by cases e⟩
  | found _ _ _ e ih =>
    intro g
    obtain ⟨g₁, m₁, r₁⟩ := ih g
    exact ⟨g₁, m₁, fun _ b e' => by cases e'; exact ⟨.hit e (.done _), (r₁ (R.steady _) _ rfl).2⟩⟩
  | @late s c q T₁ w₁ y T₂ w₂ a n m _ _ _ ct _ there i₁ i₂ =>
    intro g
    obtain ⟨g₁, m₁, r₁⟩ := i₁ g
    obtain ⟨g₂, m₂, _⟩ := i₂ g₁
    have k : Kept R T₂ q := .inr ⟨_, m₂ _ _ (r₁ (R.steady _) _ rfl).1, cont_none.1 ct⟩
    refine ⟨keep_good g₂ fun _ => .inl k, fun _ _ h => keep_mono (fun _ => .inl k) (m₂ _ _ (m₁ _ _ h)), fun h b e => ?_⟩
    cases e; cases h
    exact ⟨.hit (keep_has (there rfl)) (.done _), fun e => absurd e (Nat.succ_ne_zero _)⟩
  | lateFail _ _ _ _ _ i₁ i₂ =>
    exact fun g => let ⟨g₁, m₁, _⟩ := i₁ g; let ⟨g₂, m₂, _⟩ := i₂ g₁; ⟨g₂, fun _ _ h => m₂ _ _ (m₁ _ _ h), fun _ b e => by cases e⟩
  | known r _ ih =>
    exact fun g => ⟨(ih g).1, (ih g).2.1, fun h b e => ⟨((ih g).2.1 _ _ r).bind ((ih g).2.2 (r.steady h) b e).1, ((ih g).2.2 (r.steady h) b e).2⟩⟩

/-- **Theorem.** What a steady program ended with is what the table gives for it from then on, whatever comes after. So it may be kept elsewhere, for the
term that the program begins at (`known`). -/
theorem known_later {s : Table Q A × W} {p s₁ b n} (h : Ours R s p s₁ (.ok b) n) (g : Good R s.1) (st : Steady p) {p' s₂ r n'}
    (h' : Ours R s₁ p' s₂ r n') : Re R s₂.1 p b :=
  (h'.leaves (h.leaves g).1).2.1 _ _ ((h.leaves g).2.2 st b rfl).1

/-- Where the table gives a program's answer already, a run of slean's gives that one, changes nothing but the table, and that only by what
it gave already. -/
theorem Ours.settled {s : Table Q A × W} {p s' r n} (h : Ours R s p s' r n) : Good R s.1 → ∀ b, Re R s.1 p b →
    r = .ok b ∧ s'.2 = s.2 ∧ Same R s.1 s'.1 := by
  induction h with
  | done s a => intro _ b r; cases r; exact ⟨rfl, rfl, .rfl⟩
  | fail s e => intro _ b r; cases r
  | act _ _ => intro _ b r; cases r
  | seq h₁ _ i₁ i₂ =>
    intro g b r
    obtain ⟨a', r₁, r₂⟩ := r.split
    obtain ⟨e, w, m⟩ := i₁ g _ r₁
    cases e
    obtain ⟨e', w', m'⟩ := i₂ (h₁.leaves g).1 _ ((m _ _).1 r₂)
    exact ⟨e', w'.trans w, m.trans m'⟩
  | seqFail _ ih => intro g b r; obtain ⟨a', r₁, _⟩ := r.split; cases (ih g _ r₁).1
  | hit e => intro _ b r; cases r.det (.hit e (.done _)); exact ⟨rfl, rfl, .rfl⟩
  | miss k no _ _ _ => intro _ b r; exact absurd ((r.table (.inl k)).symm.trans no) (by simp)
  | missFail k no _ _ => intro _ b r; exact absurd ((r.table (.inl k)).symm.trans no) (by simp)
  | pass k h₁ ct _ kept i₁ i₂ =>
    intro g b r
    obtain ⟨y', r₁⟩ := g.begins k r
    obtain ⟨e, w, m⟩ := i₁ g _ r₁
    cases e
    obtain ⟨e', w', m'⟩ := i₂ (h₁.leaves g).1 _ ((m _ _).1 ((g.passed k r₁ ct).1 r))
    cases e'
    refine ⟨rfl, w'.trans w, ?_⟩
    rcases kept with rfl | ⟨rfl, no, rfl, _⟩
    · exact m.trans m'
    · exact (m.trans m').trans (.put_passed no (((m.trans m') _ _).1 r))
  | passFail k _ ih => intro g b r; obtain ⟨y', r₁⟩ := g.begins k r; cases (ih g _ r₁).1
  | passFail' k h₁ ct _ i₁ i₂ =>
    intro g b r
    obtain ⟨y', r₁⟩ := g.begins k r
    obtain ⟨e, _, m⟩ := i₁ g _ r₁
    cases e
    cases (i₂ (h₁.leaves g).1 _ ((m _ _).1 ((g.passed k r₁ ct).1 r))).1
  | @found s c q T₁ w₁ y a k _ ct e ih =>
    intro g b r
    obtain ⟨y', r₁⟩ := g.begins k r
    obtain ⟨e', w, m⟩ := ih g _ r₁
    cases e'
    have kp : Kept R s.1 q := .inr ⟨_, r₁, cont_none.1 ct⟩
    cases (e.symm.trans ((m.table kp).symm.trans (r.table kp)))
    exact ⟨rfl, w, m⟩
  | late k no _ ct _ _ ih _ =>
    intro g b r
    obtain ⟨y', r₁⟩ := g.begins k r
    cases (ih g _ r₁).1
    exact absurd ((r.table (.inr ⟨_, r₁, cont_none.1 ct⟩)).symm.trans no) (by simp)
  | lateFail k no _ ct _ ih _ =>
    intro g b r
    obtain ⟨y', r₁⟩ := g.begins k r
    cases (ih g _ r₁).1
    exact absurd ((r.table (.inr ⟨_, r₁, cont_none.1 ct⟩)).symm.trans no) (by simp)
  | known r₁ _ ih => exact fun g b r => ih g b (r₁.unbind r)

theorem Stock.bind {s : Table Q A × W} {p : Prog Q A E W} {f s₁ o} (h : Stock R s p s₁ o) :
    ∀ y, o = .ok y → ∀ s₂ r, Stock R s₁ (f y) s₂ r → Stock R s (p.bind f) s₂ r := by
  induction h with
  | done s a => intro y e _ _ h'; cases e; exact h'
  | fail s e => intro y e; cases e
  | act _ ih => intro y e _ _ h'; exact .act (ih y e _ _ h')
  | hit t _ ih => intro y e _ _ h'; exact .hit t (ih y e _ _ h')
  | miss t b _ _ ih => intro y e _ _ h'; exact .miss t b (ih y e _ _ h')
  | missFail _ _ _ => intro y e; cases e

theorem Stock.bindFail {s : Table Q A × W} {p : Prog Q A E W} {f s₁ o} (h : Stock R s p s₁ o) :
    ∀ e, o = .error e → Stock R s (p.bind f) s₁ (.error e) := by
  induction h with
  | done s a => intro y e; cases e
  | fail s e => intro y e; cases e; exact .fail _ _
  | act _ ih => intro y e; exact .act (ih y e)
  | hit t _ ih => intro y e; exact .hit t (ih y e)
  | miss t b _ _ ih => intro y e; exact .miss t b (ih y e)
  | missFail t b _ => intro y e; cases e; exact .missFail t b

theorem Stock.seq {s : Table Q A × W} {c q s₁ a s₂ r} {k : A → Prog Q A E W} (h : Stock R s (.ask c q .done) s₁ (.ok a))
    (h' : Stock R s₁ (k a) s₂ r) : Stock R s (.ask c q k) s₂ r := by
  cases h with
  | hit t h => cases h; exact .hit t h'
  | miss t b h => cases h; exact .miss t b h'

theorem Stock.seqFail {s : Table Q A × W} {c q s₁ e} {k : A → Prog Q A E W} (h : Stock R s (.ask c q .done) s₁ (.error e)) :
    Stock R s (.ask c q k) s₁ (.error e) := by
  cases h with
  | hit _ h => cases h
  | miss _ _ h => cases h
  | missFail t b => exact .missFail t b

/-- Lean's kernel gives one answer. -/
theorem Stock.det {s : Table Q A × W} {p : Prog Q A E W} {s₁ r} (h : Stock R s p s₁ r) : ∀ {s₂ r'}, Stock R s p s₂ r' → s₁ = s₂ ∧ r = r' := by
  induction h with
  | done s a => intro _ _ h'; cases h'; exact ⟨rfl, rfl⟩
  | fail s e => intro _ _ h'; cases h'; exact ⟨rfl, rfl⟩
  | act _ ih => intro _ _ h'; cases h' with | act h' => exact ih h'
  | hit t _ ih =>
    intro _ _ h'
    cases h' with
    | hit t' h' => rw [t] at t'; cases t'; exact ih h'
    | miss t' => rw [t] at t'; cases t'
    | missFail t' => rw [t] at t'; cases t'
  | miss t _ _ i₁ i₂ =>
    intro _ _ h'
    cases h' with
    | hit t' => rw [t] at t'; cases t'
    | miss _ b' h' => obtain ⟨e₁, e₂⟩ := i₁ b'; cases e₁; cases e₂; exact i₂ h'
    | missFail _ b' => cases (i₁ b').2
  | missFail t _ ih =>
    intro _ _ h'
    cases h' with
    | hit t' => rw [t] at t'; cases t'
    | miss _ b' => cases (ih b').2
    | missFail _ b' => obtain ⟨e₁, e₂⟩ := ih b'; cases e₂; exact ⟨e₁, rfl⟩

/-- What a table gives, Lean's kernel finds from it, and changes nothing but the table, by what that gave already. -/
theorem Re.runs {T : Table Q A} {p : Prog Q A E W} {b} (h : Re R T p b) : ∀ T₁, Good R T₁ → (∀ q a, T q = some a → T₁ q = some a) →
    Same R T T₁ → ∀ w, ∃ T₂, Stock R (T₁, w) p (T₂, w) (.ok b) ∧ Good R T₂ ∧ (∀ q a, T q = some a → T₂ q = some a) ∧ Same R T T₂ := by
  induction h with
  | done a => exact fun T₁ g m s w => ⟨T₁, .done _ _, g, m, s⟩
  | hit e _ ih => intro T₁ g m s w; obtain ⟨T₂, h, r⟩ := ih T₁ g m s w; exact ⟨T₂, .hit (m _ _ e) h, r⟩
  | @pass c q k y p a b e k' h₁ ct h₂ _ i₁ i₂ i₃ =>
    intro T₁ g m s w
    have its : Re R T (.ask c q .done) a := .pass e k' h₁ ct h₂ (.done _)
    cases there : T₁ q with
    | some a' =>
      have := ((s _ _).1 its).det (.hit there (.done _))
      subst this
      obtain ⟨T₂, h, r⟩ := i₃ T₁ g m s w
      exact ⟨T₂, .hit there h, r⟩
    | none =>
      obtain ⟨T₂, r₁, g₂, m₂, s₂⟩ := i₁ T₁ g m s w
      obtain ⟨T₃, r₂, g₃, m₃, s₃⟩ := i₂ T₂ g₂ m₂ s₂ w
      have a₃ : Re R T₃ (.ask true q .done) a := (s₃ _ _).1 (its.mode true rfl)
      obtain ⟨T₄, r₃, g₄, m₄, s₄⟩ := i₃ (keep c T₃ q a) (keep_good g₃ fun _ => .inr a₃) (fun _ _ h => keep_there (m₃ _ _ h))
        (s₃.trans (keep_same a₃)) w
      exact ⟨T₄, .miss there (by rw [Rules.body_state k']; exact r₁.bind _ rfl _ _ (by rw [ct]; exact r₂)) r₃, g₄, m₄, s₄⟩

/-- **Theorem.** To each run of slean's there's one of Lean's, from any table that gives the same: with the same answer, the same rest of what the
check knows, and a table that gives the same. -/
theorem Ours.right {s : Table Q A × W} {p s' r n} (h : Ours R s p s' r n) : Good R s.1 → ∀ T', Good R T' → Same R s.1 T' →
    ∃ T₁', Stock R (T', s.2) p (T₁', s'.2) r ∧ (∀ b, r = .ok b → Good R T₁' ∧ Same R s'.1 T₁') := by
  induction h with
  | done s a => exact fun _ T' g' m => ⟨T', .done _ _, fun _ _ => ⟨g', m⟩⟩
  | fail s e => exact fun _ T' g' m => ⟨T', .fail _ _, fun _ _ => ⟨g', m⟩⟩
  | act _ ih => intro g T' g' m; obtain ⟨T₁, h, j⟩ := ih g T' g' m; exact ⟨T₁, .act h, j⟩
  | seq h₁ _ i₁ i₂ =>
    intro g T' g' m
    obtain ⟨T₁, r₁, j₁⟩ := i₁ g T' g' m
    obtain ⟨g₁, m₁⟩ := j₁ _ rfl
    obtain ⟨T₂, r₂, j₂⟩ := i₂ (h₁.leaves g).1 T₁ g₁ m₁
    exact ⟨T₂, r₁.seq r₂, j₂⟩
  | seqFail _ ih => intro g T' g' m; obtain ⟨T₁, h, _⟩ := ih g T' g' m; exact ⟨T₁, h.seqFail, fun _ e => by cases e⟩
  | hit e =>
    intro g T' g' m
    obtain ⟨T₂, h, g₂, _, s₂⟩ := ((m _ _).1 (.hit e (.done _))).runs T' g' (fun _ _ h => h) .rfl _
    exact ⟨T₂, h, fun _ _ => ⟨g₂, m.trans s₂⟩⟩
  | miss k t h₁ _ ih =>
    intro g T' g' m
    obtain ⟨T₁, r₁, j⟩ := ih g T' g' m
    obtain ⟨g₁, m₁⟩ := j _ rfl
    exact ⟨_, .miss ((m.table (.inl k)).symm.trans t) (by rw [Rules.body_plain k]; exact r₁) (.done _ _), fun _ _ =>
      ⟨keep_good g₁ fun _ => .inl (.inl k), keep_both m₁ (.inl k) (h₁.leaves g).1 g₁⟩⟩
  | missFail k t _ ih =>
    intro g T' g' m
    obtain ⟨T₁, r₁, _⟩ := ih g T' g' m
    exact ⟨T₁, .missFail ((m.table (.inl k)).symm.trans t) (by rw [Rules.body_plain k]; exact r₁), fun _ e => by cases e⟩
  | @pass s c q s₁ y p T₂ w₂ a T₃ n m' l k h₁ ct h₂ kept i₁ i₂ =>
    intro g T' g' m
    cases there : T' q with
    | some a' =>
      obtain ⟨e, w, m'⟩ := (Ours.pass k h₁ ct h₂ kept).settled g _ ((m _ _).2 (.hit there (.done _)))
      cases e
      have w : w₂ = s.2 := w
      subst w
      exact ⟨T', .hit there (.done _ _), fun _ _ => ⟨g', m'.symm.trans m⟩⟩
    | none =>
      obtain ⟨T₁', r₁, j₁⟩ := i₁ g T' g' m
      obtain ⟨g₁', m₁⟩ := j₁ _ rfl
      have g₁ := (h₁.leaves g).1
      obtain ⟨T₂', r₂, j₂⟩ := i₂ g₁ T₁' g₁' m₁
      obtain ⟨g₂', m₂⟩ := j₂ _ rfl
      refine ⟨keep c T₂' q a, .miss there (by rw [Rules.body_state k]; exact r₁.bind _ rfl _ _ (by rw [ct]; exact r₂)) (.done _ _),
        fun b e => ?_⟩
      by_cases full : c = true
      · subst full
        have step := (h₂.leaves g₁).2.1 _ _ ((h₁.leaves g).2.2 (R.steady _) _ rfl).1
        have next := ((h₂.leaves g₁).2.2 (cont_steady ct) _ rfl).1
        have its : Re R T₂' (.ask true q .done) a := (g₂'.passed k ((m₂ _ _).1 step) ct).2 ((m₂ _ _).1 next)
        refine ⟨keep_good g₂' fun _ => .inr its, ?_⟩
        rcases kept with rfl | ⟨_, no, rfl, _⟩
        · exact m₂.trans (keep_same its)
        · exact ((Same.put_passed no ((m₂ _ _).2 its)).symm.trans m₂).trans (keep_same its)
      · have : keep c T₂' q a = T₂' := by unfold keep; simp [full]
        rw [this]
        rcases kept with rfl | ⟨h, _⟩
        · exact ⟨g₂', m₂⟩
        · exact absurd h full
  | @passFail s c q s₁ e n k h₁ ih =>
    intro g T' g' m
    cases there : T' q with
    | some a' => cases ((Ours.passFail k h₁).settled g _ ((m _ _).2 (.hit (c := c) there (.done _)))).1
    | none =>
      obtain ⟨T₁, r₁, _⟩ := ih g T' g' m
      exact ⟨T₁, .missFail there (by rw [Rules.body_state k]; exact r₁.bindFail _ rfl), fun _ e => by cases e⟩
  | @passFail' s c q s₁ y p s₂ e n m' k h₁ ct h₂ i₁ i₂ =>
    intro g T' g' m
    cases there : T' q with
    | some a' => cases ((Ours.passFail' k h₁ ct h₂).settled g _ ((m _ _).2 (.hit there (.done _)))).1
    | none =>
      obtain ⟨T₁, r₁, j₁⟩ := i₁ g T' g' m
      obtain ⟨g₁, m₁⟩ := j₁ _ rfl
      obtain ⟨T₂, r₂, _⟩ := i₂ (h₁.leaves g).1 T₁ g₁ m₁
      exact ⟨T₂, .missFail there (by rw [Rules.body_state k]; exact r₁.bind _ rfl _ _ (by rw [ct]; exact r₂)), fun _ e => by cases e⟩
  | found k h₁ _ e _ =>
    intro g T' g' m
    have same := ((h₁.leaves g).2.2 (R.steady _) _ rfl).2 rfl
    subst same
    obtain ⟨T₂, h, g₂, _, s₂⟩ := ((m _ _).1 (.hit e (.done _))).runs T' g' (fun _ _ h => h) .rfl _
    exact ⟨T₂, h, fun _ _ => ⟨g₂, m.trans s₂⟩⟩
  | @late s c q T₁ w₁ y T₂ w₂ a n m' k no h₁ ct h₂ there i₁ i₂ =>
    intro g T' g' m
    cases t : T' q with
    | some b => cases ((Ours.late k no h₁ ct h₂ there).settled g _ ((m _ _).2 (.hit t (.done _)))).1; exact absurd no (by
        obtain ⟨y', r', _⟩ := g' _ _ t k
        have r := (m _ _).2 r'
        cases (h₁.settled g _ r).1
        rw [m.table (.inr ⟨_, r, cont_none.1 ct⟩), t]; simp)
    | none =>
      obtain ⟨T₁', r₁, j₁⟩ := i₁ g T' g' m
      obtain ⟨g₁', m₁⟩ := j₁ _ rfl
      have g₁ := (h₁.leaves g).1
      obtain ⟨T₂', r₂, j₂⟩ := i₂ g₁ T₁' g₁' m₁
      obtain ⟨g₂', m₂⟩ := j₂ _ rfl
      have kp : Kept R T₂ q := .inr ⟨_, (h₂.leaves g₁).2.1 _ _ ((h₁.leaves g).2.2 (R.steady _) _ rfl).1, cont_none.1 ct⟩
      exact ⟨_, .miss t (by rw [Rules.body_state k]; exact r₁.bind _ rfl _ _ (by rw [ct]; exact r₂)) (.done _ _), fun _ _ =>
        ⟨keep_good g₂' fun _ => .inl (kp.same m₂), keep_both m₂ kp (h₂.leaves g₁).1 g₂'⟩⟩
  | @lateFail s c q T₁ w₁ y s₂ e n m' k no h₁ ct h₂ i₁ i₂ =>
    intro g T' g' m
    cases t : T' q with
    | some b => cases ((Ours.lateFail k no h₁ ct h₂).settled g _ ((m _ _).2 (.hit t (.done _)))).1
    | none =>
      obtain ⟨T₁', r₁, j₁⟩ := i₁ g T' g' m
      obtain ⟨g₁, m₁⟩ := j₁ _ rfl
      obtain ⟨T₂, r₂, _⟩ := i₂ (h₁.leaves g).1 T₁' g₁ m₁
      exact ⟨T₂, .missFail t (by rw [Rules.body_state k]; exact r₁.bind _ rfl _ _ (by rw [ct]; exact r₂)), fun _ e => by cases e⟩
  | known r _ ih =>
    intro g T' g' m
    obtain ⟨T₁, r₁, g₁, _, s₁⟩ := ((m _ _).1 r).runs T' g' (fun _ _ h => h) .rfl _
    obtain ⟨T₂, r₂, j⟩ := ih g T₁ g₁ (m.trans s₁)
    exact ⟨T₂, r₁.bind _ rfl _ _ r₂, j⟩

/-- **Theorem.** A check begins with an empty table. What slean's says then, a yes or an error, is what Lean's kernel says, which keeps
all that it finds. -/
theorem as_lean_says {w : W} {p : Prog Q A E W} {s r n} (h : Ours R (fun _ => none, w) p s r n) {s' r'}
    (h' : Stock R (fun _ => none, w) p s' r') : r' = r ∧ s'.2 = s.2 := by
  obtain ⟨T, r₁, _⟩ := h.right (fun _ _ e => by cases e) _ (fun _ _ e => by cases e) .rfl
  obtain ⟨e₁, e₂⟩ := h'.det r₁
  exact ⟨e₂, by rw [e₁]⟩

/-- **Control.** Why the state before a step that can differ is kept: here such a step says what it finds, and changes it. Lean's kernel has 0 for
the second question as well, by its table; the steps made again would give 1. -/
theorem why_one_is_kept :
    let R : Rules Unit Nat Empty Nat := {
      isState := fun _ => true, step := fun _ => .done 0, goes := fun _ => .differs, plain := fun _ _ => .done 0, steady := fun _ => .done _
      rest := fun _ _ _ => .act id fun w => .act (fun _ => 1) fun _ => .done w }
    ∃ T, Stock R (fun _ => none, 0) (.ask true () fun _ => .ask true () .done) (T, 1) (.ok 0) ∧
      ∃ T', Stock R (fun _ => none, 1) (R.body true ()) (T', 1) (.ok 1) := by
  intro R
  refine ⟨_, .miss rfl (.act (.act (.done _ _))) (.hit (a := 0) ?_ (.done _ _)), _, .act (.act (.done _ _))⟩
  simp [keep, entry]

/-! ## Where the machine has answered (`engines/slean-kernel/src/nbe/tables.rs`, spec 014 FR111)

What `decide` hands the kernel, a closed `Bool` that's compared with `true`, can be run as a program. Then the kernel's own way is left in its middle, and its
tables lack what Lean's kernel finds on its way to that `true`. From there on nobody asks them: the rest of the check either goes by nothing that's in them,
or it's made again. There's no rule here for a question that's left inside of another one whose answer is kept or given back, a form or a type: that one asks
at its end (`Vk::keep`, `Vk::whnf_core_from`), so the check is made again. -/

/-- The rest of what a check knows, in two parts: what's found by comparisons (`P`: the pairs found equal and different), and everything else (`V`: the
variables, how it compares, what its checks have found).

The closed `Bool`s that are compared with `true`: what the kernel does for one (`own`), and the ones of which the machine says `true`. Taken as given: Lean's
kernel comes to `true` for these as well, whatever is in its tables, and leaves all but these as it was, or it ends at a limit, or never. (That a run of the
machine's is right is `proofs/kernel-decide`'s; that Lean's kernel says so, too, is asked, `cargo xtask oracle decide-runs`. The next variable that it opens has
another number by then, and nothing goes by that.) -/
structure Machine (P V : Type) (R : Rules Q A E (P × V)) (B : Type) where
  yes : A
  own : B → Prog Q A E (P × V)
  says : B → Prop
  limit : E → Prop
  right : ∀ b, says b → ∀ s s' r, Stock R s (own b) s' r → (r = .ok yes ∧ s'.2.2 = s.2.2) ∨ ∃ e, r = .error e ∧ limit e

variable {P V B : Type} {R : Rules Q A E (P × V)}

/-- The rest of a check behind a question that's left to the machine: it asks for nothing that's kept, and goes by nothing that comparisons find. (It may put
something there.) When the machine is asked, then or at the end, makes no difference here. Another closed `Bool` can be the machine's, too; slean's leaves one
a check. -/
inductive Rest (M : Machine P V R B) : V → Prog Q A E (P × V) → V → Except E A → Prop
  | done v a : Rest M v (.done a) v (.ok a)
  | fail v e : Rest M v (.fail e) v (.error e)
  | act {v f k v₁ p v' r} : (∀ x, (f (x, v)).2 = v₁) → (∀ x, k (x, v) = p) → Rest M v₁ p v' r → Rest M v (.act f k) v' r
  | more {v b k v' r} : M.says b → Rest M v (k M.yes) v' r → Rest M v ((M.own b).bind k) v' r

/-- A run of slean's in which the machine answers a question: as before up to there, and then such a rest. -/
inductive Cut (M : Machine P V R B) : Table Q A × (P × V) → Prog Q A E (P × V) → V → Except E A → Prop
  | act {T w f k v' r} : Cut M (T, f w) (k w) v' r → Cut M (T, w) (.act f k) v' r
  | later {s c q k s₁ a n v' r} : Ours R s (.ask c q .done) s₁ (.ok a) n → Cut M s₁ (k a) v' r → Cut M s (.ask c q k) v' r
  | here {s b k v' r} : M.says b → Rest M s.2.2 (k M.yes) v' r → Cut M s ((M.own b).bind k) v' r

theorem Stock.unbind {R : Rules Q A E W} {f : A → Prog Q A E W} {p : Prog Q A E W} :
    ∀ {s s' : Table Q A × W} {r}, Stock R s (p.bind f) s' r →
      (∃ s₁ a, Stock R s p s₁ (.ok a) ∧ Stock R s₁ (f a) s' r) ∨ ∃ e, r = .error e ∧ Stock R s p s' (.error e) := by
  induction p with
  | done a => exact fun h => .inl ⟨_, a, .done _ _, h⟩
  | fail e => intro _ _ _ h; cases h; exact .inr ⟨e, rfl, .fail _ _⟩
  | ask c q k ih =>
    intro s s' r h
    cases h with
    | hit t h =>
      rcases ih _ h with ⟨s₁, a, h₁, h₂⟩ | ⟨e, rfl, h₁⟩
      · exact .inl ⟨s₁, a, .hit t h₁, h₂⟩
      · exact .inr ⟨e, rfl, .hit t h₁⟩
    | miss t b h =>
      rcases ih _ h with ⟨s₁, a, h₁, h₂⟩ | ⟨e, rfl, h₁⟩
      · exact .inl ⟨s₁, a, .miss t b h₁, h₂⟩
      · exact .inr ⟨e, rfl, .miss t b h₁⟩
    | missFail t b => exact .inr ⟨_, rfl, .missFail t b⟩
  | act g k ih =>
    intro s s' r h
    cases h with
    | act h =>
      rcases ih _ h with ⟨s₁, a, h₁, h₂⟩ | ⟨e, rfl, h₁⟩
      · exact .inl ⟨s₁, a, .act h₁, h₂⟩
      · exact .inr ⟨e, rfl, .act h₁⟩

/-- Such a rest gives what Lean's kernel gives, whatever its tables have, and whatever comparisons have found: or that one ends at a limit. -/
theorem Rest.right {M : Machine P V R B} {v p v' r} (h : Rest M v p v' r) : ∀ {T x s' r'}, Stock R (T, (x, v)) p s' r' →
    (r' = r ∧ s'.2.2 = v') ∨ ∃ e, r' = .error e ∧ M.limit e := by
  induction h with
  | done v a => intro _ _ _ _ h; cases h; exact .inl ⟨rfl, rfl⟩
  | fail v e => intro _ _ _ _ h; cases h; exact .inl ⟨rfl, rfl⟩
  | @act v f k v₁ p v' r hf hk _ ih =>
    intro T x s' r' h
    cases h with
    | act h =>
      rw [hk] at h
      have e : f (x, v) = ((f (x, v)).1, v₁) := by rw [← hf x]
      rw [e] at h
      exact ih h
  | @more v b k v' r says _ ih =>
    intro T x s' r' h
    rcases h.unbind with ⟨s₁, a, h₁, h₂⟩ | ⟨e, rfl, h₁⟩
    · rcases M.right b says _ _ _ h₁ with ⟨e, same⟩ | ⟨e, c, _⟩
      · cases e
        obtain ⟨T₁, x₁, v₁⟩ := s₁
        cases (same : v₁ = v)
        exact ih h₂
      · cases c
    · rcases M.right b says _ _ _ h₁ with ⟨c, _⟩ | ⟨e', c, l⟩
      · cases c
      · cases c; exact .inr ⟨_, rfl, l⟩

/-- **Theorem.** To a run of slean's in which the machine answers there's no other answer of Lean's kernel, from any table that gives the same: it gives
that one, or ends at a limit. -/
theorem Cut.right {M : Machine P V R B} {s p v' r} (h : Cut M s p v' r) : Good R s.1 → ∀ T', Good R T' → Same R s.1 T' →
    ∀ {s' r'}, Stock R (T', s.2) p s' r' → (r' = r ∧ s'.2.2 = v') ∨ ∃ e, r' = .error e ∧ M.limit e := by
  induction h with
  | act _ ih => intro g T' g' m s' r' h; cases h with | act h => exact ih g T' g' m h
  | @later s c q k s₁ a n v' r h₁ _ ih =>
    intro g T' g' m s' r' h
    obtain ⟨T₁, r₁, j⟩ := h₁.right g T' g' m
    obtain ⟨g₁, m₁⟩ := j _ rfl
    have h : Stock R (T', s.2) ((Prog.ask c q .done).bind k) s' r' := h
    rcases h.unbind with ⟨s₂, a', h₂, h₃⟩ | ⟨e, rfl, h₂⟩
    · obtain ⟨e₁, e₂⟩ := r₁.det h₂
      cases e₁; cases e₂
      exact ih (h₁.leaves g).1 T₁ g₁ m₁ h₃
    · cases (r₁.det h₂).2
  | here says rest => intro g T' g' m s' r' h; exact (Rest.more says rest).right h

/-- **Theorem.** A check begins with an empty table. Where the machine has answered in it and nobody has asked the tables since, what slean says is what
Lean's kernel says, a yes or an error, unless that one ends at a limit (or never). -/
theorem as_lean_says_after_the_machine {M : Machine P V R B} {w p v' r} (h : Cut M (fun _ => none, w) p v' r) {s' r'}
    (h' : Stock R (fun _ => none, w) p s' r') : (r' = r ∧ s'.2.2 = v') ∨ ∃ e, r' = .error e ∧ M.limit e :=
  h.right (fun _ _ e => by cases e) _ (fun _ _ e => by cases e) .rfl h'

/-- **Control.** Why nobody may ask then: here the answer to the one question is how many pairs have been found equal. Lean's kernel asks for it on the way to
`true`, with none found, and has that answer from then on. Whoever asks for the first time after a pair was found hears of one. -/
theorem why_nobody_asks_after_the_machine :
    let R : Rules Unit Nat Empty (Nat × Unit) := {
      isState := fun _ => false, step := fun _ => .done 0, goes := fun _ => .differs, rest := fun _ _ _ => .done 0, steady := fun _ => .done _
      plain := fun _ _ => .act id fun w => .done w.1 }
    let own : Prog Unit Nat Empty (Nat × Unit) := .ask true () fun _ => .done 7
    let last : Prog Unit Nat Empty (Nat × Unit) := .act (fun w => (w.1 + 1, w.2)) fun _ => .ask true () .done
    (∃ s, Stock R (fun _ => none, (0, ())) (own.bind fun _ => last) s (.ok 0)) ∧ ∃ s, Stock R (fun _ => none, (0, ())) last s (.ok 1) := by
  intro R own last
  refine ⟨⟨_, .miss (a := 0) rfl (.act (.done _ _)) (.act (.hit (a := 0) ?_ (.done _ _)))⟩, _, .act (.miss (a := 1) rfl (.act (.done _ _)) (.done _ _))⟩
  simp [keep, entry]

#print axioms known_later
#print axioms Re.both_modes
#print axioms Ours.right
#print axioms as_lean_says
#print axioms why_one_is_kept
#print axioms as_lean_says_after_the_machine
#print axioms why_nobody_asks_after_the_machine

end States
