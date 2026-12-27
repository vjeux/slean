/-!
# The hint of an error that nobody reads (spec 023 FR135, spec 006 FR19)

A term that waits for its type is tried again and again. Where such a try ends with an error, `resumePostponed` with
`postponeOnError` drops it and puts back the state that the try began with. Two of these errors have a hint that's dear to
make: it names the constants that end in `.f`, and every constant there is gets looked at for that. slean tells the elaborator
beforehand that the error will be dropped, and then the hint isn't made.

What has to hold: **a try with the hint and one without it do the same** (`resume_same`): they give the same answer, end with
the same error where one isn't dropped, and leave the same state, whatever the term and the state.

## The model

The state (`St`) is `used`, what the elaborator goes by (metavariables, the environment) and what stays where a state is put
back (the names given out, the traces, what a program did elsewhere), and `shown`, what's only shown and is put back (messages
and info trees). An error (`Err`) is its `kind`, by which it's caught, and what it says.

`Way` is what may stand between `resumePostponed` and the throw. `step` is any computation that isn't told what becomes of its
error: it's the same with both. `told` is the throw: with the hint it says more, and leaves the hint's suggestions in the info
tree. The names of a dotted name's hint are printed there, too, which a trace shows, and for which a package can have a program
of its own. So the hint is left out only where nobody can tell (`unseen`), else a dropped error has it as well.
`tries` is a field or a dotted name looked for in one type after the other, each unfolded once more. `around` is what's
done to the info tree when an error passes by. `orElse` is one elaborator after the other for a kind of syntax. `oneOf` is the
readings of an overloaded name, each from the same state: one is chosen, or none came out right, and all of their errors make
one.

`back` is what `restore` makes of `used`: that of before, but for what stays. `drops` is which kinds of errors `resumePostponed`
drops.

## What's taken for granted

- A told error is one that `resumePostponed` drops, and so is the one that's made of the errors of all readings.
- Where no trace option is set, and the formatter and the parenthesizers of an identifier are Lean's own, making a hint comes out
  right and changes what's shown alone (`quiet`). For a field's hint that's so everywhere: its names are printed with the message.
  (Heartbeats aren't part of the state: without the hint fewer are counted.)
- It's thrown at a type whose head is no constant. For such a type `unfoldDefinition?` answers `none` and does nothing else
  (`unknown`), so nothing is tried after a told error.
- What an error passes by on its way, and what chooses among the readings, looks neither at the error's words, nor at what's
  shown, nor at a reading that ended with an error.

| here | in the code | as read |
|---|---|---|
| `resume` | `ports/slean-lean/src/elab/synthetic_m_vars.rs` `resume_postponed` | `094a8964` |
| `Way.run`: the error's fate, handed on | `ports/slean-lean/src/elab/synthetic_m_vars.rs` `resume_elab_term` | `9d019832` |
| the same | `ports/slean-lean/src/elab/term/term_elab_m.rs` `elab_term_aux` | `46d3688d` |
| `orElse` | `ports/slean-lean/src/elab/term/term_elab_m.rs` `elab_using_elab_fns_aux` | `dbe0fab3` |
| `around` | `ports/slean-lean/src/elab/term/term_elab_m.rs` `with_term_info_context_r` | `68a838a8` |
| `oneOf`: a reading, and the state put back | `ports/slean-lean/src/elab/term/term_elab_m.rs` `observing_r` | `f7c16db5` |
| `oneOf`: the one that's chosen | `ports/slean-lean/src/elab/term/term_elab_m.rs` `apply_result_r` | `fc2e9973` |
| `oneOf` | `ports/slean-lean/src/elab/app.rs` `elab_app_aux` | `3f209e0b` |
| `choose`: by the readings that came out right alone | `ports/slean-lean/src/elab/app.rs` `get_successes` | `c4cf2747` |
| `merge` | `ports/slean-lean/src/elab/app.rs` `merge_failures` | `1b90602e` |
| the readings, one after the other | `ports/slean-lean/src/elab/app.rs` `elab_app_fn` | `cf234911` |
| the same for one name | `ports/slean-lean/src/elab/app.rs` `elab_app_fn_resolutions` | `75c4d11a` |
| `bind`: the fields, one after the other | `ports/slean-lean/src/elab/app.rs` `elab_app_lvals_aux_loop` | `98518fa6` |
| `tries` for a field | `ports/slean-lean/src/elab/app.rs` `resolve_lval_loop` | `6ea5b359` |
| `tries` for a dotted name | `ports/slean-lean/src/elab/app.rs` `resolve_dotted_ident_fn_go` | `e2cf5e86` |
| `unknown` | `ports/slean-lean/src/meta/whnf.rs` `head_stays_folded` | `85a1b123` |
| `told` of a dotted name | `ports/slean-lean/src/elab/app.rs` `resolve_dotted_ident_fn_throw_no_expected_type` | `4600b6e5` |
| `told`: the hint | `ports/slean-lean/src/elab/app.rs` `names_for_a_hint` | `2231fd36` |
| `unseen` | `ports/slean-lean/src/pp/pretty_printer.rs` `prints_unseen` | `9e1cd1c9` |
-/

namespace ErrorsThatNobodyReads

/-- What becomes of the error that a computation may end with. -/
inductive ErrorIs where
  | read
  | dropped

/-- An error: its kind, by which it's caught, and what it says. -/
structure Err (K W : Type) where
  kind : K
  says : W

/-- The state: what the elaborator goes by, and what's only shown. -/
structure St (U S : Type) where
  used : U
  shown : S

/-- A computation of the elaborator's. -/
abbrev M (U S K W α : Type) := St U S → Except (Err K W) α × St U S

/-- What's the same for all of it: which errors `resumePostponed` drops, and what `restore` makes of `used`, given that of before
and that of now. -/
structure Rules (U K : Type) where
  drops : K → Bool
  back : U → U → U

variable {U S K W : Type} (r : Rules U K)

/-- `s` put back, now that the state is `t`. -/
def Rules.restore (s t : St U S) : St U S := { used := r.back s.used t.used, shown := s.shown }

/-- A told error, whose kind is dropped: what it says, and its hint. -/
structure Told (r : Rules U K) (S W : Type) where
  kind : K
  dropped : r.drops kind = true
  says : W
  /-- Makes the hint: what the error says with it. That's any computation, and can end with an error of its own. -/
  hint : M U S K W W
  /-- Whether nobody can tell that it was made. -/
  unseen : U → Bool
  quiet : ∀ s, unseen s.used = true → ∃ says shown, hint s = (.ok says, { s with shown })

def Told.throw {r : Rules U K} {α : Type} (x : Told r S W) (e : ErrorIs) : M U S K W α := fun s =>
  match e, x.unseen s.used with
  | .dropped, true => (.error { kind := x.kind, says := x.says }, s)
  | _, _ =>
    match x.hint s with
    | (.ok says, s) => (.error { kind := x.kind, says }, s)
    | (.error y, s) => (.error y, s)

/-- What a field or a dotted name is looked for in: at a type whose head is known by any computation, else it's the told error. -/
structure Types (r : Rules U K) (S W α : Type) where
  T : Type
  known : T → Bool
  find : T → M U S K W α
  told : Told r S W
  /-- Errors that aren't caught here (a postponement). -/
  caught : K → Bool
  unfold : T → M U S K W (Option T)
  unknown : ∀ t, known t = false → unfold t = fun s => (.ok none, s)
  /-- The errors of the types before are logged when none is left. -/
  log : List (Err K W) → U → S → S
  /-- After as many rounds as you like: it goes on in both alike. -/
  onAndOn : M U S K W α

def Types.tries {r : Rules U K} {α : Type} (y : Types r S W α) (e : ErrorIs) : Nat → y.T → List (Err K W) → M U S K W α
  | 0, _, _ => y.onAndOn
  | n + 1, t, before => fun s =>
    match (if y.known t then y.find t else y.told.throw e) s with
    | (.ok a, s) => (.ok a, s)
    | (.error x, s) =>
      if y.caught x.kind then
        match y.unfold t s with
        | (.ok (some t), s) => y.tries e n t (before ++ [x]) s
        | (.ok none, s) => (.error x, { s with shown := y.log before s.used s.shown })
        | (.error x, s) => (.error x, s)
      else (.error x, s)

/-- The readings of an overloaded name: how one is chosen, by those that came out right alone, and what the errors of all make. -/
structure Readings (r : Rules U K) (S W α : Type) where
  /-- Whether an error of this kind is a reading's result, or ends all of it (a postponement). -/
  isResult : K → Bool
  choose : List (α × St U S) → M U S K W (Option (α × St U S))
  kind : K
  dropped : r.drops kind = true
  merge : List (Except (Err K W) α × St U S) → W × (S → S)

/-- What came out of a reading, if it came out right. -/
def right {α : Type} : Except (Err K W) α × St U S → Option (α × St U S)
  | (.ok a, s) => some (a, s)
  | (.error _, _) => none

/-- `n` readings, each from the state that's put back after the one before. -/
def readings {α : Type} (isResult : K → Bool) (f : Nat → M U S K W α) :
    Nat → M U S K W (List (Except (Err K W) α × St U S))
  | 0 => fun s => (.ok [], s)
  | n + 1 => fun s =>
    match readings isResult f n s with
    | (.error x, s) => (.error x, s)
    | (.ok l, s) =>
      match f n s with
      | (.ok a, t) => (.ok (l ++ [(.ok a, t)]), r.restore s t)
      | (.error x, t) =>
        if isResult x.kind then (.ok (l ++ [(.error x, t)]), r.restore s t)
        else (.error x, if r.drops x.kind then r.restore s t else t)

def Readings.pick {r : Rules U K} {α : Type} (y : Readings r S W α) (l : List (Except (Err K W) α × St U S)) : M U S K W α :=
  fun s =>
  match l with
  | [(x, t)] => (x, r.restore t s)
  | l =>
    match y.choose (l.filterMap right) s with
    | (.ok (some (a, t)), s) => (.ok a, r.restore t s)
    | (.ok none, s) => (.error { kind := y.kind, says := (y.merge l).1 }, { s with shown := (y.merge l).2 s.shown })
    | (.error x, s) => (.error x, s)

/-- What may stand between `resumePostponed` and the throw. -/
inductive Way (r : Rules U K) (S W : Type) : Type → Type 1 where
  | step {α : Type} (f : M U S K W α) : Way r S W α
  | bind {α β : Type} (w : Way r S W β) (k : β → Way r S W α) : Way r S W α
  | told {α : Type} (x : Told r S W) : Way r S W α
  | tries {α : Type} (y : Types r S W α) (rounds : Nat) (t : y.T) : Way r S W α
  | around {α : Type} (w : Way r S W α) (passes : U → S → S) : Way r S W α
  | orElse {α : Type} (w : Way r S W α) (next : K → Bool) (v : Way r S W α) : Way r S W α
  | oneOf {α : Type} (y : Readings r S W α) (n : Nat) (w : Nat → Way r S W α) : Way r S W α

def Way.run {r : Rules U K} {α : Type} (e : ErrorIs) : Way r S W α → M U S K W α
  | .step f => f
  | .bind w k => fun s =>
    match w.run e s with
    | (.ok a, s) => (k a).run e s
    | (.error x, s) => (.error x, s)
  | .told x => x.throw e
  | .tries y n t => y.tries e n t []
  | .around w passes => fun s =>
    match w.run e s with
    | (.ok a, s) => (.ok a, s)
    | (.error x, s) => (.error x, { s with shown := passes s.used s.shown })
  | .orElse w next v => fun s =>
    match w.run e s with
    | (.ok a, s) => (.ok a, s)
    | (.error x, t) => if next x.kind then v.run e (r.restore s t) else (.error x, t)
  | .oneOf y n w => fun s =>
    match readings r y.isResult (fun i => (w i).run e) n s with
    | (.ok l, s) => y.pick l s
    | (.error x, s) => (.error x, s)

/-- `resumePostponed` with `postponeOnError`: an error that it drops is as if nothing had been tried. -/
def resume {α : Type} (w : M U S K W α) : M U S K W (Option α) := fun s =>
  match w s with
  | (.ok a, t) => (.ok (some a), t)
  | (.error x, t) => if r.drops x.kind then (.ok none, r.restore s t) else (.error x, t)

variable {α : Type}

/-- Two ends of a computation: all the same, or two errors of one kind that's dropped, and what the elaborator goes by the same. -/
def Same (a b : Except (Err K W) α × St U S) : Prop :=
  a = b ∨ ∃ x y s t, a = (.error x, s) ∧ b = (.error y, t) ∧ x.kind = y.kind ∧ r.drops x.kind = true ∧ s.used = t.used

theorem Same.rfl {a : Except (Err K W) α × St U S} : Same r a a := .inl _root_.rfl

theorem Same.restore {s t u : St U S} (h : t.used = u.used) : r.restore s t = r.restore s u := by
  simp [Rules.restore, h]

theorem throw_same {r : Rules U K} (x : Told r S W) (s : St U S) : Same r (x.throw (α := α) .dropped s) (x.throw .read s) := by
  by_cases h : x.unseen s.used = true
  · obtain ⟨says, shown, hw⟩ := x.quiet s h
    exact .inr ⟨⟨x.kind, x.says⟩, ⟨x.kind, says⟩, s, { s with shown }, by simp only [Told.throw, h], by simp only [Told.throw, hw],
      rfl, x.dropped, rfl⟩
  · -- it's made for both
    have h : x.unseen s.used = false := by simpa using h
    simp only [Told.throw, h]
    exact .rfl r

theorem tries_same {r : Rules U K} (y : Types r S W α) (n : Nat) :
    ∀ (t : y.T) (before : List (Err K W)) (s : St U S), Same r (y.tries .dropped n t before s) (y.tries .read n t before s) := by
  induction n with
  | zero => exact fun _ _ _ => .rfl r
  | succ n ih =>
    intro t before s
    unfold Types.tries
    by_cases hk : y.known t = true
    · -- a type that's known: nothing is told there
      simp only [hk, ite_true]
      split
      · exact .rfl r
      · split
        · split
          · exact ih _ _ _
          · exact .rfl r
          · exact .rfl r
        · exact .rfl r
    · -- the told error, and nothing to unfold after it
      have hk : y.known t = false := by simpa using hk
      simp only [hk, Bool.false_eq_true, ite_false, y.unknown t hk]
      rcases throw_same (α := α) y.told s with h | ⟨x, z, s₁, s₂, hx, hz, hkind, hd, hu⟩
      · rw [h]
        exact .rfl r
      · simp only [hx, hz, ← hkind]
        split
        · exact .inr ⟨_, _, _, _, rfl, rfl, hkind, hd, hu⟩
        · exact .inr ⟨_, _, _, _, rfl, rfl, hkind, hd, hu⟩

/-- Two lists of readings: each pair of ends is the same in the sense of `Same`. -/
inductive SameList : List (Except (Err K W) α × St U S) → List (Except (Err K W) α × St U S) → Prop where
  | nil : SameList [] []
  | cons (h : Same r a b) (t : SameList l m) : SameList (a :: l) (b :: m)

theorem SameList.append {l m l' m' : List (Except (Err K W) α × St U S)} (h : SameList r l m) (h' : SameList r l' m') :
    SameList r (l ++ l') (m ++ m') := by
  induction h with
  | nil => exact h'
  | cons h _ ih => exact .cons h ih

theorem right_same {a b : Except (Err K W) α × St U S} (h : Same r a b) : right a = right b := by
  rcases h with rfl | ⟨x, y, s, t, rfl, rfl, -⟩ <;> rfl

theorem rights_same {l m : List (Except (Err K W) α × St U S)} (h : SameList r l m) : l.filterMap right = m.filterMap right := by
  induction h with
  | nil => rfl
  | cons h _ ih => simp [List.filterMap_cons, right_same r h, ih]

theorem pick_same {r : Rules U K} (y : Readings r S W α) {l m : List (Except (Err K W) α × St U S)} (h : SameList r l m)
    (s : St U S) : Same r (y.pick l s) (y.pick m s) := by
  have many : ∀ l m : List (Except (Err K W) α × St U S), SameList r l m →
      Same r
        (match y.choose (l.filterMap right) s with
        | (.ok (some (a, t)), s) => (.ok a, r.restore t s)
        | (.ok none, s) => (.error { kind := y.kind, says := (y.merge l).1 }, { s with shown := (y.merge l).2 s.shown })
        | (.error x, s) => (.error x, s))
        (match y.choose (m.filterMap right) s with
        | (.ok (some (a, t)), s) => (.ok a, r.restore t s)
        | (.ok none, s) => (.error { kind := y.kind, says := (y.merge m).1 }, { s with shown := (y.merge m).2 s.shown })
        | (.error x, s) => (.error x, s)) := by
    intro l m h
    rw [rights_same r h]
    split
    · exact .rfl r
    · exact .inr ⟨_, _, _, _, rfl, rfl, rfl, y.dropped, rfl⟩
    · exact .rfl r
  cases h with
  | nil => exact many _ _ .nil
  | cons h t =>
    cases t with
    | nil =>
      rcases h with rfl | ⟨x, z, s₁, s₂, rfl, rfl, hk, hd, hu⟩
      · exact .rfl r
      · exact .inr ⟨x, z, _, _, rfl, rfl, hk, hd, by simp [Rules.restore, hu]⟩
    | cons h' t' => exact many _ _ (.cons h (.cons h' t'))

theorem readings_same (isResult : K → Bool) (f g : Nat → M U S K W α) (h : ∀ i s, Same r (f i s) (g i s)) (n : Nat) (s : St U S) :
    (∃ l m t, readings r isResult f n s = (.ok l, t) ∧ readings r isResult g n s = (.ok m, t) ∧ SameList r l m) ∨
      ∃ x y t u, readings r isResult f n s = (.error x, t) ∧ readings r isResult g n s = (.error y, u) ∧
        ((x = y ∧ t = u) ∨ (x.kind = y.kind ∧ r.drops x.kind = true ∧ t.used = u.used)) := by
  induction n with
  | zero => exact .inl ⟨[], [], s, rfl, rfl, .nil⟩
  | succ n ih =>
    rcases ih with ⟨l, m, t, hf, hg, hl⟩ | ⟨x, y, t, u, hf, hg, hx⟩
    · simp only [readings, hf, hg]
      rcases h n t with he | ⟨x, y, t₁, t₂, hx, hy, hk, hd, hu⟩
      · rw [he]
        split
        · exact .inl ⟨_, _, _, rfl, rfl, hl.append r (.cons (.rfl r) .nil)⟩
        · split
          · exact .inl ⟨_, _, _, rfl, rfl, hl.append r (.cons (.rfl r) .nil)⟩
          · exact .inr ⟨_, _, _, _, rfl, rfl, .inl ⟨rfl, rfl⟩⟩
      · simp only [hx, hy, ← hk, hd, ite_true]
        split
        · refine .inl ⟨_, _, _, rfl, ?_, hl.append r (.cons (.inr ⟨x, y, t₁, t₂, rfl, rfl, hk, hd, hu⟩) .nil)⟩
          rw [Same.restore r hu]
        · exact .inr ⟨_, _, _, _, rfl, rfl, .inr ⟨hk, hd, by simp [Rules.restore, hu]⟩⟩
    · refine .inr ⟨x, y, t, u, ?_, ?_, hx⟩ <;> simp [readings, hf, hg]

/-- **With the hint and without it, a way comes to the same end**: the same result and state, or an error that's dropped. -/
theorem run_same {r : Rules U K} (w : Way r S W α) : ∀ s, Same r (w.run .dropped s) (w.run .read s) := by
  induction w with
  | step f => exact fun _ => .rfl r
  | bind w k ihw ihk =>
    intro s
    rcases ihw s with h | ⟨x, y, t, u, hx, hy, hk, hd, hu⟩
    · simp only [Way.run, h]
      split
      · exact ihk _ _
      · exact .rfl r
    · exact .inr ⟨x, y, t, u, by simp [Way.run, hx], by simp [Way.run, hy], hk, hd, hu⟩
  | told x => exact throw_same x
  | tries y n t => exact tries_same y n t []
  | around w passes ih =>
    intro s
    rcases ih s with h | ⟨x, y, t, u, hx, hy, hk, hd, hu⟩
    · simp only [Way.run, h]
      exact .rfl r
    · simp only [Way.run, hx, hy]
      exact .inr ⟨x, y, _, _, rfl, rfl, hk, hd, hu⟩
  | orElse w next v ihw ihv =>
    intro s
    rcases ihw s with h | ⟨x, y, t, u, hx, hy, hk, hd, hu⟩
    · simp only [Way.run, h]
      split
      · exact .rfl r
      · split
        · exact ihv _
        · exact .rfl r
    · simp only [Way.run, hx, hy, ← hk, Same.restore r hu]
      split
      · exact ihv _
      · exact .inr ⟨x, y, t, u, rfl, rfl, hk, hd, hu⟩
  | oneOf y n w ih =>
    intro s
    rcases readings_same r y.isResult _ _ (fun i => ih i) n s with ⟨l, m, t, hf, hg, hl⟩ | ⟨x, z, t, u, hf, hg, hx⟩
    · simp only [Way.run, hf, hg]
      exact pick_same y hl t
    · simp only [Way.run, hf, hg]
      rcases hx with ⟨rfl, rfl⟩ | ⟨hk, hd, hu⟩
      · exact .rfl r
      · exact .inr ⟨x, z, t, u, rfl, rfl, hk, hd, hu⟩

/-- **A try with the hint and one without it do the same.** -/
theorem resume_same {r : Rules U K} (w : Way r S W α) : resume r (w.run .dropped) = resume r (w.run .read) := by
  funext s
  rcases run_same w s with h | ⟨x, y, t, u, hx, hy, hk, hd, hu⟩
  · simp only [resume, h]
  · simp only [resume, hx, hy, ← hk, hd, ite_true, Same.restore r hu]

/-- The model has room for the difference: where an error is read, the one with the hint isn't the one without it. -/
theorem read_differs : ∃ (r : Rules Unit Unit) (w : Way r Nat Nat Unit), w.run .dropped ⟨(), 0⟩ ≠ w.run .read ⟨(), 0⟩ :=
  ⟨⟨fun _ => true, fun a _ => a⟩, .told ⟨(), rfl, 0, fun s => (.ok 1, s), fun _ => true, fun s _ => ⟨1, s.shown, rfl⟩⟩,
    by simp [Way.run, Told.throw]⟩

/-- Why it's asked whether anybody can tell: a trace that's left while the hint is made stays when the state is put back. -/
theorem unasked_differs : ∃ (r : Rules Nat Unit) (x : Told r Unit Unit) (s : St Nat Unit),
    resume r (α := Unit) (fun s => (.error { kind := x.kind, says := x.says }, s)) s ≠ resume r (x.throw .read) s :=
  ⟨⟨fun _ => true, fun _ now => now⟩, ⟨(), rfl, (), fun s => (.ok (), { s with used := s.used + 1 }), fun _ => false, by simp⟩,
    ⟨0, ()⟩, by simp [resume, Told.throw, Rules.restore]⟩

end ErrorsThatNobodyReads

#print axioms ErrorsThatNobodyReads.run_same
#print axioms ErrorsThatNobodyReads.resume_same
#print axioms ErrorsThatNobodyReads.read_differs
#print axioms ErrorsThatNobodyReads.unasked_differs
