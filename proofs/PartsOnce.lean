/-!
# A walk over a level or a term that works out once what it asks of a part, and counts as often as Lean's (spec 001 FR5)

Lean's `Level.normalize` and `hasAssignableLevelMVar` go through a part of a level as often as it occurs, and what they allocate is what they count
in heartbeats. A `simp` lemma that applies to everything makes levels with a part several times, and that part has one several times, and so on: the
count doubles with each step, and it's what stops Lean. In slean a level is there once. So ours works out once what it asks of a part, keeps the answer with
the heartbeats that the walk below it took, and counts these again where it asks the same again (`Parts`, `ports/slean-meta-arena/src/beats.rs`). What it does
without asking, as the arguments of a `max` in a `max` go into the sort one by one, is a `body`'s own, and as in Lean.

What has to hold: **the same answer and the same count.** `Step` is what a walk does at a level: it ends with an answer, it counts, or it asks for another
level's answer and goes on by that. (Not only for a part: `normalize` asks for a `max` that it has made of an `imax`.) `Plain` is the walk that keeps
nothing, `Kept` the one that keeps, and each may be of any `body`. So "level" below is whatever has parts.

The same goes for a definition's unfolding: `smartUnfoldingReduce?` goes through all that the definition's body becomes, its arguments included, and most of
that has nothing to reduce. Whether a part is one of these is what's asked here, and the count is what Lean's walk takes for it.

* `kept_is_plain`: from a table that's right, whatever is in it, the one that keeps ends with the answer of the one that doesn't. It has counted what that
  one counts, up to the counter's greatest number, where it stays (`sat`: 2 ^ 64 - 1 in the code). And its table is right again.
* `kept_ends`: where the one that keeps nothing ends, the other one does, too.
* `a_question`: the two together for a question, which begins with an empty table.
* A control: with a table that's kept from one question to the next, the answer can be one from before a metavariable's depth had changed
  (`Controls.a_table_from_before`). So each question about levels has a table of its own. Whether a part of a term has something to reduce goes by the term
  alone, which stays: so there one table serves the whole walk (`kept_is_plain` begins with any table that's right, and leaves one).

Two more walks are such ones, whose counter nobody reads: the one that writes a level as Lean's object, and the one that asks something of each
metavariable of a level (`Seen`: it keeps only that a part was right, and ends where one isn't; `seen_is_plain`).

Not here: what Lean's functions count at each step (the test `a_walk_over_a_level_counts_what_leans_does` has numbers from stock Lean); and what a walk
does beside answering and counting. Lean's panics where nobody declares a metavariable, each time that it comes there, so the answer of a part with such a
one is dropped (`Kept.dropped`). Every other step only reads.

| here | in the code | as read |
|---|---|---|
| `Kept.count`, `sat` | `ports/slean-meta-arena/src/beats.rs` `Parts::count` | `6ab704b9` |
| `Kept.known`, `Kept.anew`, `Kept.dropped` | `ports/slean-meta-arena/src/beats.rs` `Parts::part` | `4db9e076` |
| `Way`; `Kept.straight`: a part that's gone into with no look at the table; a `body` | `ports/slean-meta-arena/src/level.rs` `has_assignable_in` | `b4b18b4f` |
| the same | `ports/slean-meta-arena/src/level.rs` `normalize_in` | `0b899873` |
| a `body` | `ports/slean-meta-arena/src/level.rs` `normalize_anew` | `cb0bb4e2` |
| `a_question`: the table is one question's | `ports/slean-meta-arena/src/level.rs` `has_assignable` | `132aabff` |
| the same | `ports/slean-meta-arena/src/level.rs` `normalize` | `d172db4f` |
| a `body`: whether a term has nothing to reduce | `ports/slean-lean/src/meta/arena.rs` `is_left_alone` | `c65ebcef` |
| its table goes on from one part to the next | `ports/slean-lean/src/meta/arena.rs` `smart_unfolding_reduce_in` | `97900f2f` |
| `Kept.known`: an object that was made for it | `ports/slean-lean/src/meta/arena_codec.rs` `Out::known_level` | `fc39f647` |
| `Kept.anew`, `keeps` | `ports/slean-lean/src/meta/arena_codec.rs` `Out::found_level` | `1bc08472` |
| `Seen` | `ports/slean-lean/src/meta/simp_foreign.rs` `levels_all` | `adb6030f` |
-/

namespace PartsOnce

variable {L R : Type} [DecidableEq L]

/-- What a walk does at a level. -/
inductive Step (L R : Type) where
  | done (r : R)
  | count (n : Nat) (next : Step L R)
  | ask (l : L) (go : R → Step L R)

/-- The walk that keeps nothing: from here it ends with `r` and counts `n`. -/
inductive Plain (body : L → Step L R) : Step L R → R → Nat → Prop where
  | done : Plain body (.done r) r 0
  | count : Plain body s r n → Plain body (.count k s) r (k + n)
  | ask : Plain body (body l) x m → Plain body (go x) r n → Plain body (.ask l go) r (m + n)

/-- What the counter shows, whose greatest number is `top`. -/
def sat (top n : Nat) : Nat := min n top

abbrev Table (L R : Type) := L → Option (R × Nat)

def Table.set (t : Table L R) (l : L) (v : R × Nat) : Table L R := fun x => if x = l then some v else t x

/-- What the walk that keeps does with a level that it asks for: it may keep its answer; it looks for one and drops what it finds out (where the walk met a
metavariable that nobody declares: Lean's panics each time that it comes there); or it goes on into the level, with no look at the table. -/
inductive Way where
  | keep
  | drop
  | straight

/-- The walk that keeps the answers of the levels that `keeps` says: from here, with the table `t` and the counter at `b`, it ends with `r`, the counter
at the second number, and the second table. -/
inductive Kept (body : L → Step L R) (keeps : L → Way) (top : Nat) : Table L R → Nat → Step L R → R → Nat → Table L R → Prop where
  | done : Kept body keeps top t b (.done r) r b t
  | count : Kept body keeps top t (sat top (b + k)) s r b' t' → Kept body keeps top t b (.count k s) r b' t'
  /-- It has been there: the answer from before, and its count again. -/
  | known : t l = some (x, m) → Kept body keeps top t (sat top (b + m)) (go x) r b' t' → Kept body keeps top t b (.ask l go) r b' t'
  /-- It comes there for the first time: the counter begins at 0 below it, so that what's kept is this part's. -/
  | anew : keeps l = .keep → t l = none → Kept body keeps top t 0 (body l) x m t₁ →
      Kept body keeps top (t₁.set l (x, m)) (sat top (m + b)) (go x) r b' t' → Kept body keeps top t b (.ask l go) r b' t'
  /-- The same for a level whose answer is dropped, which may be any that it looks for: the first ones aren't kept, whatever they are. -/
  | dropped : keeps l ≠ .straight → Kept body keeps top t 0 (body l) x m t₁ → Kept body keeps top t₁ (sat top (m + b)) (go x) r b' t' →
      Kept body keeps top t b (.ask l go) r b' t'
  /-- A level that it goes on into. -/
  | straight : keeps l = .straight → Kept body keeps top t b (body l) x b₁ t₁ → Kept body keeps top t₁ b₁ (go x) r b' t' →
      Kept body keeps top t b (.ask l go) r b' t'

/-- What's in the table is what the walk that keeps nothing says, now, and counts. -/
def Right (body : L → Step L R) (keeps : L → Way) (top : Nat) (t : Table L R) : Prop :=
  ∀ l x m, t l = some (x, m) → keeps l = .keep ∧ ∃ n, Plain body (body l) x n ∧ m = sat top n

variable {body : L → Step L R} {keeps : L → Way} {top : Nat} {t t' : Table L R}

omit [DecidableEq L] in
theorem nothing_is_right : Right body keeps top (fun _ => none) := fun _ _ _ h => nomatch h

omit [DecidableEq L] in
/-- A walk has one end. -/
theorem plain_one {s : Step L R} (h : Plain body s r n) : ∀ {r' n'}, Plain body s r' n' → r = r' ∧ n = n' := by
  induction h with
  | done => intro _ _ h; cases h; exact ⟨rfl, rfl⟩
  | count _ ih => intro _ _ h; cases h with | count h => obtain ⟨e, e'⟩ := ih h; exact ⟨e, by rw [e']⟩
  | ask _ _ ih₁ ih₂ =>
    intro _ _ h
    cases h with
    | ask h₁ h₂ =>
      obtain ⟨rfl, rfl⟩ := ih₁ h₁
      obtain ⟨e, rfl⟩ := ih₂ h₂
      exact ⟨e, rfl⟩

/-- What's put into it for a level is right, if it's what the walk there says. -/
theorem Right.set (w : Right body keeps top t) (kept : keeps l = .keep) (p : Plain body (body l) x n) (e : m = sat top n) :
    Right body keeps top (t.set l (x, m)) := by
  intro l' x' m' h
  unfold Table.set at h
  split at h
  · next eq => subst eq; cases h; exact ⟨kept, n, p, e⟩
  · exact w l' x' m' h

theorem sat_le : sat top n ≤ top := Nat.min_le_right _ _

/-- **The same answer, and the same count.** -/
theorem kept_is_plain {s : Step L R} (h : Kept body keeps top t b s r b' t') (w : Right body keeps top t) (le : b ≤ top) :
    ∃ n, Plain body s r n ∧ b' = sat top (b + n) ∧ Right body keeps top t' := by
  induction h with
  | done => exact ⟨0, .done, by simp only [sat]; omega, w⟩
  | count _ ih =>
    obtain ⟨n, p, e, w'⟩ := ih w sat_le
    exact ⟨_, .count p, by simp only [sat] at *; omega, w'⟩
  | known k _ ih =>
    obtain ⟨-, m, p, em⟩ := w _ _ _ k
    obtain ⟨n, q, e, w'⟩ := ih w sat_le
    exact ⟨_, .ask p q, by simp only [sat] at *; omega, w'⟩
  | anew kept _ _ _ ih₁ ih₂ =>
    obtain ⟨m, p, em, w₁⟩ := ih₁ w (Nat.zero_le _)
    rw [Nat.zero_add] at em
    obtain ⟨n, q, e, w'⟩ := ih₂ (w₁.set kept p em) sat_le
    exact ⟨_, .ask p q, by simp only [sat] at *; omega, w'⟩
  | dropped _ _ _ ih₁ ih₂ =>
    obtain ⟨m, p, em, w₁⟩ := ih₁ w (Nat.zero_le _)
    rw [Nat.zero_add] at em
    obtain ⟨n, q, e, w'⟩ := ih₂ w₁ sat_le
    exact ⟨_, .ask p q, by simp only [sat] at *; omega, w'⟩
  | straight _ _ _ ih₁ ih₂ =>
    obtain ⟨m, p, em, w₁⟩ := ih₁ w le
    obtain ⟨n, q, e, w'⟩ := ih₂ w₁ (by rw [em]; exact sat_le)
    exact ⟨_, .ask p q, by simp only [sat] at *; omega, w'⟩

/-- **Where Lean's ends, ours does.** -/
theorem kept_ends {s : Step L R} (h : Plain body s r n) : ∀ {t : Table L R} {b : Nat}, Right body keeps top t → b ≤ top →
    ∃ b' t', Kept body keeps top t b s r b' t' := by
  induction h with
  | done => exact fun _ _ => ⟨_, _, .done⟩
  | count _ ih =>
    intro t b w _
    obtain ⟨b', t', k⟩ := ih w sat_le
    exact ⟨b', t', .count k⟩
  | @ask l x m go r n p _ ih₁ ih₂ =>
    intro t b w le
    cases kl : keeps l with
    | drop =>
      obtain ⟨m₁, t₁, k₁⟩ := ih₁ w (Nat.zero_le _)
      obtain ⟨_, _, _, w₁⟩ := kept_is_plain k₁ w (Nat.zero_le _)
      obtain ⟨b', t', k₂⟩ := ih₂ w₁ sat_le
      exact ⟨b', t', .dropped (by rw [kl]; exact Way.noConfusion) k₁ k₂⟩
    | straight =>
      obtain ⟨b₁, t₁, k₁⟩ := ih₁ w le
      obtain ⟨_, _, e, w₁⟩ := kept_is_plain k₁ w le
      obtain ⟨b', t', k₂⟩ := ih₂ w₁ (show b₁ ≤ top by rw [e]; exact sat_le)
      exact ⟨b', t', .straight kl k₁ k₂⟩
    | keep =>
      cases tl : t l with
      | some v =>
        obtain ⟨x', m'⟩ := v
        obtain ⟨-, _, p', -⟩ := w _ _ _ tl
        obtain ⟨rfl, -⟩ := plain_one p p'
        obtain ⟨b', t', k⟩ := ih₂ w sat_le
        exact ⟨b', t', .known tl k⟩
      | none =>
        obtain ⟨m₁, t₁, k₁⟩ := ih₁ w (Nat.zero_le _)
        obtain ⟨c, p', e, w₁⟩ := kept_is_plain k₁ w (Nat.zero_le _)
        rw [Nat.zero_add] at e
        obtain ⟨b', t', k₂⟩ := ih₂ (w₁.set kl p' e) sat_le
        exact ⟨b', t', .anew kl tl k₁ k₂⟩

/-- **A question:** Lean's walk over `l` ends with `r` and counts `n` just where ours, from an empty table, ends with `r`; and ours has counted `n`, or as
much as the counter holds. -/
theorem a_question (l : L) (r : R) :
    (∃ n, Plain body (body l) r n) ↔ ∃ b t', Kept body keeps top (fun _ => none) 0 (body l) r b t' := by
  constructor
  · exact fun ⟨_, p⟩ => kept_ends p nothing_is_right (Nat.zero_le _)
  · exact fun ⟨_, _, k⟩ => (kept_is_plain k nothing_is_right (Nat.zero_le _)).elim fun n h => ⟨n, h.1⟩

theorem its_count {l : L} (p : Plain body (body l) r n) (k : Kept body keeps top (fun _ => none) 0 (body l) r' b t') : r' = r ∧ b = sat top n := by
  obtain ⟨m, q, e, -⟩ := kept_is_plain k nothing_is_right (Nat.zero_le _)
  obtain ⟨rfl, rfl⟩ := plain_one p q
  exact ⟨rfl, by rw [e, Nat.zero_add]⟩

/-! ## A walk that only asks -/

/-- A level, as far as such a walk goes: something that's asked, or parts. -/
inductive Asks (L A : Type) where
  | leaf (a : A)
  | parts (ls : List L)

/-- Whether `ok` holds of all that's asked of `l`'s parts. -/
inductive AllOk (part : L → Asks L A) (ok : A → Prop) : L → Prop where
  | leaf : part l = .leaf a → ok a → AllOk part ok l
  | parts : part l = .parts ls → (∀ x ∈ ls, AllOk part ok x) → AllOk part ok l

/-- The walk with a set: over the levels that wait, with the parts it has seen, to its answer and the parts that it has seen then. A part is put into
the set before it's gone through, and one that's in it isn't gone through again. -/
inductive Seen (part : L → Asks L A) (ok : A → Prop) : List L → List L → Bool → List L → Prop where
  | done : Seen part ok [] s true s
  | no : part l = .leaf a → ¬ ok a → Seen part ok (l :: todo) s false s
  | yes : part l = .leaf a → ok a → Seen part ok todo s r s' → Seen part ok (l :: todo) s r s'
  | again {l : L} {todo s : List L} : l ∈ s → Seen part ok todo s r s' → Seen part ok (l :: todo) s r s'
  | anew {l : L} {ls todo s : List L} : l ∉ s → part l = .parts ls → Seen part ok (ls ++ todo) (l :: s) r s' → Seen part ok (l :: todo) s r s'

variable {A : Type} {part : L → Asks L A} {ok : A → Prop}

/-- What's in the set is right as soon as all that waits is: each of its parts is asked, in the set, or waits. -/
def Fine (part : L → Asks L A) (ok : A → Prop) (todo s : List L) : Prop :=
  ∀ l ∈ s, ∃ ls, part l = .parts ls ∧ ∀ x ∈ ls, x ∈ s ∨ x ∈ todo ∨ ∃ a, part x = .leaf a ∧ ok a

omit [DecidableEq L] in
theorem seen_fine {todo s s' : List L} (h : Seen part ok todo s r s') (f : Fine part ok todo s) :
    r = true → Fine part ok [] s' ∧ (∀ x ∈ s, x ∈ s') ∧ ∀ x ∈ todo, x ∈ s' ∨ ∃ a, part x = .leaf a ∧ ok a := by
  induction h with
  | done => exact fun _ => ⟨f, fun _ m => m, fun _ m => nomatch m⟩
  | no => exact fun h => nomatch h
  | @yes l a todo s r s' p k _ ih =>
    intro e
    have f' : Fine part ok todo s := fun x m => by
      obtain ⟨ls, q, w⟩ := f x m
      refine ⟨ls, q, fun y my => ?_⟩
      rcases w y my with h | h | h
      · exact .inl h
      · rcases List.mem_cons.mp h with rfl | h
        · exact .inr (.inr ⟨a, p, k⟩)
        · exact .inr (.inl h)
      · exact .inr (.inr h)
    obtain ⟨g, sub, w⟩ := ih f' e
    refine ⟨g, sub, fun x m => ?_⟩
    rcases List.mem_cons.mp m with rfl | m
    · exact .inr ⟨a, p, k⟩
    · exact w x m
  | @again r s' l todo seen m _ ih =>
    intro e
    have f' : Fine part ok todo seen := fun x mx => by
      obtain ⟨ls, q, w⟩ := f x mx
      refine ⟨ls, q, fun y my => ?_⟩
      rcases w y my with h | h | h
      · exact .inl h
      · rcases List.mem_cons.mp h with rfl | h
        · exact .inl m
        · exact .inr (.inl h)
      · exact .inr (.inr h)
    obtain ⟨g, sub, w⟩ := ih f' e
    refine ⟨g, sub, fun x mx => ?_⟩
    rcases List.mem_cons.mp mx with rfl | mx
    · exact .inl (sub _ m)
    · exact w x mx
  | @anew r s' l ls todo seen _ p _ ih =>
    intro e
    have f' : Fine part ok (ls ++ todo) (l :: seen) := fun x mx => by
      rcases List.mem_cons.mp mx with rfl | mx
      · exact ⟨ls, p, fun y my => .inr (.inl (List.mem_append_left _ my))⟩
      · obtain ⟨ls', q, w⟩ := f x mx
        refine ⟨ls', q, fun y my => ?_⟩
        rcases w y my with h | h | h
        · exact .inl (List.mem_cons_of_mem _ h)
        · rcases List.mem_cons.mp h with rfl | h
          · exact .inl (List.mem_cons_self ..)
          · exact .inr (.inl (List.mem_append_right _ h))
        · exact .inr (.inr h)
    obtain ⟨g, sub, w⟩ := ih f' e
    refine ⟨g, fun x mx => sub x (List.mem_cons_of_mem _ mx), fun x mx => ?_⟩
    rcases List.mem_cons.mp mx with rfl | mx
    · exact .inl (sub _ (List.mem_cons_self ..))
    · exact w x (List.mem_append_right _ mx)

omit [DecidableEq L] in
/-- **It says yes just where it holds of all.** (`below`: a level's parts are smaller ones.) -/
theorem seen_is_plain (size : L → Nat) (below : ∀ l ls x, part l = .parts ls → x ∈ ls → size x < size l) {l : L} (h : Seen part ok [l] [] r s') :
    r = true ↔ AllOk part ok l := by
  constructor
  · intro e
    obtain ⟨g, -, w⟩ := seen_fine h (fun _ m => nomatch m) e
    have all : ∀ n, ∀ x, size x < n → (x ∈ s' ∨ ∃ a, part x = .leaf a ∧ ok a) → AllOk part ok x := by
      intro n
      induction n with
      | zero => exact fun _ h => absurd h (Nat.not_lt_zero _)
      | succ n ih =>
        intro x lt m
        rcases m with m | ⟨a, p, k⟩
        · obtain ⟨ls, p, w⟩ := g x m
          refine .parts p fun y my => ih y (Nat.lt_of_lt_of_le (below x ls y p my) (Nat.le_of_lt_succ lt)) ?_
          rcases w y my with h | h | h
          · exact .inl h
          · exact nomatch h
          · exact .inr h
        · exact .leaf p k
    exact all _ l (Nat.lt_succ_self _) (w l (List.mem_cons_self ..))
  · have yes : ∀ {todo s : List L} {r s'}, Seen part ok todo s r s' → (∀ x ∈ todo, AllOk part ok x) → r = true := by
      intro todo s r s' h
      induction h with
      | done => exact fun _ => rfl
      | no p k =>
        intro w
        cases w _ (List.mem_cons_self ..) with
        | leaf p' k' => rw [p] at p'; cases p'; exact absurd k' k
        | parts p' _ => rw [p] at p'; cases p'
      | yes _ _ _ ih => exact fun w => ih fun x m => w x (List.mem_cons_of_mem _ m)
      | again _ _ ih => exact fun w => ih fun x m => w x (List.mem_cons_of_mem _ m)
      | anew _ p _ ih =>
        intro w
        refine ih fun x m => ?_
        rcases List.mem_append.mp m with m | m
        · cases w _ (List.mem_cons_self ..) with
          | leaf p' _ => rw [p] at p'; cases p'
          | parts p' all => rw [p] at p'; cases p'; exact all x m
        · exact w x (List.mem_cons_of_mem _ m)
    exact fun a => yes h fun x m => (List.mem_singleton.mp m).symm ▸ a

namespace Controls

/-- Whether the metavariable `0` can be assigned, where the depth is what `can` says. -/
def assignable (can : Bool) : Nat → Step Nat Bool := fun _ => .count 2 (.done can)

/-- With the table of a question from before, when the metavariable could be assigned, the answer for now is the old one. -/
theorem a_table_from_before : ∃ t : Table Nat Bool, Right (assignable true) (fun _ => .keep) 9 t ∧
    Kept (assignable false) (fun _ => .keep) 9 t 0 (.ask 0 .done) true 2 t ∧ Plain (assignable false) (.ask 0 .done) false 2 := by
  refine ⟨fun l => if l = 0 then some (true, 2) else none, ?_, .known (m := 2) rfl .done, .ask (m := 2) (.count .done) .done⟩
  intro l x m (h : (if l = 0 then _ else _) = _)
  split at h
  · cases h; exact ⟨rfl, 2, .count .done, rfl⟩
  · cases h

end Controls

end PartsOnce

#print axioms PartsOnce.kept_is_plain
#print axioms PartsOnce.kept_ends
#print axioms PartsOnce.a_question
#print axioms PartsOnce.its_count
#print axioms PartsOnce.seen_is_plain
#print axioms PartsOnce.Controls.a_table_from_before
