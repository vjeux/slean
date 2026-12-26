/-!
# In which directory a package lies, asked once an import (`engines/slean-pack/src/held.rs` `OnceAnImport`, spec 044 FR22)

A module `A.B.C` is looked for in the first directory of the search path that has the package `A`, whichever of them has the module.
An import asked each directory again for each of its modules. Now it's asked once: the import remembers which one it was.

What has to hold: **each answer is one that asking gives in this import** (`answer_is_of_this_import`), whatever threads ask at once,
whatever other imports the session begins meanwhile, and whoever writes files. So where the files that it goes by stay as they are
while the import runs, it's what asking again would give (`as_if_asked`). Nothing is taken from an import before this one: with that,
a module that had been built again since was found where the older one lies. And that no directory has the package is no answer that is
remembered (`none_is_asked_now`).

What asking gives is left open: any function of the moment when it's done, the search path and the package, or an error. In the code it goes by the
names in the directories, which the import has listed once and which stay as they are for it, by the names that a listing lacks where
its directory had just been written to, and by what the packs hold.

| here | in the code | as read |
|---|---|---|
| `asks` | `engines/slean-pack/src/held.rs` `place` | `ce57ddef` |
| `Known`: with nothing found yet | `engines/slean-pack/src/held.rs` `SearchPath::new` | `1d16c69b` |
| `Step.look`, `Step.lookNone`, `Step.ask`, `Step.fails` | `engines/slean-pack/src/held.rs` `SearchPath::place` | `5a1a1ad0` |
| `Step.takes`, `Step.makes`, `Step.again` | `engines/slean-pack/src/held.rs` `OnceAnImport::place` | `a06d86e2` |
| `Step.call`: with the import that the thread works for; one that works for none asks by itself and remembers nothing | `ports/slean-lean/src/env/fs_view.rs` `package` | `c746fcde` |
| `Step.begin` | `ports/slean-lean/src/env/fs_view.rs` `begin_import_in` | `ce48542c` |
| `State.since`, as the thread that asks reads it | `ports/slean-lean/src/env/fs_view.rs` `epoch` | `5e9fb96d` |
| who asks: a package without a file name (which 4.33.1 has, where one begins inside a character) is looked for by itself each time | `ports/slean-lean/src/data/util/path.rs` `find_root_seen` | `45a4e1a7` |
-/

namespace PackageOnce

variable {Path Pkg E : Type}

/-- What an import remembers: `held::SearchPath`, and the import that made it. -/
structure Known (Path Pkg : Type) where
  since : Nat
  path : Path
  found : Pkg → Option (Option Nat)

/-- Where a thread is in `OnceAnImport::place`, called in the import that began at `since`. -/
inductive Thread (Path Pkg E : Type) where
  | idle
  /-- It has read which import it works for. Another one may begin before it takes the lock. -/
  | called (since : Nat) (path : Path) (pkg : Pkg)
  /-- It has the import's `Known`, by its number. -/
  | has (since : Nat) (path : Path) (pkg : Pkg) (known : Nat)
  /-- No directory had it when that was asked. -/
  | noneThere (since : Nat) (path : Path) (pkg : Pkg)
  /-- It has its answer, or the error, since the moment `at`. -/
  | answered (since : Nat) (path : Path) (pkg : Pkg) (at' : Nat) (r : Except E (Option Nat))

structure State (Path Pkg E : Type) where
  /-- The moment that comes next: each step has one of its own. -/
  now : Nat
  /-- When the session's import began. -/
  since : Nat
  /-- Every `Known` that was made, by a number. Whoever has one keeps it. -/
  all : Nat → Option (Known Path Pkg)
  /-- `Imports::packages`. -/
  current : Option Nat
  threads : Nat → Thread Path Pkg E

def set {A B : Type} [DecidableEq A] (f : A → B) (a : A) (b : B) : A → B := fun x => if x = a then b else f x

variable [DecidableEq Pkg]

/-- One step of one thread, with the lock held that it takes. `asks t path pkg` is what asking gives that is done in the moment `t`. -/
inductive Step (asks : Nat → Path → Pkg → Except E (Option Nat)) : State Path Pkg E → State Path Pkg E → Prop where
  /-- Another import of the session begins; what it sees of the files is asked from now on. -/
  | begin (s) : Step asks s { s with now := s.now + 1, since := s.now }
  /-- `package` is called in the import that there is now. -/
  | call (s i path pkg) : Step asks s { s with now := s.now + 1, threads := set s.threads i (.called s.since path pkg) }
  /-- It finds the `Known` of its import and its search path. -/
  | takes (s i e path pkg n) (k : Known Path Pkg) (t : s.threads i = .called e path pkg) (c : s.current = some n) (h : s.all n = some k) (a : k.since = e)
      (p : k.path = path) : Step asks s { s with now := s.now + 1, threads := set s.threads i (.has e path pkg n) }
  /-- It finds none, or another import's or another path's, and makes one, with a number that none has. -/
  | makes (s i e path pkg n) (t : s.threads i = .called e path pkg) (new : s.all n = none) :
      Step asks s { s with now := s.now + 1, all := set s.all n (some ⟨e, path, fun _ => none⟩), current := some n, threads := set s.threads i (.has e path pkg n) }
  /-- `SearchPath::place`: it's known in which directory. -/
  | look (s i e path pkg n a) (k : Known Path Pkg) (t : s.threads i = .has e path pkg n) (h : s.all n = some k) (f : k.found pkg = some (some a)) :
      Step asks s { s with now := s.now + 1, threads := set s.threads i (.answered e path pkg s.now (.ok (some a))) }
  /-- It's known that none had it. -/
  | lookNone (s i e path pkg n) (k : Known Path Pkg) (t : s.threads i = .has e path pkg n) (h : s.all n = some k) (f : k.found pkg = some none) :
      Step asks s { s with now := s.now + 1, threads := set s.threads i (.noneThere e path pkg) }
  /-- It isn't known: asked now, and remembered. -/
  | ask (s i e path pkg n) (k : Known Path Pkg) (r) (t : s.threads i = .has e path pkg n) (h : s.all n = some k) (f : k.found pkg = none)
      (a : asks s.now k.path pkg = .ok r) :
      Step asks s { s with
        now := s.now + 1
        all := set s.all n (some { k with found := set k.found pkg (some r) })
        threads := set s.threads i (match r with | some a => .answered e path pkg s.now (.ok (some a)) | none => .noneThere e path pkg) }
  /-- An error is remembered by nobody. -/
  | fails (s i e path pkg n) (k : Known Path Pkg) (x) (t : s.threads i = .has e path pkg n) (h : s.all n = some k) (f : k.found pkg = none)
      (a : asks s.now k.path pkg = .error x) :
      Step asks s { s with now := s.now + 1, threads := set s.threads i (.answered e path pkg s.now (.error x)) }
  /-- That none has it is asked again. -/
  | again (s i e path pkg) (t : s.threads i = .noneThere e path pkg) :
      Step asks s { s with now := s.now + 1, threads := set s.threads i (.answered e path pkg s.now (asks s.now path pkg)) }
  /-- The caller goes on, and may call it once more. -/
  | goesOn (s i) : Step asks s { s with now := s.now + 1, threads := set s.threads i .idle }

/-- From nothing remembered. -/
inductive Reaches (asks : Nat → Path → Pkg → Except E (Option Nat)) : State Path Pkg E → Prop where
  | start (t0 : Nat) : Reaches asks { now := t0 + 1, since := t0, all := fun _ => none, current := none, threads := fun _ => .idle }
  | step {s s'} (r : Reaches asks s) (x : Step asks s s') : Reaches asks s'

/-- What's known was asked in the import that remembers it. -/
def KnownRight (asks : Nat → Path → Pkg → Except E (Option Nat)) (now : Nat) (k : Known Path Pkg) : Prop :=
  ∀ pkg r, k.found pkg = some r → ∃ t, k.since ≤ t ∧ t < now ∧ asks t k.path pkg = .ok r

/-- Of a thread, at the moment `now`, with the `Known`s `all`. -/
def ThreadRight (asks : Nat → Path → Pkg → Except E (Option Nat)) (now : Nat) (all : Nat → Option (Known Path Pkg)) : Thread Path Pkg E → Prop
  | .idle => True
  | .called e _ _ => e < now
  | .has e path _ n => e < now ∧ ∃ k, all n = some k ∧ k.since = e ∧ k.path = path
  | .noneThere e _ _ => e < now
  | .answered e path pkg at' r => at' < now ∧ (∃ t, e ≤ t ∧ t ≤ at' ∧ asks t path pkg = r) ∧ ((∀ a, r ≠ .ok (some a)) → asks at' path pkg = r)

structure Right (asks : Nat → Path → Pkg → Except E (Option Nat)) (s : State Path Pkg E) : Prop where
  since : s.since < s.now
  all : ∀ n k, s.all n = some k → KnownRight asks s.now k
  threads : ∀ i, ThreadRight asks s.now s.all (s.threads i)

theorem set_same {A B : Type} [DecidableEq A] (f : A → B) (a : A) (b : B) : set f a b a = b := by simp [set]

theorem set_other {A B : Type} [DecidableEq A] (f : A → B) {a x : A} (b : B) (h : x ≠ a) : set f a b x = f x := by simp [set, h]

omit [DecidableEq Pkg] in
theorem KnownRight.later {asks : Nat → Path → Pkg → Except E (Option Nat)} {now now' : Nat} {k : Known Path Pkg} (h : KnownRight asks now k)
    (l : now ≤ now') : KnownRight asks now' k := fun pkg r f =>
  let ⟨t, a, b, c⟩ := h pkg r f
  ⟨t, a, Nat.lt_of_lt_of_le b l, c⟩

omit [DecidableEq Pkg] in
/-- A thread that does nothing stays right: moments pass, and a `Known` stays the one of its import and its path. -/
theorem ThreadRight.stays {asks : Nat → Path → Pkg → Except E (Option Nat)} {now now' : Nat} {all all' : Nat → Option (Known Path Pkg)}
    {t : Thread Path Pkg E} (h : ThreadRight asks now all t) (l : now ≤ now')
    (kept : ∀ n k, all n = some k → ∃ k', all' n = some k' ∧ k'.since = k.since ∧ k'.path = k.path) : ThreadRight asks now' all' t := by
  cases t with
  | idle => trivial
  | called e path pkg => exact Nat.lt_of_lt_of_le (show e < now from h) l
  | has e path pkg n =>
    obtain ⟨a, k, b, c, d⟩ := h
    obtain ⟨k', b', c', d'⟩ := kept n k b
    exact ⟨Nat.lt_of_lt_of_le a l, k', b', c'.trans c, d'.trans d⟩
  | noneThere e path pkg => exact Nat.lt_of_lt_of_le (show e < now from h) l
  | answered e path pkg at' r => exact ⟨Nat.lt_of_lt_of_le h.1 l, h.2⟩

theorem right {asks : Nat → Path → Pkg → Except E (Option Nat)} {s : State Path Pkg E} (r : Reaches asks s) : Right asks s := by
  induction r with
  | start t0 => exact ⟨Nat.lt_succ_self _, fun _ _ h => (by cases h), fun _ => trivial⟩
  | @step s s' _ x ih =>
    have next : s.now ≤ s.now + 1 := Nat.le_succ _
    have same : ∀ n k, s.all n = some k → ∃ k', s.all n = some k' ∧ k'.since = k.since ∧ k'.path = k.path := fun n k h => ⟨k, h, rfl, rfl⟩
    -- all but the thread that moves
    have others {all' : Nat → Option (Known Path Pkg)} (kept : ∀ n k, s.all n = some k → ∃ k', all' n = some k' ∧ k'.since = k.since ∧ k'.path = k.path)
        {i : Nat} {t : Thread Path Pkg E} (own : ThreadRight asks (s.now + 1) all' t) (j : Nat) :
        ThreadRight asks (s.now + 1) all' (set s.threads i t j) := by
      by_cases h : j = i
      · subst h; rw [set_same]; exact own
      · rw [set_other _ _ h]; exact (ih.threads j).stays next kept
    cases x with
    | begin => exact ⟨Nat.lt_succ_self _, fun n k h => (ih.all n k h).later next, fun i => (ih.threads i).stays next same⟩
    | call i path pkg => exact ⟨Nat.lt_succ_of_lt ih.since, fun n k h => (ih.all n k h).later next, others same (Nat.lt_succ_of_lt ih.since)⟩
    | takes i e path pkg n k t c h a p =>
      have own := ih.threads i
      rw [t] at own
      exact ⟨Nat.lt_succ_of_lt ih.since, fun n k h => (ih.all n k h).later next, others same ⟨Nat.lt_succ_of_lt own, k, h, a, p⟩⟩
    | makes i e path pkg n t new =>
      have own := ih.threads i
      rw [t] at own
      have kept : ∀ m k, s.all m = some k → ∃ k', set s.all n (some ⟨e, path, fun _ => none⟩) m = some k' ∧ k'.since = k.since ∧ k'.path = k.path := by
        intro m k h
        have : m ≠ n := fun is => by rw [is, new] at h; cases h
        exact ⟨k, by rw [set_other _ _ this]; exact h, rfl, rfl⟩
      refine ⟨Nat.lt_succ_of_lt ih.since, fun m k h => ?_, others kept ⟨Nat.lt_succ_of_lt own, _, set_same .., rfl, rfl⟩⟩
      dsimp only at h
      by_cases is : m = n
      · subst is; rw [set_same] at h; cases h; intro _ _ f; cases f
      · rw [set_other _ _ is] at h; exact (ih.all m k h).later next
    | look i e path pkg n a k t h f =>
      have own := ih.threads i
      rw [t] at own
      obtain ⟨_, k', h', s1, p1⟩ := own
      rw [h] at h'; cases h'
      obtain ⟨m, l1, l2, was⟩ := ih.all n k h pkg _ f
      refine ⟨Nat.lt_succ_of_lt ih.since, fun n k h => (ih.all n k h).later next, others same ⟨Nat.lt_succ_self _, ⟨m, s1 ▸ l1, Nat.le_of_lt l2, p1 ▸ was⟩, ?_⟩⟩
      exact fun no => absurd rfl (no a)
    | lookNone i e path pkg n k t h f =>
      have own := ih.threads i
      rw [t] at own
      exact ⟨Nat.lt_succ_of_lt ih.since, fun n k h => (ih.all n k h).later next, others same (Nat.lt_succ_of_lt own.1)⟩
    | ask i e path pkg n k r t h f a =>
      have own := ih.threads i
      rw [t] at own
      obtain ⟨before, k', h', s1, p1⟩ := own
      rw [h] at h'; cases h'
      have kept : ∀ m k0, s.all m = some k0 → ∃ k', set s.all n (some { k with found := set k.found pkg (some r) }) m = some k' ∧ k'.since = k0.since ∧ k'.path = k0.path := by
        intro m k0 h0
        by_cases e : m = n
        · subst e; rw [h] at h0; cases h0; exact ⟨_, set_same .., rfl, rfl⟩
        · exact ⟨k0, by rw [set_other _ _ e]; exact h0, rfl, rfl⟩
      have here : k.since ≤ s.now := s1 ▸ Nat.le_of_lt before
      refine ⟨Nat.lt_succ_of_lt ih.since, fun m k0 h0 => ?_, others kept ?_⟩
      · dsimp only at h0
        by_cases e : m = n
        · subst e; rw [set_same] at h0; cases h0
          intro q r' f'
          by_cases e : q = pkg
          · subst e
            have : r = r' := by simpa [set] using f'
            exact ⟨s.now, here, Nat.lt_succ_self _, this ▸ a⟩
          · have f' : k.found q = some r' := by simpa [set, e] using f'
            exact ((ih.all m k h).later next) q r' f'
        · rw [set_other _ _ e] at h0; exact (ih.all m k0 h0).later next
      · cases r with
        | some a' => exact ⟨Nat.lt_succ_self _, ⟨s.now, Nat.le_of_lt before, Nat.le_refl _, p1 ▸ a⟩, fun _ => p1 ▸ a⟩
        | none => exact Nat.lt_succ_of_lt before
    | fails i e path pkg n k x t h f a =>
      have own := ih.threads i
      rw [t] at own
      obtain ⟨before, k', h', s1, p1⟩ := own
      rw [h] at h'; cases h'
      exact ⟨Nat.lt_succ_of_lt ih.since, fun n k h => (ih.all n k h).later next, others same ⟨Nat.lt_succ_self _, ⟨s.now, Nat.le_of_lt before, Nat.le_refl _, p1 ▸ a⟩, fun _ => p1 ▸ a⟩⟩
    | again i e path pkg t =>
      have before := ih.threads i
      rw [t] at before
      exact ⟨Nat.lt_succ_of_lt ih.since, fun n k h => (ih.all n k h).later next, others same ⟨Nat.lt_succ_self _, ⟨s.now, Nat.le_of_lt before, Nat.le_refl _, rfl⟩, fun _ => rfl⟩⟩
    | goesOn i => exact ⟨Nat.lt_succ_of_lt ih.since, fun n k h => (ih.all n k h).later next, others same trivial⟩

/-- **Theorem.** An answer is what asking gave at a moment of the import that wants it: not before it began, and not after the answer. -/
theorem answer_is_of_this_import {asks : Nat → Path → Pkg → Except E (Option Nat)} {s : State Path Pkg E} (r : Reaches asks s) {i e at' : Nat} {path : Path} {pkg : Pkg}
    {a : Except E (Option Nat)} (t : s.threads i = .answered e path pkg at' a) : ∃ m, e ≤ m ∧ m ≤ at' ∧ asks m path pkg = a := by
  have own := (right r).threads i
  rw [t] at own
  exact own.2.1

/-- **Theorem.** That no directory has the package, or that one can't be read, is what asking gives at the moment of the answer. -/
theorem none_is_asked_now {asks : Nat → Path → Pkg → Except E (Option Nat)} {s : State Path Pkg E} (r : Reaches asks s) {i e at' : Nat} {path : Path} {pkg : Pkg}
    {a : Except E (Option Nat)} (t : s.threads i = .answered e path pkg at' a) (no : ∀ d, a ≠ .ok (some d)) : asks at' path pkg = a := by
  have own := (right r).threads i
  rw [t] at own
  exact own.2.2 no

/-- **Theorem.** If what it's asked by stays as it is while the import runs, the answer is the one that asking again gives. -/
theorem as_if_asked {asks : Nat → Path → Pkg → Except E (Option Nat)} {s : State Path Pkg E} (r : Reaches asks s) {i e at' : Nat} {path : Path} {pkg : Pkg}
    {a : Except E (Option Nat)} (t : s.threads i = .answered e path pkg at' a) (stays : ∀ m, e ≤ m → m ≤ at' → asks m path pkg = asks at' path pkg) :
    a = asks at' path pkg := by
  obtain ⟨m, l1, l2, was⟩ := answer_is_of_this_import r t
  exact was.symm.trans (stays m l1 l2)

/-- **Control.** The comparison with the import's beginning is needed: here the package lies in directory 1 until moment 5, and in 0 from
then on. An import that begins at 5 and takes what an earlier one remembers is told 1, which is no answer of its own time. -/
theorem bug_taking_what_another_import_knows : ∃ (asks : Nat → Unit → Unit → Except Unit (Option Nat)) (k : Known Unit Unit),
    KnownRight asks 5 k ∧ k.found () = some (some 1) ∧ ∀ m, 5 ≤ m → asks m () () ≠ .ok (some 1) := by
  refine ⟨fun t _ _ => .ok (some (if t < 5 then 1 else 0)), ⟨0, (), fun _ => some (some 1)⟩, ?_, rfl, ?_⟩
  · intro _ r f
    cases f
    exact ⟨0, Nat.le_refl _, by decide, rfl⟩
  · intro m h
    have : ¬ m < 5 := Nat.not_lt.mpr h
    simp [this]

/-- **Control.** All of it can happen: an import is told of a package's directory, and a later call of the same import has it from what is
remembered. -/
theorem it_is_remembered : ∃ (asks : Nat → Unit → Unit → Except Unit (Option Nat)) (s : State Unit Unit Unit),
    Reaches asks s ∧ s.threads 0 = .answered 0 () () 6 (.ok (some 1)) ∧ asks 6 () () ≠ .ok (some 1) := by
  let asks : Nat → Unit → Unit → Except Unit (Option Nat) := fun t _ _ => .ok (some (if t < 4 then 1 else 0))
  have s0 := Reaches.start (asks := asks) 0
  have s1 := (s0.step (.call _ 0 () ())).step (.makes _ 0 0 () () 0 rfl rfl)
  have s2 := s1.step (.ask _ 0 0 () () 0 _ (some 1) rfl rfl rfl rfl)
  have s3 := (s2.step (.call _ 0 () ())).step (.takes _ 0 0 () () 0 _ rfl rfl rfl rfl rfl)
  have s4 := s3.step (.look _ 0 0 () () 0 1 _ rfl rfl rfl)
  exact ⟨asks, _, s4, rfl, by simp [asks]⟩

#print axioms answer_is_of_this_import
#print axioms none_is_asked_now
#print axioms as_if_asked
#print axioms bug_taking_what_another_import_knows
#print axioms it_is_remembered

end PackageOnce
