/-!
# Marking goes into each object once, whoever begins with a part of it (spec 010 FR26, FR39, spec 017 FR10)

`lean_mark_persistent` makes all that a value leads to never freed, `lean_mark_mt` all of it shared. Both walk with a list of objects that are to be gone into. An object
is marked as somebody comes to it, and comes on the list only then: so of a million fields with one empty array, one looks into it. (`mark_kept` marked an object as it took
it off the list: such an array was put there a million times.) And of an import's extensions some have states that other threads make, which mark each its own there; whoever marks the
whole environment afterwards finds that done.

**But for the cells:** a task, a promise, a thunk, a reference, an external object. To go into a task is to wait for it, and one may wait for what the import does only later; and what's in
the others can be something else by then. So who marks a state early (`mark_persistent_but_cells`) leaves each cell as it is and says it, and whoever marks the environment in the
end begins with each of these, too.

What has to hold, for any objects, and any threads that mark at once, each what it likes, some of them early:

* `once`: no object comes on a list twice, whichever thread's.
* `into_no_cell`: a thread that marks early goes into no cell, so it waits for nobody.
* `all_that_it_leads_to`: once nobody has anything left, and the cells that were left as they are were begun with by one that marks late, whatever somebody began with is marked,
  with all that it leads to.
* `nothing_else`: and nothing else than that and what was marked before.
* `parts_first`: so it's the same in the end whether a thread marks the whole, or others marked parts of it before, early or not, in any order.

What's asked of the start: what's marked there leads to nothing that isn't. That's what an earlier end gives (`end_is_closed`). An object of a file's region that nobody has read yet (spec 017 FR83) is one of those that are
marked from the start, and so is all that it leads to: it's never freed from the first read on. Both walks know it by its address (`is_late`), and don't read it.

A thread that finds an object marked by another one leaves it there, though that one may not have gone into it yet: so it's "once nobody has anything left", as it was before.
Meanwhile nothing goes: what's marked keeps what it holds.

Not here: what a cell of others holds, which may change while it's read by one that marks late (`shared_cell`; a thunk's freeze doesn't look into it at all): `holds` is what the walk
finds there. So it is with a map that's made when somebody first reads it (lean-obj's `later`): it gets its two fields once, whole and shared, and whoever marks at that moment finds these or nothing
(`push_children` reads each in one step). Who makes it marks them as the map is by then; where it's marked just then they stay shared, which is as good for threads, and the map holds them. Nor that a task ends: who marks late waits for it, as Lean's runtime does at that place.
What a count is and what's stored: `SessionRefcount.lean`, `PagesMadeWhenRead.lean`.

| here | in the code | as read |
|---|---|---|
| `Step` | `engines/slean-rt-core/src/object.rs` `mark_kept` | `9ef91da1` |
| `Step` | `engines/slean-rt-core/src/object.rs` `lean_mark_mt` | `cff0e8bd` |
| `Step.apart`, `early`, `cell` | `engines/slean-rt-core/src/object.rs` `mark_persistent_but_cells` | `d79f73be` |
| `Step.look`: what comes on no list | `engines/slean-rt-core/src/object.rs` `has_children` | `66efd6a4` |
| `Step.next`: `holds` | `engines/slean-rt-core/src/object.rs` `push_children` | `ccf4e6ce` |
| `parts_first`: a part | `ports/slean-lean/src/env/parallel_import.rs` `run` | `ce184c93` |
| `parts_first`: the whole, and the cells in the end | `ports/slean-lean/src/env/module_data.rs` `finalize_loop` | `664dd5ac` |
-/

namespace MarkedOnce

variable {A T : Type}

/-- Where the marking stands. -/
structure At (A T : Type) where
  marked : A → Prop
  /-- What each thread has to go into yet. -/
  list : T → List A
  /-- What it has to look at yet, of the object that it's in. -/
  fields : T → List A
  /-- All that ever came on a list. -/
  came : List A
  /-- What somebody began with. -/
  begun : A → Prop
  /-- What one began with that marks late. -/
  late : A → Prop
  /-- The cells that were left as they are. -/
  left : A → Prop

/-- One thing that one thread does. `early`: the threads that go into no `cell`. -/
inductive Step [DecidableEq T] (holds : A → List A) (cell : A → Prop) (early : T → Prop) : At A T → At A T → Prop where
  /-- A thread that has nothing left marks `a`, with all that it leads to. -/
  | begins (t : T) (a : A) : s.list t = [] → s.fields t = [] →
      Step holds cell early s { s with
        fields := (fun u => if u = t then [a] else s.fields u), begun := (fun x => x = a ∨ s.begun x), late := fun x => (x = a ∧ ¬ early t) ∨ s.late x }
  /-- It was marked already, by whomever. -/
  | known (t : T) (a : A) (rest : List A) : s.fields t = a :: rest → s.marked a →
      Step holds cell early s { s with fields := fun u => if u = t then rest else s.fields u }
  /-- It's a cell, and the thread marks early. -/
  | apart (t : T) (a : A) (rest : List A) : s.fields t = a :: rest → early t → cell a →
      Step holds cell early s { s with fields := (fun u => if u = t then rest else s.fields u), left := fun x => x = a ∨ s.left x }
  /-- It wasn't marked. It holds nothing: there's nothing to go into. -/
  | leaf (t : T) (a : A) (rest : List A) : s.fields t = a :: rest → ¬ s.marked a → (early t → ¬ cell a) → holds a = [] →
      Step holds cell early s { s with fields := (fun u => if u = t then rest else s.fields u), marked := fun x => x = a ∨ s.marked x }
  | look (t : T) (a : A) (rest : List A) : s.fields t = a :: rest → ¬ s.marked a → (early t → ¬ cell a) →
      Step holds cell early s { s with
        fields := (fun u => if u = t then rest else s.fields u), marked := (fun x => x = a ∨ s.marked x),
        list := (fun u => if u = t then a :: s.list t else s.list u), came := a :: s.came }
  /-- The next one off its list, which it goes into: nothing else reads what an object holds. -/
  | next (t : T) (a : A) (rest : List A) : s.fields t = [] → s.list t = a :: rest →
      Step holds cell early s { s with fields := (fun u => if u = t then holds a else s.fields u), list := fun u => if u = t then rest else s.list u }

inductive Runs [DecidableEq T] (holds : A → List A) (cell : A → Prop) (early : T → Prop) (s : At A T) : At A T → Prop where
  | none : Runs holds cell early s s
  | more : Runs holds cell early s b → Step holds cell early b c → Runs holds cell early s c

/-- Whether all threads are at an end. -/
def At.done (s : At A T) : Prop := ∀ t, s.list t = [] ∧ s.fields t = []

/-- Whether one that marks late has begun with each cell that was left as it is. -/
def At.whole (s : At A T) : Prop := ∀ a, s.left a → s.late a

/-- What `a` leads to, itself with it. -/
inductive Leads (holds : A → List A) (a : A) : A → Prop where
  | self : Leads holds a a
  | on : Leads holds a b → c ∈ holds b → Leads holds a c

/-- What's marked leads to nothing that isn't. -/
def closed (holds : A → List A) (m : A → Prop) : Prop := ∀ a, m a → ∀ c ∈ holds a, m c

/-- A start: nobody at anything, and what's marked is closed. -/
structure Begins (holds : A → List A) (s : At A T) : Prop where
  done : s.done
  closed : closed holds s.marked
  came : s.came = []
  begun : ∀ a, ¬ s.begun a
  late : ∀ a, ¬ s.late a
  left : ∀ a, ¬ s.left a

/-- What holds at every moment. -/
structure Good (holds : A → List A) (cell : A → Prop) (early : T → Prop) (start : A → Prop) (s : At A T) : Prop where
  /-- What a marked one holds is marked, or somebody has it before him, or the one that holds it, or it was left. -/
  goes_on : ∀ a, s.marked a → ∀ c ∈ holds a, s.marked c ∨ (∃ t, a ∈ s.list t) ∨ (∃ t, c ∈ s.fields t) ∨ s.left c
  /-- So with what somebody began with. -/
  begun : ∀ a, s.begun a → s.marked a ∨ (∃ t, a ∈ s.fields t) ∨ s.left a
  /-- One that marks late leaves nothing. -/
  late : ∀ a, s.late a → s.marked a ∨ ∃ t, ¬ early t ∧ a ∈ s.fields t
  /-- Whatever is marked was so at the start, or is what somebody led to. -/
  from_there : ∀ a, s.marked a → start a ∨ ∃ b, s.begun b ∧ Leads holds b a
  /-- Whatever is before somebody is that, too, and what was left. -/
  before : ∀ a, (∃ t, a ∈ s.list t) ∨ (∃ t, a ∈ s.fields t) → ∃ b, s.begun b ∧ Leads holds b a
  /-- What came on a list is marked. -/
  came : ∀ a ∈ s.came, s.marked a
  once : s.came.Nodup
  kept : ∀ a, start a → s.marked a
  into : ∀ t, early t → ∀ a ∈ s.list t, ¬ cell a

variable [DecidableEq T] {holds : A → List A} {cell : A → Prop} {early : T → Prop} {start : A → Prop}

omit [DecidableEq T] in
theorem good_begins {s : At A T} (b : Begins holds s) : Good holds cell early s.marked s where
  goes_on a h c hc := .inl (b.closed a h c hc)
  begun a h := absurd h (b.begun a)
  late a h := absurd h (b.late a)
  from_there _ h := .inl h
  before a h := by
    rcases h with ⟨t, h⟩ | ⟨t, h⟩
    · simp [(b.done t).1] at h
    · simp [(b.done t).2] at h
  came a h := by simp [b.came] at h
  once := by simp [b.came]
  kept _ h := h
  into t _ a h := by simp [(b.done t).1] at h

/-- What's before a thread after another list was put there. -/
private theorem mem_of {f : T → List A} {t : T} {l : List A} {x : A} (h : ∃ u, x ∈ (if u = t then l else f u)) : x ∈ l ∨ ∃ u, x ∈ f u := by
  obtain ⟨u, h⟩ := h
  split at h
  · exact .inl h
  · exact .inr ⟨u, h⟩

private theorem still {f : T → List A} {t : T} {l : List A} {x : A} (h : ∃ u, x ∈ f u) (keeps : x ∈ f t → x ∈ l) :
    ∃ u, x ∈ (if u = t then l else f u) := by
  obtain ⟨u, h⟩ := h
  by_cases e : u = t
  · subst e; exact ⟨u, by simpa using keeps h⟩
  · exact ⟨u, by simpa [e] using h⟩

/-- A thread has looked at `a`, which was the next one of its fields: `a` is marked now, or was left as it is, and nothing else changed. (The lists may have more.) -/
private theorem looked {s : At A T} (g : Good holds cell early start s) {t : T} {a : A} {rest : List A} (hf : s.fields t = a :: rest) {m lf : A → Prop}
    {l : T → List A} (hm : ∀ x, m x → x = a ∨ s.marked x) (hm' : ∀ x, s.marked x → m x) (now : m a ∨ (early t ∧ lf a)) (hlf : ∀ x, s.left x → lf x)
    (hl : ∀ x, (∃ u, x ∈ s.list u) → ∃ u, x ∈ l u) (hl' : ∀ x, (∃ u, x ∈ l u) → x = a ∨ ∃ u, x ∈ s.list u)
    (ha : m a → s.marked a ∨ holds a = [] ∨ ∃ u, a ∈ l u) :
    (∀ x, m x → ∀ c ∈ holds x, m c ∨ (∃ u, x ∈ l u) ∨ (∃ u, c ∈ (if u = t then rest else s.fields u)) ∨ lf c) ∧
    (∀ x, s.begun x → m x ∨ (∃ u, x ∈ (if u = t then rest else s.fields u)) ∨ lf x) ∧
    (∀ x, s.late x → m x ∨ ∃ u, ¬ early u ∧ x ∈ (if u = t then rest else s.fields u)) ∧
    (∀ x, m x → start x ∨ ∃ b, s.begun b ∧ Leads holds b x) ∧
    (∀ x, (∃ u, x ∈ l u) ∨ (∃ u, x ∈ (if u = t then rest else s.fields u)) → ∃ b, s.begun b ∧ Leads holds b x) ∧
    (∀ x, start x → m x) := by
  have keeps : ∀ x, x ∈ s.fields t → x = a ∨ x ∈ rest := fun x h => by simpa [hf] using h
  have led : ∃ b, s.begun b ∧ Leads holds b a := g.before a (.inr ⟨t, by simp [hf]⟩)
  have old : ∀ x, s.marked x → ∀ c ∈ holds x, m c ∨ (∃ u, x ∈ l u) ∨ (∃ u, c ∈ (if u = t then rest else s.fields u)) ∨ lf c := fun x h c hc => by
    rcases g.goes_on x h c hc with h | h | h | h
    · exact .inl (hm' c h)
    · exact .inr (.inl (hl x h))
    · by_cases e : c = a
      · subst e; exact now.elim .inl fun h => .inr (.inr (.inr h.2))
      · exact .inr (.inr (.inl (still h fun h => (keeps c h).resolve_left e)))
    · exact .inr (.inr (.inr (hlf c h)))
  refine ⟨fun x h c hc => ?_, fun x h => ?_, fun x h => ?_, fun x h => ?_, fun x h => ?_, fun x h => hm' x (g.kept x h)⟩
  · rcases hm x h with rfl | h'
    · rcases ha h with h | h | h
      · exact old x h c hc
      · simp [h] at hc
      · exact .inr (.inl h)
    · exact old x h' c hc
  · rcases g.begun x h with h | h | h
    · exact .inl (hm' x h)
    · by_cases e : x = a
      · subst e; exact now.elim .inl fun h => .inr (.inr h.2)
      · exact .inr (.inl (still h fun h => (keeps x h).resolve_left e))
    · exact .inr (.inr (hlf x h))
  · rcases g.late x h with h | ⟨u, hu, h⟩
    · exact .inl (hm' x h)
    · by_cases e : u = t
      · subst e
        rcases keeps x h with rfl | h
        · exact now.elim .inl fun h => absurd h.1 hu
        · exact .inr ⟨u, hu, by simpa using h⟩
      · exact .inr ⟨u, hu, by simpa [e] using h⟩
  · rcases hm x h with rfl | h
    · exact .inr led
    · exact g.from_there x h
  · rcases h with h | h
    · rcases hl' x h with rfl | h
      · exact led
      · exact g.before x (.inl h)
    · rcases mem_of h with h | h
      · exact g.before x (.inr ⟨t, by simp [hf, h]⟩)
      · exact g.before x (.inr h)

theorem good_step {s s' : At A T} (g : Good holds cell early start s) (st : Step holds cell early s s') : Good holds cell early start s' := by
  cases st with
  | begins t a hl hf =>
    have more : ∀ x, (∃ b, s.begun b ∧ Leads holds b x) → ∃ b, (b = a ∨ s.begun b) ∧ Leads holds b x := fun x ⟨b, hb, l⟩ => ⟨b, .inr hb, l⟩
    refine ⟨fun x h c hc => ?_, fun x h => ?_, fun x h => ?_, fun x h => (g.from_there x h).imp id (more x), fun x h => ?_, g.came, g.once, g.kept, g.into⟩
    · rcases g.goes_on x h c hc with h | h | h | h
      · exact .inl h
      · exact .inr (.inl h)
      · exact .inr (.inr (.inl (still h (by simp [hf]))))
      · exact .inr (.inr (.inr h))
    · rcases h with rfl | h
      · exact .inr (.inl ⟨t, by simp⟩)
      · exact (g.begun x h).imp id fun h => h.imp (fun h => still h (by simp [hf])) id
    · rcases h with ⟨rfl, h⟩ | h
      · exact .inr ⟨t, h, by simp⟩
      · refine (g.late x h).imp id fun ⟨u, hu, has⟩ => ⟨u, hu, ?_⟩
        by_cases e : u = t
        · subst e; simp [hf] at has
        · simpa [e] using has
    · rcases h with h | h
      · exact more x (g.before x (.inl h))
      · rcases mem_of h with h | h
        · rw [List.mem_singleton.1 h]; exact ⟨a, .inl rfl, .self⟩
        · exact more x (g.before x (.inr h))
  | known t a rest hf hm =>
    have ⟨h1, h2, h3, h4, h5, h6⟩ := looked g hf (m := s.marked) (lf := s.left) (l := s.list) (fun _ => .inr) (fun _ h => h) (.inl hm) (fun _ h => h) (fun _ h => h)
      (fun _ h => .inr h) .inl
    exact ⟨h1, h2, h3, h4, h5, g.came, g.once, h6, g.into⟩
  | apart t a rest hf he hc =>
    have ⟨h1, h2, h3, h4, h5, h6⟩ := looked g hf (m := s.marked) (lf := fun x => x = a ∨ s.left x) (l := s.list) (fun _ => .inr) (fun _ h => h) (.inr ⟨he, .inl rfl⟩)
      (fun _ h => .inr h) (fun _ h => h) (fun _ h => .inr h) .inl
    exact ⟨h1, h2, h3, h4, h5, g.came, g.once, h6, g.into⟩
  | leaf t a rest hf hm _ hn =>
    have ⟨h1, h2, h3, h4, h5, h6⟩ := looked g hf (m := fun x => x = a ∨ s.marked x) (lf := s.left) (l := s.list) (fun _ h => h) (fun _ => .inr) (.inl (.inl rfl))
      (fun _ h => h) (fun _ h => h) (fun _ h => .inr h) (fun _ => .inr (.inl hn))
    exact ⟨h1, h2, h3, h4, h5, fun x h => .inr (g.came x h), g.once, h6, g.into⟩
  | look t a rest hf hm hn =>
    have ⟨h1, h2, h3, h4, h5, h6⟩ := looked g hf (m := fun x => x = a ∨ s.marked x) (lf := s.left) (l := fun u => if u = t then a :: s.list t else s.list u) (fun _ h => h)
      (fun _ => .inr) (.inl (.inl rfl)) (fun _ h => h) (fun _ h => still h fun h => List.mem_cons_of_mem _ h)
      (fun _ h => (mem_of h).elim (fun h => (List.mem_cons.1 h).imp id fun h => ⟨t, h⟩) .inr) (fun _ => .inr (.inr ⟨t, by simp⟩))
    refine ⟨h1, h2, h3, h4, h5, fun x h => ?_, List.nodup_cons.2 ⟨fun h => hm (g.came a h), g.once⟩, h6, fun u hu x h => ?_⟩
    · exact (List.mem_cons.1 h).imp id (g.came x)
    · by_cases e : u = t
      · subst e
        rcases List.mem_cons.1 (by simpa using h) with rfl | h
        · exact hn hu
        · exact g.into u hu x h
      · exact g.into u hu x (by simpa [e] using h)
  | next t a rest hf hl =>
    have led : ∃ b, s.begun b ∧ Leads holds b a := g.before a (.inl ⟨t, by simp [hl]⟩)
    refine ⟨fun x h c hc => ?_, fun x h => ?_, fun x h => ?_, g.from_there, fun x h => ?_, g.came, g.once, g.kept, fun u hu x h => ?_⟩
    · rcases g.goes_on x h c hc with h | h | h | h
      · exact .inl h
      · by_cases e : x = a
        · subst e; exact .inr (.inr (.inl ⟨t, by simpa using hc⟩))
        · exact .inr (.inl (still h fun h => by simpa [hl, e] using h))
      · exact .inr (.inr (.inl (still h (by simp [hf]))))
      · exact .inr (.inr (.inr h))
    · exact (g.begun x h).imp id fun h => h.imp (fun h => still h (by simp [hf])) id
    · refine (g.late x h).imp id fun ⟨u, hu, has⟩ => ⟨u, hu, ?_⟩
      by_cases e : u = t
      · subst e; simp [hf] at has
      · simpa [e] using has
    · rcases h with h | h
      · rcases mem_of h with h | h
        · exact g.before x (.inl ⟨t, by simp [hl, h]⟩)
        · exact g.before x (.inl h)
      · rcases mem_of h with h | h
        · have ⟨b, hb, l⟩ := led; exact ⟨b, hb, .on l h⟩
        · exact g.before x (.inr h)
    · by_cases e : u = t
      · subst e; exact g.into u hu x (by simp [hl, by simpa using h])
      · exact g.into u hu x (by simpa [e] using h)

theorem good {s s' : At A T} (b : Begins holds s) (r : Runs holds cell early s s') : Good holds cell early s.marked s' := by
  induction r with
  | none => exact good_begins b
  | more _ st ih => exact good_step ih st

/-- **No object comes on a list twice,** whichever thread's, and none that was marked at the start. -/
theorem once {s s' : At A T} (b : Begins holds s) (r : Runs holds cell early s s') : s'.came.Nodup := (good b r).once

/-- **Who marks early goes into no cell:** none is on its list, from which alone it goes into things (`Step.next`). So it waits for nobody. -/
theorem into_no_cell {s s' : At A T} (b : Begins holds s) (r : Runs holds cell early s s') {t : T} (e : early t) {a : A} (h : a ∈ s'.list t) : ¬ cell a :=
  (good b r).into t e a h

/-- What was left as it is is marked in the end, if one that marks late began with it. -/
private theorem of_left {s s' : At A T} (b : Begins holds s) (r : Runs holds cell early s s') (d : s'.done) (w : s'.whole) {a : A} (h : s'.left a) : s'.marked a := by
  rcases (good b r).late a (w a h) with h | ⟨t, _, h⟩
  · exact h
  · simp [(d t).2] at h

/-- What's marked at an end is closed: an end can be the next one's start. -/
theorem end_is_closed {s s' : At A T} (b : Begins holds s) (r : Runs holds cell early s s') (d : s'.done) (w : s'.whole) : closed holds s'.marked := fun a h c hc => by
  rcases (good b r).goes_on a h c hc with h | ⟨t, h⟩ | ⟨t, h⟩ | h
  · exact h
  · simp [(d t).1] at h
  · simp [(d t).2] at h
  · exact of_left b r d w h

/-- **Whatever somebody began with is marked in the end, and all that it leads to,** where one that marks late began with each cell that was left as it is. -/
theorem all_that_it_leads_to {s s' : At A T} (b : Begins holds s) (r : Runs holds cell early s s') (d : s'.done) (w : s'.whole) {a x : A} (h : s'.begun a)
    (l : Leads holds a x) : s'.marked x := by
  induction l with
  | self =>
    rcases (good b r).begun a h with h | ⟨t, h⟩ | h
    · exact h
    · simp [(d t).2] at h
    · exact of_left b r d w h
  | on _ hc ih => exact end_is_closed b r d w _ ih _ hc

/-- **And nothing else is** than that and what was before. -/
theorem nothing_else {s s' : At A T} (b : Begins holds s) (r : Runs holds cell early s s') {x : A} (h : s'.marked x) : s.marked x ∨ ∃ a, s'.begun a ∧ Leads holds a x :=
  (good b r).from_there x h

/-- **So who marks a part first changes nothing:** two ways to go, by any threads in any order, that begin alike and mark the same in the end, `whole` with all that it leads to.
In the second one others mark parts of that as well, before, meanwhile or after, some of them early. -/
theorem parts_first {s one two : At A T} {whole : A} (b : Begins holds s) (r₁ : Runs holds cell early s one) (d₁ : one.done) (w₁ : one.whole)
    (r₂ : Runs holds cell early s two) (d₂ : two.done) (w₂ : two.whole) (h₁ : ∀ a, one.begun a ↔ a = whole) (h₂ : two.begun whole)
    (parts : ∀ a, two.begun a → Leads holds whole a) (x : A) : one.marked x ↔ two.marked x := by
  have goes : ∀ {a c : A}, Leads holds whole a → Leads holds a c → Leads holds whole c := fun h l => by
    induction l with
    | self => exact h
    | on _ hc ih => exact .on ih hc
  constructor
  · intro h
    rcases nothing_else b r₁ h with h | ⟨a, ha, l⟩
    · exact (good b r₂).kept x h
    · rw [(h₁ a).1 ha] at l; exact all_that_it_leads_to b r₂ d₂ w₂ h₂ l
  · intro h
    rcases nothing_else b r₂ h with h | ⟨a, ha, l⟩
    · exact (good b r₁).kept x h
    · exact all_that_it_leads_to b r₁ d₁ w₁ ((h₁ whole).2 rfl) (goes (parts a ha) l)

/-! ## Controls -/

namespace Control

/-- `mark_kept` before: whatever isn't marked yet comes on the list, and is marked as it's taken off. One thread, and what came on the list in all. -/
def before (holds : Nat → List Nat) : Nat → List Nat → List Nat → List Nat → List Nat
  | 0, _, _, came => came
  | _, [], _, came => came
  | n + 1, a :: list, marked, came =>
    if a ∈ marked then before holds n list marked came
    else
      let new := (holds a).filter (· ∉ a :: marked)
      before holds n (new ++ list) (a :: marked) (new ++ came)

/-- An array whose four fields have one empty array: it came on the list four times. -/
example : before (fun a => if a = 0 then [1, 1, 1, 1] else []) 20 [0] [] [0] = [1, 1, 1, 1, 0] := by decide

/-- One that marks early alone doesn't mark all: 0 holds the cell 1, which holds 2. The cell is left, and nobody begins with it: neither is marked. So `whole` is asked for. -/
example : ∃ s' : At Nat Unit,
    Runs (fun a => if a < 2 then [a + 1] else []) (· = 1) (fun _ => True) ⟨fun _ => False, fun _ => [], fun _ => [], [], fun _ => False, fun _ => False, fun _ => False⟩ s' ∧
    s'.done ∧ s'.begun 0 ∧ ¬ s'.marked 1 := by
  refine ⟨_, .more (.more (.more (.more .none (.begins () 0 rfl rfl)) (.look () 0 [] rfl (by simp) (by simp))) (.next () 0 [] rfl rfl)) (.apart () 1 [] rfl trivial rfl), ?_, ?_, ?_⟩
  · intro t; simp
  · simp
  · simp

end Control

#print axioms once
#print axioms into_no_cell
#print axioms all_that_it_leads_to
#print axioms nothing_else
#print axioms end_is_closed
#print axioms parts_first

end MarkedOnce
