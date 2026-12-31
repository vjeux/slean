/-!
# The jobs of a build's modules, made from below (spec 031 FR146)

Lake goes from a module to its imports, one after the other, and makes a module's job once it has theirs (`recFetchImports`, `src/lake/Lake/Build/Module.lean`); the
build's store has each that was made, so nobody makes one twice (`recFetchAcyclic`, `Lake/Build/Topological.lean`). That's one thread. Ours makes the same jobs with the
same functions from the modules that import nothing upwards, each once those that it imports are there, on all threads, and Lake's walk goes on behind it.

What has to hold: **the store has the same jobs in the end, and the monitor is told of the same ones in the same order.**

* A job is a function of the jobs below it (`World.make`): so it has one value (`value`), whoever makes it and when. `lakes_store_is_right`: Lake's walk puts just these into the
  store. `ours_is_right`: ours does, in whichever order (`Order`): each module only once all that it imports are there. `same_store`: both have the same.
* What a module's job registers is told by its place in Lake's walk, whatever ran first: `told_in_order` (whoever keeps it in whichever order, sorted by the places it's Lake's list, if what one place
  registers is kept in its own order), and nothing is told twice or lost when Lake's walk comes to each place one after the other (`told_step_by_step`).
* Lake's walk may go on from any store that's right, also one with a part of the modules (`any_right_start_is_as_good`): so a module may be left to it, with all above, and one that another
  walk made is no matter.
* Two controls: an order that doesn't wait for the imports makes another job (`Controls.too_early`), and telling by who's first tells another order (`Controls.by_who_is_first`).

**A source that a target writes.** What a module imports is what its source says, and a target can write that: what a library needs before its modules (`needs`, a package's downloads), or what a
module's own jobs ask for. Lake reads each source as its walk comes to the module, behind all that it has waited for by then. Ours reads sources ahead, so it ends before the first such target
(`Walk::goes`). `Way` is Lake's walk as a list of what it does, reading and writing, and `ahead` ours: it reads all that comes before the first writing at once, in any order, and hands on what it read of those
that the walk comes to. `reads_the_same`: each source as Lake's walk reads it there. The control reads one that comes behind a writing, too, and has the old text (`Controls.too_far`): that's how it was
until perf-snapshot found it, Dec 29, 2026.

**The modules of a library.** Before that walk Lake looks which modules the library has (`recCollectLocalModules`): it reads the source of one after the other, goes on by what that imports, and waits for
nothing else. Ours reads them ahead, all at once, and the walk takes what was read of a module as it comes to it. `looks_the_same`: it comes to the same modules in the same order and has the same of each,
whichever were read ahead, some that it never comes to among them.

**Where a module is below itself there's no order,** and nothing here speaks of it: the walk that looks for one finds that out before the modules above it are made (`Walk::goes`), and Lake's own walk
says the cycle.

Not here: that what the jobs' functions do besides (reading files, asking the clock) has no order among modules. It has none in Lake either: a job runs as a task when it's fetched, beside others.

| here | in the code | as read |
|---|---|---|
| `Order`: each once those that it imports are there | `ports/slean-lake/src/build/ahead.rs` `Walk::makes` | `fe65e0ec` |
| Lake's walk: the places; `comesTo`, `left`: where it ends | `ports/slean-lake/src/build/ahead.rs` `Walk::goes` | `65202200` |
| which modules there are, and what each imports; `known`: what's read at once | `ports/slean-lake/src/build/ahead.rs` `Walk::reads` | `c97730d4` |
| the same, of one module | `ports/slean-lake/src/build/ahead.rs` `header_of` | `aca5f81a` |
| the same: one that's there, or not yet | `ports/slean-lake/src/build/ahead.rs` `Walk::meets` | `4cd1bd15` |
| the same: one that another walk is at | `ports/slean-lake/src/build/ahead.rs` `Walk::claims` | `76ce48ce` |
| `oursReads`: what the store gets of what was read | `ports/slean-lake/src/build/ahead.rs` `Walk::hands_in` | `295bf733` |
| the same: which modules the walk has come to | `ports/slean-lake/src/build/ahead.rs` `Walk::takes` | `51ab8348` |
| `Does.waits`: what a library needs | `ports/slean-lake/src/build/ahead.rs` `needs_of` | `8517ae87` |
| the same: a download | `ports/slean-lake/src/build/package.rs` `may_fetch_build_cache` | `af770e09` |
| the same: what a module's own jobs ask for | `ports/slean-lake/src/build/ahead.rs` `has_targets` | `a5afb832` |
| the same: what those that it imports have it load | `ports/slean-lake/src/build/ahead.rs` `is_loaded` | `9ab491a1` |
| where there's nothing that it needs | `ports/slean-lake/src/build/ahead.rs` `Walk::asks` | `9416d3d5` |
| `and_again` | `ports/slean-lake/src/build/ahead.rs` `make` | `415b95a6` |
| the same: that Lake's walk is behind the target by then | `ports/slean-lake/src/build/ahead.rs` `behind` | `04385c54` |
| `tell`: what lies before a place | `ports/slean-lake/src/build/ahead.rs` `All::tells` | `d4bb300c` |
| the same: one of Lake's walk's steps | `ports/slean-lake/src/build/ahead.rs` `Ahead::comes_to` | `e416b9ac` |
| the same: up to which place, for each module | `ports/slean-lake/src/build/ahead.rs` `Walk::ends` | `26c9b39f` |
| `of_place`: what one place registers, in its order | `ports/slean-lake/src/build/ahead.rs` `keeps` | `817cbd92` |
| the same | `ports/slean-lake/src/build/ahead.rs` `at_it` | `4a4f7c87` |
| the store: whoever asks finds what was made | `ports/slean-lake/src/build/fetch.rs` `job_in` | `e00e521d` |
| the same: ahead of Lake's walk | `ports/slean-lake/src/build/ahead.rs` `Pass::job` | `b346060d` |
| `looks`: Lake's walk over a library's modules | `ports/slean-lake/src/build/library.rs` `collect_go` | `97cb4c94` |
| `looksBehind`: what was read ahead of it | `ports/slean-lake/src/build/ahead.rs` `Sources::of` | `dc8d5845` |
| the same: one of its steps | `ports/slean-lake/src/build/ahead.rs` `Sources::comes_to` | `4b2feac3` |
| `put` | `ports/slean-lake/src/build/fetch.rs` `put_job` | `be02984e` |
| the same: of many | `ports/slean-lake/src/build/fetch.rs` `put_all` | `b6e5a511` |
-/

namespace JobsInAnyOrder

variable {Mod Job : Type}

structure World (Mod Job : Type) where
  imports : Mod → List Mod
  /-- What Lake's function for a module's job makes of the jobs of its imports. -/
  make : Mod → List Job → Job
  /-- A module is higher than each that it imports: none is below itself. -/
  height : Mod → Nat
  lower : ∀ m, ∀ i ∈ imports m, height i < height m

variable (w : World Mod Job)

/-- The one job that a module can have. -/
def value (m : Mod) : Job :=
  w.make m ((w.imports m).attach.map fun i => value i.1)
termination_by w.height m
decreasing_by exact w.lower m i.1 i.2

theorem value_eq (m : Mod) : value w m = w.make m ((w.imports m).map (value w)) := by
  rw [value]; congr 1
  exact List.attach_map_subtype_val (w.imports m) ▸ by simp

/-- The build's store. -/
abbrev Store (Mod Job : Type) := Mod → Option Job

def put [DecidableEq Mod] (s : Store Mod Job) (m : Mod) (j : Job) : Store Mod Job := fun x => if x = m then some j else s x

/-- Each job that the store has is the module's one. -/
def Right (s : Store Mod Job) : Prop := ∀ m j, s m = some j → j = value w m

def Has (s : Store Mod Job) (m : Mod) : Prop := (s m).isSome

theorem mapM_right {s : Store Mod Job} (h : Right w s) :
    ∀ {l : List Mod} {jobs}, l.mapM s = some jobs → jobs = l.map (value w)
  | [], jobs, e => by simpa using e.symm
  | i :: l, jobs, e => by
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at e
    obtain ⟨j, hj, js, hjs, rfl⟩ := e
    simp [h i j hj, mapM_right h hjs]

theorem mapM_has {s : Store Mod Job} : ∀ {l : List Mod}, (∀ i ∈ l, Has s i) → ∃ jobs, l.mapM s = some jobs
  | [], _ => ⟨[], rfl⟩
  | i :: l, h => by
    obtain ⟨j, hj⟩ := Option.isSome_iff_exists.mp (h i (by simp))
    obtain ⟨js, hjs⟩ := mapM_has (l := l) fun x hx => h x (by simp [hx])
    exact ⟨j :: js, by simp [hj, hjs]⟩

variable [DecidableEq Mod]

/-- Makes the job of `m`, if the store has all that it needs and hasn't got it: what one thread of ours does. -/
def step (s : Store Mod Job) (m : Mod) : Store Mod Job :=
  match s m, (w.imports m).mapM s with
  | none, some jobs => put s m (w.make m jobs)
  | _, _ => s

theorem step_right {s : Store Mod Job} (h : Right w s) (m : Mod) : Right w (step w s m) := by
  unfold step; split
  · rename_i jobs hn hj
    intro x j e
    by_cases hx : x = m
    · subst hx
      simp only [put, ite_true, Option.some.injEq] at e
      rw [← e, mapM_right w h hj, ← value_eq]
    · exact h x j (by simpa [put, hx] using e)
  · exact h

theorem step_keeps {s : Store Mod Job} (m : Mod) {x : Mod} (h : Has s x) : Has (step w s m) x := by
  unfold step; split
  · by_cases hx : x = m <;> simp_all [Has, put]
  · exact h

theorem step_makes {s : Store Mod Job} {m : Mod} (h : ∀ i ∈ w.imports m, Has s i) : Has (step w s m) m := by
  obtain ⟨jobs, hj⟩ := mapM_has h
  unfold step
  cases hm : s m with
  | none => simp [hj, Has, put]
  | some j => simp [Has, hm]

/-- An order in which our threads make jobs: each module once all that it imports are there. (Steps that run at the same time are none of the others' imports, so one of their orders is one.) -/
def Order (s : Store Mod Job) : List Mod → Prop
  | [] => True
  | m :: l => (∀ i ∈ w.imports m, Has s i) ∧ Order (step w s m) l

def ours (s : Store Mod Job) (l : List Mod) : Store Mod Job := l.foldl (step w) s

theorem ours_is_right {l : List Mod} : ∀ {s : Store Mod Job}, Right w s → Right w (ours w s l) := by
  induction l with
  | nil => exact id
  | cons m l ih => exact fun h => ih (step_right w h m)

theorem ours_keeps {l : List Mod} : ∀ {s : Store Mod Job} {x}, Has s x → Has (ours w s l) x := by
  induction l with
  | nil => exact id
  | cons m l ih => exact fun h => ih (step_keeps w m h)

theorem ours_has_all {l : List Mod} : ∀ {s : Store Mod Job}, Order w s l → ∀ m ∈ l, Has (ours w s l) m := by
  induction l with
  | nil => intro s _ m h; cases h
  | cons a l ih =>
    intro s ⟨ha, ho⟩ m hm
    rcases List.mem_cons.mp hm with e | hm
    · subst e; exact ours_keeps w (l := l) (step_makes w ha)
    · exact ih ho m hm

mutual
/-- Lake's walk: the job of `m` from the store, or made once its imports have theirs. -/
def lakes (s : Store Mod Job) (m : Mod) : Store Mod Job :=
  match s m with
  | some _ => s
  | none => step w (lakesAll s (w.imports m) (w.height m) (w.lower m)) m
termination_by (w.height m, 1, 0)
decreasing_by exact Prod.Lex.right _ (Prod.Lex.left _ _ Nat.zero_lt_one)

/-- The same for each of `l`, all of which are lower than `h`. -/
def lakesAll (s : Store Mod Job) (l : List Mod) (h : Nat) (lower : ∀ i ∈ l, w.height i < h) : Store Mod Job :=
  match l with
  | [] => s
  | i :: l => lakesAll (lakes s i) l h fun x hx => lower x (by simp [hx])
termination_by (h, 0, l.length)
decreasing_by
  · exact Prod.Lex.left _ _ (lower i (by simp))
  · exact Prod.Lex.right _ (Prod.Lex.right _ (by simp))
end

mutual
theorem lakes_facts (s : Store Mod Job) (m : Mod) :
    (Right w s → Right w (lakes w s m)) ∧ (∀ x, Has s x → Has (lakes w s m) x) ∧ Has (lakes w s m) m := by
  unfold lakes; split
  · rename_i j hj
    exact ⟨id, fun _ => id, by simp [Has, hj]⟩
  · obtain ⟨r, k, a⟩ := lakesAll_facts s (w.imports m) (w.height m) (w.lower m)
    exact ⟨fun h => step_right w (r h) m, fun x h => step_keeps w m (k x h), step_makes w a⟩
termination_by (w.height m, 1, 0)
decreasing_by exact Prod.Lex.right _ (Prod.Lex.left _ _ Nat.zero_lt_one)

theorem lakesAll_facts (s : Store Mod Job) (l : List Mod) (h : Nat) (lower : ∀ i ∈ l, w.height i < h) :
    (Right w s → Right w (lakesAll w s l h lower)) ∧ (∀ x, Has s x → Has (lakesAll w s l h lower) x) ∧
      ∀ i ∈ l, Has (lakesAll w s l h lower) i := by
  match l with
  | [] => unfold lakesAll; exact ⟨id, fun _ => id, by simp⟩
  | i :: l =>
    unfold lakesAll
    obtain ⟨r, k, a⟩ := lakes_facts s i
    obtain ⟨r', k', a'⟩ := lakesAll_facts (lakes w s i) l h fun x hx => lower x (by simp [hx])
    refine ⟨r' ∘ r, fun x hx => k' x (k x hx), fun x hx => ?_⟩
    rcases List.mem_cons.mp hx with e | hx
    · subst e; exact k' _ a
    · exact a' x hx
termination_by (h, 0, l.length)
decreasing_by
  · exact Prod.Lex.left _ _ (lower i (by simp))
  · exact Prod.Lex.right _ (Prod.Lex.right _ (by simp))
end

theorem lakes_store_is_right {s : Store Mod Job} (h : Right w s) (m : Mod) : lakes w s m m = some (value w m) := by
  obtain ⟨r, _, a⟩ := lakes_facts w s m
  obtain ⟨j, hj⟩ := Option.isSome_iff_exists.mp a
  rw [hj, r h m j hj]

/-- Whatever our threads have made, in whichever order, a module of theirs has the job that Lake's walk alone would have made. -/
theorem same_store {s : Store Mod Job} (h : Right w s) {l : List Mod} (o : Order w s l) {m : Mod} (hm : m ∈ l) :
    ours w s l m = lakes w s m m := by
  obtain ⟨j, hj⟩ := Option.isSome_iff_exists.mp (ours_has_all w o m hm)
  rw [hj, ours_is_right w h m j hj, lakes_store_is_right w h]

/-- Lake's walk behind ours, whether or not ours has made that module, comes to what it comes to alone. -/
theorem any_right_start_is_as_good {s : Store Mod Job} (h : Right w s) (l : List Mod) (m : Mod) :
    lakes w (ours w s l) m m = lakes w s m m := by
  rw [lakes_store_is_right w (ours_is_right w h), lakes_store_is_right w h]

/-! ## What the monitor is told -/

/-- What was registered, with its place in Lake's walk. -/
abbrev Kept (Line : Type) := List (Nat × Line)

/-- What lies at the places up to `to`, and what's left. -/
def tell {Line : Type} (k : Kept Line) (to : Nat) : List Line × Kept Line :=
  ((k.takeWhile (·.1 ≤ to)).map (·.2), k.dropWhile (·.1 ≤ to))

/-- Lake's walk comes to the places `at_`, one after the other, and to the end. -/
def told {Line : Type} (k : Kept Line) : List Nat → List Line
  | [] => k.map (·.2)
  | p :: at_ => (tell k p).1 ++ told (tell k p).2 at_

/-- Nothing is lost, told twice or moved, wherever the walk stops on its way. -/
theorem told_step_by_step {Line : Type} (at_ : List Nat) : ∀ k : Kept Line, told k at_ = k.map (·.2) := by
  induction at_ with
  | nil => intro k; rfl
  | cons p at_ ih =>
    intro k
    rw [told, ih, tell, ← List.map_append, List.takeWhile_append_dropWhile]

/-- The lines of one place, in their order. -/
def of_place {Line : Type} (k : Kept Line) (p : Nat) : Kept Line := k.filter (·.1 = p)

/-- Two lists that go up by their places, and have the same at each place, are one. -/
theorem same_places {Line : Type} : ∀ {a b : Kept Line}, a.Pairwise (·.1 ≤ ·.1) → b.Pairwise (·.1 ≤ ·.1) → (∀ p, of_place a p = of_place b p) → a = b
  | [], [], _, _, _ => rfl
  | [], y :: b, _, _, s => by have := s y.1; simp [of_place] at this
  | x :: a, [], _, _, s => by have := s x.1; simp [of_place] at this
  | x :: a, y :: b, ha, hb, s => by
    have hx : x ∈ of_place (y :: b) x.1 := by rw [← s]; simp [of_place]
    have hy : y ∈ of_place (x :: a) y.1 := by rw [s]; simp [of_place]
    simp only [of_place, List.mem_filter, decide_eq_true_eq] at hx hy
    have le₁ : y.1 ≤ x.1 := by
      rcases List.mem_cons.mp hx.1 with e | h
      · simp [e]
      · exact (List.pairwise_cons.mp hb).1 x h
    have le₂ : x.1 ≤ y.1 := by
      rcases List.mem_cons.mp hy.1 with e | h
      · simp [e]
      · exact (List.pairwise_cons.mp ha).1 y h
    have e : x.1 = y.1 := Nat.le_antisymm le₂ le₁
    have h := s x.1
    simp only [of_place, List.filter_cons, e, decide_true, ite_true, List.cons.injEq] at h
    have rest : ∀ p, of_place a p = of_place b p := by
      intro p
      have := s p
      simp only [of_place, List.filter_cons] at this
      by_cases c : y.1 = p
      · subst c; exact h.2
      · simpa [e, c, of_place] using this
    rw [h.1, same_places (List.pairwise_cons.mp ha).2 (List.pairwise_cons.mp hb).2 rest]

/-- What was kept in any order, sorted by its places, is what Lake's walk registers one after the other, if what each place registers was kept in its order. -/
theorem told_in_order {Line : Type} {k lakesOwn : Kept Line} (o : lakesOwn.Pairwise (·.1 ≤ ·.1))
    (same : ∀ p, of_place k p = of_place lakesOwn p) : k.mergeSort (fun a b => decide (a.1 ≤ b.1)) = lakesOwn := by
  have t : ∀ a b c : Nat × Line, decide (a.1 ≤ b.1) = true → decide (b.1 ≤ c.1) = true → decide (a.1 ≤ c.1) = true := by
    intro a b c; simp only [decide_eq_true_eq]; omega
  have u : ∀ a b : Nat × Line, (decide (a.1 ≤ b.1) || decide (b.1 ≤ a.1)) = true := by
    intro a b; simp only [Bool.or_eq_true, decide_eq_true_eq]; omega
  refine same_places ((List.pairwise_mergeSort t u k).imp fun h => by simpa using h) o fun p => ?_
  rw [← same p]
  -- a sort that keeps those of one place in their order
  have there : (of_place k p).Sublist (k.mergeSort fun a b => decide (a.1 ≤ b.1)) := by
    refine List.sublist_mergeSort t u ?_ List.filter_sublist
    refine List.pairwise_iff_forall_sublist.mpr fun {a b} h => ?_
    have ha := h.subset (by simp : a ∈ [a, b]); have hb := h.subset (by simp : b ∈ [a, b])
    simp only [of_place, List.mem_filter, decide_eq_true_eq] at ha hb
    simp [ha.2, hb.2]
  have all := there.filter fun a : Nat × Line => decide (a.1 = p)
  have twice : (of_place k p).filter (fun a : Nat × Line => decide (a.1 = p)) = of_place k p := by simp [of_place]
  rw [twice] at all
  exact (all.eq_of_length (((List.mergeSort_perm k _).filter _).length_eq).symm).symm

/-! ## Sources that a target writes -/

/-- What Lake's walk does, one after the other: it reads the source of a module, or waits for a target that writes some. -/
inductive Does (Mod Text : Type) where
  | reads (m : Mod)
  | waits (writes : Mod → Option Text)

variable {Text : Type}

/-- The sources behind a target that writes some. -/
def written (files : Mod → Text) (writes : Mod → Option Text) : Mod → Text := fun m => (writes m).getD (files m)

/-- What Lake's walk reads of each module, in its order. -/
def lakesReads (files : Mod → Text) : List (Does Mod Text) → List (Mod × Text)
  | [] => []
  | .reads m :: way => (m, files m) :: lakesReads files way
  | .waits w :: way => lakesReads (written files w) way

/-- The modules that ours comes to: up to the first target. -/
def comesTo : List (Does Mod Text) → List Mod
  | .reads m :: way => m :: comesTo way
  | _ => []

/-- What's left to Lake's walk behind ours: from that target on. -/
def left : List (Does Mod Text) → List (Does Mod Text)
  | .reads _ :: way => left way
  | way => way

/-- Ours reads the modules `known` at once, before anybody waits for anything, and hands on what it read of those that it comes to; Lake's walk goes on behind it. -/
def oursReads (files : Mod → Text) (known : Mod → Option Text) (way : List (Does Mod Text)) : List (Mod × Text) :=
  (comesTo way).map (fun m => (m, (known m).getD (files m))) ++ lakesReads files (left way)

omit [DecidableEq Mod] in
/-- Whatever was read ahead, if it was read by now: each module's source is the one that Lake's walk reads there. -/
theorem reads_the_same {files : Mod → Text} {known : Mod → Option Text} (now : ∀ m t, known m = some t → t = files m) (way : List (Does Mod Text)) :
    oursReads files known way = lakesReads files way := by
  induction way with
  | nil => rfl
  | cons does way ih =>
    cases does with
    | waits w => rfl
    | reads m =>
      have : (known m).getD (files m) = files m := by cases h : known m with
        | none => rfl
        | some t => simpa using now m t h
      simp only [oursReads, comesTo, left, lakesReads, List.map_cons, List.cons_append, this] at ih ⊢
      rw [ih]

omit [DecidableEq Mod] in
/-- And behind the target it may begin again, with what's read from then on. -/
theorem and_again (files : Mod → Text) (w : Mod → Option Text) {known : Mod → Option Text} (now : ∀ m t, known m = some t → t = written files w m) (way : List (Does Mod Text)) :
    oursReads (written files w) known way = lakesReads files (.waits w :: way) := reads_the_same now way

/-! ## The modules of a library -/

/-- Lake's walk that looks which modules a library has: it reads the source of each that it comes to, and goes on by what that says. `sources` are the files as they are now, `next` what
the walk does behind the ones that it has read: the next one, or none. (It waits for nothing else, so no source changes meanwhile.) -/
def looks (sources : Mod → Text) (next : List (Mod × Text) → Option Mod) : Nat → List (Mod × Text) → List (Mod × Text)
  | 0, read => read
  | n + 1, read => match next read with
    | none => read
    | some m => looks sources next n (read ++ [(m, sources m)])

/-- The same walk, which takes what was read ahead of a module as it comes to it. -/
def looksBehind (sources : Mod → Text) (ahead : Mod → Option Text) (next : List (Mod × Text) → Option Mod) : Nat → List (Mod × Text) → List (Mod × Text)
  | 0, read => read
  | n + 1, read => match next read with
    | none => read
    | some m => looksBehind sources ahead next n (read ++ [(m, (ahead m).getD (sources m))])

omit [DecidableEq Mod] in
/-- It reads the same of the same modules, in the same order, whichever were read ahead: also some that it doesn't come to. -/
theorem looks_the_same {sources : Mod → Text} {ahead : Mod → Option Text} (now : ∀ m t, ahead m = some t → t = sources m) (next : List (Mod × Text) → Option Mod) :
    ∀ n read, looksBehind sources ahead next n read = looks sources next n read
  | 0, _ => rfl
  | n + 1, read => by
    simp only [looks, looksBehind]
    cases next read with
    | none => rfl
    | some m =>
      have : (ahead m).getD (sources m) = sources m := by cases h : ahead m with
        | none => rfl
        | some t => simpa using now m t h
      simp only [this]
      exact looks_the_same now next n _

namespace Controls

/-- A walk that waits for a target which writes the source of the module that it comes to next. -/
def writesIt : List (Does Unit Nat) := [.waits fun _ => some 7, .reads ()]

/-- One that hands on what it has read ahead of modules behind the target, too. -/
def tooFar (files : Unit → Nat) (way : List (Does Unit Nat)) : List (Unit × Nat) :=
  way.filterMap fun | .reads m => some (m, files m) | .waits _ => none

/-- It has the old text: 1, where Lake's walk reads 7. -/
theorem too_far : tooFar (fun _ => 1) writesIt = [((), 1)] ∧ lakesReads (fun _ => 1) writesIt = [((), 7)] := by decide

/-- Two modules, the first of which imports the second. -/
def two : World Bool (List Bool) where
  imports m := if m then [false] else []
  make m jobs := m :: jobs.flatten
  height m := if m then 1 else 0
  lower m i h := by cases m <;> simp_all

/-- A pass that makes a job without waiting for the imports'. -/
def early (s : Store Bool (List Bool)) (m : Bool) : Store Bool (List Bool) := put s m (two.make m ((two.imports m).filterMap s))

/-- It makes another job than Lake's walk does. -/
theorem too_early : early (fun _ => none) true true ≠ lakes two (fun _ => none) true true := by
  rw [lakes_store_is_right two (by intro m j h; cases h)]
  have : value two true = [true, false] := by rw [value_eq]; simp [two, value_eq]
  rw [this]; simp [early, put, two]

/-- Told by who was first, and not by the places, the lines come in another order. -/
theorem by_who_is_first : ([(1, 'b'), (0, 'a')] : Kept Char).map (·.2) ≠ ([(0, 'a'), (1, 'b')] : Kept Char).map (·.2) := by decide

end Controls

#print axioms same_store
#print axioms any_right_start_is_as_good
#print axioms told_step_by_step
#print axioms told_in_order
#print axioms reads_the_same
#print axioms and_again
#print axioms looks_the_same
#print axioms Controls.too_far
#print axioms Controls.too_early
#print axioms Controls.by_who_is_first

end JobsInAnyOrder
