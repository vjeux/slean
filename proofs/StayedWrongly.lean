/-!
# A module turns out to have stayed as it was wrongly (spec 043 FR34)

`lake build` leaves a module as it was above an edit that changes nothing which its last run asked for (proofs/ChangedNames.lean). Should that be wrong somewhere, by a mistake of slean's,
then a build finds it some day: each makes some of the modules all the same that it would leave. By then others may have stayed wrongly, too, in this build or in an earlier one, among them
modules that nobody builds just now. This is about what becomes of these, **whatever the mistake was**: `leaves` says in each step whether slean would leave the module, and nothing is
assumed of what it says.

A module is there with the inputs that its trace names (`At.named`) and with what its last run made (`At.is`). If it stayed as it was since then, the trace has other inputs than that run had,
and `At.stayed` says so. A find gets a number, which each build reads when it begins (`knows`), and each run keeps (`At.knew`). A module that stayed as it was since a run that knew of another
find is out of date (`isOut`), and none stays by what such a run asked (`goes`).

* `the_first_time`: the first build that knows of a find and comes to a module leaves it as a run on its inputs makes it, whatever had stayed there until then, and whatever other builds
  have done since the find: those that knew of it with other modules, and those that didn't, for they were at work already, with any.
* `as_from_nothing`: so a build that knows of it, and goes through modules in the order of their imports, ends with each of them as a build from nothing ends with it. (That's how the build
  ends that has found something: it goes through its modules once more.)
* `however_often`: and so it does where it goes through them several times. (It does where some turn out to import what their sources don't say, spec 031 FR150.)
* `whatever_was_done`: that's so behind everything that builds have ever done in a workspace, with Lake's artifact cache or without.
* Four controls: a module stays wrong with a number that its run knew of, one stays so that doesn't say that it stayed, and one does if the artifact cache doesn't say it; and one that a
  pass was done with can stay wrongly in the next one, if it has other imports there.

**What it takes from the code:**

* That a module and what's written down of it get into their place in one step (spec 017 FR88). `stayed` and the trace that has the new inputs go behind the pack's pieces in one write, and one checksum
  in front of them stands for both (`slean_pack::form::behind`). A build reads them once, together, and goes by what it read then: where that isn't theirs, for another process is writing them or was
  stopped at it, the module has no trace, and is made. What a module's `lean` has left there for its Lake is no trace either.
* That a module stays only if what the pack says of it is still what that was decided by, all of it (`put_trace`): `leaves` and `At.knew` are of one run.
* That a find's number is one that no run knew of: 64 bits drawn by chance.
* That a run on the same inputs makes the same. (Where one doesn't, each of its results is as right as any other: `Another::is_each_time`.)
* That a module has the same imports in all passes that are done with it. What its files import besides is asked as they're made, or before they're taken for up to date, and where that's news the
  pass isn't done with it: its files get no trace, or have the one of another Lake, which knew of no find. A note of an earlier build stops counting behind a pass that wasn't done with its module, and no other: that
  one is on a circle, or can't be built for what the note says. Behind that it's asked as any other module whether it's made again; where it is, and imports that still,
  it has it again in every pass from there on.
* That it's a find once the file with its number is there. To look at a module takes up to three runs of it; whoever stops the build before that's through has found nothing yet, and the module itself is
  right then.

| here | in the code | as read |
|---|---|---|
| `knows`, once for a build | `ports/slean-lake/src/build/finds.rs` `last` | `60299525` |
| the same: what the file says | `ports/slean-lake/src/build/finds.rs` `number` | `9696f610` |
| `Fresh`: the number that a find gets | `ports/slean-lake/src/build/finds.rs` `found` | `42c006a9` |
| `isOut` | `ports/slean-lake/src/build/finds.rs` `is_out` | `b28566ad` |
| `goes`: asked of the module that's there | `ports/slean-lake/src/build/module_imports.rs` `module_trace` | `e11e8129` |
| the same: asked of the one in the artifact cache | `ports/slean-lake/src/build/module_imports.rs` `fetch_from_cache` | `4991de51` |
| the same: that one gets into its place, and `stayed` with it | `ports/slean-lake/src/build/module_imports.rs` `put_module` | `faa38388` |
| the same: what's read of it, trace and `At.stayed` at once | `ports/slean-lake/src/build/common.rs` `read_trace` | `a65c03f2` |
| the same, out of the module's pack | `engines/slean-pack/src/lake_traces.rs` `trace_of` | `24221869` |
| the same: both of one write, or neither | `engines/slean-pack/src/lake_traces.rs` `traces_in` | `fd499f04` |
| the same: read again once nobody writes | `engines/slean-pack/src/lake_traces.rs` `read_whole` | `68939dbb` |
| the same: a module's entry in the cache | `ports/slean-lake/src/build/module_imports.rs` `own_entry` | `6d281996` |
| the same: the one that comes out of there | `ports/slean-lake/src/build/module_imports.rs` `restore_native_in` | `994e1467` |
| the same: what's kept of that | `ports/slean-lake/src/build/kept.rs` `of_cached` | `b31ac347` |
| the same: `leaves` counts only where the run knew of the last find | `ports/slean-lake/src/build/kept.rs` `decided` | `038e2df3` |
| the same: what a run keeps | `ports/slean-lake/src/build/kept.rs` `of_made` | `155b8370` |
| `At.stayed`, once a module stays | `engines/slean-pack/src/lake_traces.rs` `put_trace` | `ea6d36f0` |
| the same, as it's written | `engines/slean-pack/src/grown.rs` `Kept::once_it_stayed` | `32ea6f65` |
| the same, as it's read | `engines/slean-pack/src/grown.rs` `Kept::stayed_of` | `cbe12046` |
| the same, in an entry of the artifact cache | `ports/slean-lake/src/config/cache.rs` `write_entry` | `7b05fecc` |
| the same, as it's read there | `ports/slean-lake/src/config/cache.rs` `had_stayed` | `3ee46b93` |
| `pass`, once more behind a find; `Pass`, those before the last one | `ports/slean-lake/src/build/run.rs` `until_nothing_is_found` | `584da7d4` |
| `Pass.ms`: a pass isn't done with a module of which it has found an import | `ports/slean-lake/src/build/beyond.rs` `finds` | `ebacb5f2` |
| the same: nor with one whose note counts no more | `ports/slean-lake/src/build/beyond.rs` `Known::again` | `cf320bdc` |
-/

namespace StayedWrongly

variable {Mod Input Out : Type} [DecidableEq Mod] [DecidableEq Input]

/-- A module that's there. -/
structure At (Input Out : Type) where
  /-- The inputs that its trace names. -/
  named : Input
  /-- What its last run made. -/
  is : Out
  /-- Whether it stayed as it was since then. -/
  stayed : Bool
  /-- The last find that this run knew of, 0 for none. -/
  knew : Nat

structure State (Mod Input Out : Type) where
  /-- The modules that are there. -/
  there : Mod → Option (At Input Out)
  /-- Lake's artifact cache: a module by its inputs. -/
  cache : Mod → Input → Option (At Input Out)

/-- A build comes to a module. -/
structure Comes (Mod Input : Type) where
  m : Mod
  /-- The module's inputs. -/
  now : Input
  /-- The last find that the build knows of. -/
  knows : Nat
  /-- Whether slean would leave the module by what its last run asked, rightly or wrongly. -/
  leaves : Bool
  /-- Whether the build takes a module out of the artifact cache, if that has it. -/
  reads : Bool
  /-- Whether the cache gets an entry, in place of one that it has. -/
  writes : Bool

/-- Out of date by what was found since the module's last run. -/
def isOut (knows : Nat) (a : At Input Out) : Bool := knows != 0 && a.stayed && a.knew != knows

/-- What the module is then: it's up to date, it comes out of the cache, it stays as it was, or it's made. -/
def goes (run : Mod → Input → Out) (s : State Mod Input Out) (c : Comes Mod Input) : At Input Out :=
  let it := (s.there c.m).filter (!isOut c.knows ·)
  match it.filter (·.named = c.now) with
  | some a => a
  | none => match (s.cache c.m c.now).filter (c.reads && !isOut c.knows ·) with
    | some a => a
    | none => match it.filter (·.knew = c.knows && c.leaves) with
      | some a => { a with named := c.now, stayed := true }
      | none => ⟨c.now, run c.m c.now, false, c.knows⟩

def step (run : Mod → Input → Out) (s : State Mod Input Out) (c : Comes Mod Input) : State Mod Input Out :=
  let a := goes run s c
  { there := fun x => if x = c.m then some a else s.there x
    cache := fun x i => if x = c.m ∧ i = c.now ∧ c.writes then some a else s.cache x i }

/-! ## What's always so -/

/-- What's there is what a run made of what its trace names, but for what stayed: nothing is known of that. -/
structure Sound (run : Mod → Input → Out) (s : State Mod Input Out) : Prop where
  there : ∀ m a, s.there m = some a → a.stayed = false → a.is = run m a.named
  cache : ∀ m i a, s.cache m i = some a → a.named = i ∧ (a.stayed = false → a.is = run m i)

omit [DecidableEq Mod] in
theorem goes_sound {run : Mod → Input → Out} {s : State Mod Input Out} (sound : Sound run s) (c : Comes Mod Input) :
    (goes run s c).named = c.now ∧ ((goes run s c).stayed = false → (goes run s c).is = run c.m c.now) := by
  simp only [goes]
  split
  · next a is =>
    simp only [Option.filter_eq_some_iff, decide_eq_true_eq] at is
    obtain ⟨⟨there, _⟩, same⟩ := is
    exact ⟨same, same ▸ sound.there c.m a there⟩
  · split
    · next a is =>
      simp only [Option.filter_eq_some_iff] at is
      exact sound.cache c.m c.now a is.1
    · split
      · exact ⟨rfl, fun h => nomatch h⟩
      · exact ⟨rfl, fun _ => rfl⟩

theorem step_sound {run : Mod → Input → Out} {s : State Mod Input Out} (sound : Sound run s) (c : Comes Mod Input) : Sound run (step run s c) where
  there x a is stayed := by
    simp only [step] at is
    split at is
    · next h => cases is; rw [h, (goes_sound sound c).1]; exact (goes_sound sound c).2 stayed
    · exact sound.there x a is stayed
  cache x i a is := by
    simp only [step] at is
    split at is
    · next h => cases is; rw [h.1, h.2.1]; exact goes_sound sound c
    · exact sound.cache x i a is

/-! ## Behind a find -/

/-- No run that knew of the find `n` has made the module `m`. -/
structure Fresh (s : State Mod Input Out) (n : Nat) (m : Mod) : Prop where
  there : ∀ a, s.there m = some a → a.knew ≠ n
  cache : ∀ i a, s.cache m i = some a → a.knew ≠ n

omit [DecidableEq Mod] in
/-- A build that knows of another find than `n` leaves nothing that a run made which knew of `n`. -/
theorem goes_fresh {run : Mod → Input → Out} {s : State Mod Input Out} {n : Nat} {c : Comes Mod Input} (fresh : Fresh s n c.m) (other : c.knows ≠ n) : (goes run s c).knew ≠ n := by
  simp only [goes]
  split
  · next a is => simp only [Option.filter_eq_some_iff] at is; exact fresh.there a is.1.1
  · split
    · next a is => simp only [Option.filter_eq_some_iff] at is; exact fresh.cache c.now a is.1
    · split
      · next a is => simp only [Option.filter_eq_some_iff] at is; exact fresh.there a is.1.1
      · exact other

/-- Whatever a build does that knows of another find, or with another module, `m` is as it was in that. -/
theorem step_fresh {run : Mod → Input → Out} {s : State Mod Input Out} {n : Nat} {m : Mod} {c : Comes Mod Input} (fresh : Fresh s n m) (other : c.knows ≠ n ∨ c.m ≠ m) :
    Fresh (step run s c) n m where
  there a is := by
    simp only [step] at is
    split at is
    · next h => cases is; subst h; exact goes_fresh fresh (other.resolve_right (· rfl))
    · exact fresh.there a is
  cache i a is := by
    simp only [step] at is
    split at is
    · next h => cases is; obtain ⟨rfl, _⟩ := h; exact goes_fresh fresh (other.resolve_right (· rfl))
    · exact fresh.cache i a is

omit [DecidableEq Mod] in
/-- A build that knows of a find comes to a module: where no run that knew of it has made what's there, and what the artifact cache has of such runs hasn't stayed, it leaves none that has. -/
theorem goes_anew {run : Mod → Input → Out} {s : State Mod Input Out} {c : Comes Mod Input} (there : ∀ a, s.there c.m = some a → a.knew ≠ c.knows)
    (cache : ∀ i a, s.cache c.m i = some a → a.knew = c.knows → a.stayed = false) (is : c.knows ≠ 0) : (goes run s c).stayed = false := by
  have old {a : At Input Out} (knew : a.knew = c.knows → a.stayed = false) (believed : (!isOut c.knows a) = true) : a.stayed = false := by
    cases h : a.stayed with
    | false => rfl
    | true =>
      by_cases k : a.knew = c.knows
      · exact h.symm.trans (knew k)
      · simp [isOut, h, is, k] at believed
  simp only [goes]
  split
  · next a h => simp only [Option.filter_eq_some_iff] at h; exact old (fun k => absurd k (there a h.1.1)) h.1.2
  · split
    · next a h => simp only [Option.filter_eq_some_iff, Bool.and_eq_true] at h; exact old (cache c.now a h.1) h.2.2
    · split
      · next a h =>
        simp only [Option.filter_eq_some_iff, Bool.and_eq_true, decide_eq_true_eq] at h
        exact absurd h.2.1 (there a h.1.1)
      · rfl

omit [DecidableEq Mod] in
/-- The first build that knows of the find `n` and comes to a module leaves it as a run on its inputs makes it. -/
theorem goes_right {run : Mod → Input → Out} {s : State Mod Input Out} (sound : Sound run s) {c : Comes Mod Input} (fresh : Fresh s c.knows c.m) (is : c.knows ≠ 0) :
    (goes run s c).named = c.now ∧ (goes run s c).is = run c.m c.now :=
  ⟨(goes_sound sound c).1, (goes_sound sound c).2 (goes_anew fresh.there (fun i a h k => absurd k (fresh.cache i a h)) is)⟩

def steps (run : Mod → Input → Out) (s : State Mod Input Out) (cs : List (Comes Mod Input)) : State Mod Input Out := cs.foldl (step run) s

theorem steps_sound {run : Mod → Input → Out} {s : State Mod Input Out} (sound : Sound run s) (cs : List (Comes Mod Input)) : Sound run (steps run s cs) := by
  induction cs generalizing s with
  | nil => exact sound
  | cons c rest ih => exact ih (step_sound sound c)

/-- **Theorem.** The first build that knows of a find and comes to a module leaves it as a run on its inputs makes it, whatever other builds have done since the find: those that know of it, too, with
other modules, and those that don't with any. -/
theorem the_first_time {run : Mod → Input → Out} {s : State Mod Input Out} (sound : Sound run s) {c : Comes Mod Input} (fresh : Fresh s c.knows c.m) (is : c.knows ≠ 0)
    (others : List (Comes Mod Input)) (are : ∀ o ∈ others, o.knows ≠ c.knows ∨ o.m ≠ c.m) :
    (goes run (steps run s others) c).named = c.now ∧ (goes run (steps run s others) c).is = run c.m c.now := by
  refine goes_right (steps_sound sound others) ?_ is
  induction others generalizing s with
  | nil => exact fresh
  | cons o rest ih => exact ih (step_sound sound o) (step_fresh fresh (are o (List.mem_cons_self ..))) fun x h => are x (List.mem_cons_of_mem _ h)

/-! ## A whole build -/

/-- The modules `ms`, each behind those below it, once those of `done` are. -/
inductive InOrder (below : Mod → List Mod) : List Mod → List Mod → Prop
  | nil {done} : InOrder below done []
  | cons {done m ms} (new : m ∉ done) (are : ∀ x ∈ below m, x ∈ done) (rest : InOrder below (m :: done) ms) : InOrder below done (m :: ms)

/-- What the modules are that are there. -/
def State.outs (s : State Mod Input Out) (m : Mod) : Option Out := (s.there m).map (·.is)

/-- A build of the modules `ms` that knows of the find `knows`. `inputs`: what a module's are, by what the modules are that are there. -/
def pass (run : Mod → Input → Out) (inputs : (Mod → Option Out) → Mod → Input) (knows : Nat) (leaves reads writes : Mod → Bool) (s : State Mod Input Out) (ms : List Mod) : State Mod Input Out :=
  ms.foldl (fun s m => step run s ⟨m, inputs s.outs m, knows, leaves m, reads m, writes m⟩) s

/-- Nothing is there. -/
def nothing : State Mod Input Out := ⟨fun _ => none, fun _ _ => none⟩

/-- What a module is, and the inputs that its trace names. -/
def State.says (s : State Mod Input Out) (m : Mod) : Option (Input × Out) := (s.there m).map fun a => (a.named, a.is)

/-- What a build from nothing makes of the module `m`: its inputs, by what it makes of those below it, and what a run on these makes. -/
inductive FromNothing (run : Mod → Input → Out) (inputs : (Mod → Option Out) → Mod → Input) (below : Mod → List Mod) : Mod → Input × Out → Prop
  | of (m : Mod) (its : Mod → Option (Input × Out)) (there : ∀ x ∈ below m, its x ≠ none) (are : ∀ x ∈ below m, ∀ v, its x = some v → FromNothing run inputs below x v) :
      FromNothing run inputs below m (inputs (fun x => (its x).map (·.2)) m, run m (inputs (fun x => (its x).map (·.2)) m))

omit [DecidableEq Mod] [DecidableEq Input] in
/-- That's one thing, in whatever order it builds the modules, and whatever else. -/
theorem FromNothing.one {run : Mod → Input → Out} {inputs : (Mod → Option Out) → Mod → Input} {below : Mod → List Mod}
    (only : ∀ f g m, (∀ x ∈ below m, f x = g x) → inputs f m = inputs g m) {m : Mod} {v w : Input × Out}
    (a : FromNothing run inputs below m v) (b : FromNothing run inputs below m w) : v = w := by
  induction a generalizing w with
  | of m its there are ih =>
    cases b with
    | of _ others there' are' =>
      have same : inputs (fun x => (its x).map (·.2)) m = inputs (fun x => (others x).map (·.2)) m := only _ _ _ fun x h => by
        cases a : its x with
        | none => exact absurd a (there x h)
        | some v =>
          cases b : others x with
          | none => exact absurd b (there' x h)
          | some w => exact congrArg (fun v => some v.2) (ih x h v a (are' x h w b))
      rw [same]

/-- The module `m` is there as a build from nothing makes it, and hasn't stayed as it was. -/
def IsRight (run : Mod → Input → Out) (inputs : (Mod → Option Out) → Mod → Input) (below : Mod → List Mod) (s : State Mod Input Out) (m : Mod) : Prop :=
  ∃ a, s.there m = some a ∧ a.stayed = false ∧ FromNothing run inputs below m (a.named, a.is)

omit [DecidableEq Mod] [DecidableEq Input] in
/-- What a run makes of a module on what's there, if those below it are right. -/
theorem made_right {run : Mod → Input → Out} {inputs : (Mod → Option Out) → Mod → Input} {below : Mod → List Mod} {s : State Mod Input Out} {m : Mod}
    (are : ∀ x ∈ below m, IsRight run inputs below s x) : FromNothing run inputs below m (inputs s.outs m, run m (inputs s.outs m)) := by
  have outs : (fun x => (s.says x).map (·.2)) = s.outs := by
    funext x; simp [State.says, State.outs, Option.map_map, Function.comp_def]
  have it := FromNothing.of (run := run) (inputs := inputs) (below := below) m s.says
    (fun x h => by obtain ⟨a, there, _⟩ := are x h; simp [State.says, there])
    (fun x h v is => by obtain ⟨a, there, _, right⟩ := are x h; simp only [State.says, there, Option.map_some, Option.some.injEq] at is; exact is ▸ right)
  rwa [outs] at it

/-- A build comes to the modules `ms`, those of `done` being right. `whole` holds of all that's there, and of each module that isn't right already `yet`: by these none stays when the
build comes to it, and they hold afterwards, `yet` of each other module. Then `ms` are right, too, and of the rest it all holds still. -/
theorem pass_right {run : Mod → Input → Out} {inputs : (Mod → Option Out) → Mod → Input} {below : Mod → List Mod}
    (only : ∀ f g m, (∀ x ∈ below m, f x = g x) → inputs f m = inputs g m) {knows : Nat} (leaves reads writes : Mod → Bool)
    (whole : State Mod Input Out → Prop) (yet : State Mod Input Out → Mod → Prop) (sound : ∀ s, whole s → Sound run s)
    (anew : ∀ s c, whole s → yet s c.m → c.knows = knows → (goes run s c).stayed = false) (stays : ∀ s c, whole s → (goes run s c).stayed = false → whole (step run s c))
    (keeps : ∀ s c m, yet s m → c.m ≠ m → yet (step run s c) m)
    {done ms : List Mod} (order : InOrder below done ms) {s : State Mod Input Out} (is : whole s) (are : ∀ x ∈ done, IsRight run inputs below s x)
    (each : ∀ x, IsRight run inputs below s x ∨ yet s x) :
    let t := pass run inputs knows leaves reads writes s ms
    whole t ∧ (∀ x, x ∈ done ∨ x ∈ ms → IsRight run inputs below t x) ∧ ∀ x, IsRight run inputs below t x ∨ yet t x := by
  induction order generalizing s with
  | nil => exact ⟨is, fun x h => are x (h.resolve_right List.not_mem_nil), each⟩
  | @cons done m ms new its rest ih =>
    let c : Comes Mod Input := ⟨m, inputs s.outs m, knows, leaves m, reads m, writes m⟩
    have right : FromNothing run inputs below m (c.now, run m c.now) := made_right fun x h => are x (its x h)
    have named := goes_sound (sound s is) c
    have made : (goes run s c).stayed = false := by
      rcases each m with ⟨a, there, stayed, was⟩ | h
      · have same : a.named = inputs s.outs m := (Prod.mk.inj (was.one only right)).1
        simp [goes, there, isOut, stayed, same, c, Option.filter_some]
      · exact anew s c is h rfl
    have now : IsRight run inputs below (step run s c) m :=
      ⟨goes run s c, by simp [step, c], made, by rw [named.1, named.2 made]; exact right⟩
    have other {x : Mod} (h : x ≠ m) (was : IsRight run inputs below s x) : IsRight run inputs below (step run s c) x := by
      simpa [IsRight, step, c, h] using was
    have next := ih (stays s c is made)
      (fun x h => by
        by_cases it : x = m
        · exact it ▸ now
        · exact other it (are x ((List.mem_cons.mp h).resolve_left it)))
      (fun x => by
        by_cases it : x = m
        · exact .inl (it ▸ now)
        · exact (each x).imp (other it) fun h => keeps s c x h fun is => it is.symm)
    refine ⟨next.1, fun x h => next.2.1 x ?_, next.2.2⟩
    rcases h with h | h
    · exact .inl (List.mem_cons_of_mem _ h)
    · exact (List.mem_cons.mp h).elim (fun is => .inl (is ▸ List.mem_cons_self ..)) .inr

/-- One pass of a build: which modules would stay, come out of the artifact cache and go into it, by what's asked of each; the modules that it's done with, in that order; and those that it began to
make and wasn't done with. -/
structure Pass (Mod : Type) where
  leaves : Mod → Bool
  reads : Mod → Bool
  writes : Mod → Bool
  ms : List Mod
  gone : Mod → Bool

/-- What's there behind it: a module that it wasn't done with has no trace. -/
def Pass.goes (p : Pass Mod) (run : Mod → Input → Out) (inputs : (Mod → Option Out) → Mod → Input) (knows : Nat) (s : State Mod Input Out) : State Mod Input Out :=
  let t := pass run inputs knows p.leaves p.reads p.writes s p.ms
  { t with there := fun x => if p.gone x then none else t.there x }

/-- **Theorem.** A build that knows of a find of which none knew that made a module here goes through its modules, `passes` first, and then once more: it ends with each of them as a build from
nothing ends with it. (`inputs` and `below` of a module: by the imports that it has in the passes that are done with it.) -/
theorem however_often (run : Mod → Input → Out) (inputs : (Mod → Option Out) → Mod → Input) (below : Mod → List Mod)
    (only : ∀ f g m, (∀ x ∈ below m, f x = g x) → inputs f m = inputs g m) {s : State Mod Input Out} {n : Nat} (sound : Sound run s) (fresh : ∀ m, Fresh s n m) (is : n ≠ 0)
    (passes : List (Pass Mod)) (orders : ∀ p ∈ passes, InOrder below [] p.ms) (leaves reads writes : Mod → Bool) {ms : List Mod} (order : InOrder below [] ms) (m : Mod) (one : m ∈ ms) :
    (pass run inputs n leaves reads writes (passes.foldl (fun s p => p.goes run inputs n s) s) ms).says m = (pass run inputs 0 leaves reads writes nothing ms).says m := by
  let whole (s : State Mod Input Out) : Prop := Sound run s ∧ ∀ m i a, s.cache m i = some a → a.knew = n → a.stayed = false
  let yet (s : State Mod Input Out) (m : Mod) : Prop := ∀ a, s.there m = some a → a.knew ≠ n
  have goes_on {done ms : List Mod} (leaves reads writes : Mod → Bool) (order : InOrder below done ms) {s : State Mod Input Out} :=
    pass_right (run := run) only (knows := n) leaves reads writes whole yet (fun _ h => h.1)
      (fun s c h there same => by subst same; exact goes_anew there (h.2 c.m) is)
      (fun s c h stayed => ⟨step_sound h.1 c, fun x i a it knew => by
        simp only [step] at it
        split at it
        · cases it; exact stayed
        · exact h.2 x i a it knew⟩)
      (fun s c x h ne a it => h a (by simpa [step, ne.symm] using it)) order (s := s)
  have none_done (s : State Mod Input Out) : ∀ x ∈ ([] : List Mod), IsRight run inputs below s x := fun _ h => absurd h List.not_mem_nil
  have before (passes : List (Pass Mod)) (orders : ∀ p ∈ passes, InOrder below [] p.ms) (s : State Mod Input Out) (is : whole s)
      (each : ∀ x, IsRight run inputs below s x ∨ yet s x) :
      let t := passes.foldl (fun s p => p.goes run inputs n s) s
      whole t ∧ ∀ x, IsRight run inputs below t x ∨ yet t x := by
    induction passes generalizing s with
    | nil => exact ⟨is, each⟩
    | cons p rest ih =>
      have it := goes_on p.leaves p.reads p.writes (orders p (List.mem_cons_self ..)) is (none_done s) each
      refine ih (fun q h => orders q (List.mem_cons_of_mem _ h)) _ ⟨⟨fun x a there => ?_, it.1.1.cache⟩, it.1.2⟩ fun x => ?_
      · simp only [Pass.goes] at there
        split at there
        · exact nomatch there
        · exact it.1.1.there x a there
      · by_cases gone : p.gone x
        · exact .inr fun a there => by simp [Pass.goes, gone] at there
        · exact (it.2.2 x).imp (fun h => by simpa [IsRight, Pass.goes, gone] using h) fun h a there => h a (by simpa [Pass.goes, gone] using there)
  have last := before passes orders s ⟨sound, fun x i a h knew => absurd knew ((fresh x).cache i a h)⟩ fun x => .inr (fresh x).there
  obtain ⟨a, there, _, right⟩ := (goes_on leaves reads writes order last.1 (none_done _) last.2).2.1 m (.inr one)
  -- (and the build from nothing, of each of whose modules nothing is there)
  have begins : Sound run (nothing : State Mod Input Out) := ⟨fun _ _ h => by simp [nothing] at h, fun _ _ _ h => by simp [nothing] at h⟩
  obtain ⟨b, there', _, right'⟩ := (pass_right (run := run) only (knows := 0) leaves reads writes (Sound run) (fun s m => s.there m = none ∧ ∀ i, s.cache m i = none) (fun _ h => h)
    (fun s c _ h _ => by simp [goes, h.1, h.2]) (fun s c h _ => step_sound h c)
    (fun s c m h ne => ⟨by simpa [step, ne.symm] using h.1, fun i => by simpa [step, ne.symm] using h.2 i⟩)
    order begins (none_done _) (fun _ => .inr ⟨rfl, fun _ => rfl⟩)).2.1 m (.inr one)
  simp only [State.says, there, there', Option.map_some, Option.some.injEq]
  exact right.one only right'

/-- **Theorem.** The same where it goes through them once. -/
theorem as_from_nothing (run : Mod → Input → Out) (inputs : (Mod → Option Out) → Mod → Input) (below : Mod → List Mod)
    (only : ∀ f g m, (∀ x ∈ below m, f x = g x) → inputs f m = inputs g m) (leaves reads writes : Mod → Bool) {s : State Mod Input Out} {n : Nat} (sound : Sound run s)
    (fresh : ∀ m, Fresh s n m) (is : n ≠ 0) {ms : List Mod} (order : InOrder below [] ms) (m : Mod) (one : m ∈ ms) :
    (pass run inputs n leaves reads writes s ms).says m = (pass run inputs 0 leaves reads writes nothing ms).says m :=
  however_often run inputs below only sound fresh is [] (fun _ h => absurd h List.not_mem_nil) leaves reads writes order m one

/-- **Theorem.** The same behind everything that builds have ever done, whatever they left, rightly or wrongly, as long as none of them knew of the find. -/
theorem whatever_was_done (run : Mod → Input → Out) (inputs : (Mod → Option Out) → Mod → Input) (below : Mod → List Mod)
    (only : ∀ f g m, (∀ x ∈ below m, f x = g x) → inputs f m = inputs g m) (leaves reads writes : Mod → Bool) (all : List (Comes Mod Input)) {n : Nat} (is : n ≠ 0)
    (none_knew : ∀ c ∈ all, c.knows ≠ n) {ms : List Mod} (order : InOrder below [] ms) (m : Mod) (one : m ∈ ms) :
    (pass run inputs n leaves reads writes (steps run nothing all) ms).says m = (pass run inputs 0 leaves reads writes nothing ms).says m := by
  have begins : Sound run (nothing : State Mod Input Out) := ⟨fun _ _ h => by simp [nothing] at h, fun _ _ _ h => by simp [nothing] at h⟩
  have go (all : List (Comes Mod Input)) (none_knew : ∀ c ∈ all, c.knows ≠ n) (s : State Mod Input Out) (fresh : ∀ m, Fresh s n m) (m : Mod) : Fresh (steps run s all) n m := by
    induction all generalizing s with
    | nil => exact fresh m
    | cons c rest ih => exact ih (fun x h => none_knew x (List.mem_cons_of_mem _ h)) _ fun m => step_fresh (fresh m) (.inl (none_knew c (List.mem_cons_self ..)))
  have fresh : ∀ m, Fresh (nothing : State Mod Input Out) n m := fun m => ⟨fun _ h => by simp [nothing] at h, fun _ _ h => by simp [nothing] at h⟩
  exact as_from_nothing run inputs below only leaves reads writes (steps_sound begins all) (go all none_knew nothing fresh) is order m one

/-! ## Controls -/

/-- A module that a run made of 1, and that stayed as it was, wrongly, when its input was 2. The run knew of the find 5. -/
def wrong (stayed : Bool) : At Nat Nat := ⟨2, 1, stayed, 5⟩

/-- With the same number once more it stays wrong. -/
example : (goes (fun _ i => i) ⟨fun _ => some (wrong true), fun _ _ => none⟩ ⟨(), 2, 5, false, true, false⟩).is ≠ 2 := by decide

/-- With another one it's made again. -/
example : (goes (fun _ i => i) ⟨fun _ => some (wrong true), fun _ _ => none⟩ ⟨(), 2, 6, false, true, false⟩).is = 2 := by decide

/-- One that doesn't say that it stayed isn't. -/
example : (goes (fun _ i => i) ⟨fun _ => some (wrong false), fun _ _ => none⟩ ⟨(), 2, 6, false, true, false⟩).is ≠ 2 := by decide

/-- Nor is one whose entry in the artifact cache doesn't say it. -/
example : (goes (fun _ i => i) ⟨fun _ => none, fun _ _ => some (wrong false)⟩ ⟨(), 2, 6, false, true, false⟩).is ≠ 2 := by decide

/-- A module that the pass before was done with knew of the find. Had it other inputs now, it could stay as it was: so a pass isn't done with one of which it has found an import. -/
example : (goes (fun _ i => i) ⟨fun _ => some ⟨1, 1, false, 5⟩, fun _ _ => none⟩ ⟨(), 2, 5, true, true, false⟩).is ≠ 2 := by decide

/-- Without a trace it's made. -/
example : (goes (fun _ i => i) ⟨fun _ => none, fun _ _ => none⟩ ⟨(), 2, 5, true, true, false⟩).is = 2 := by decide

#print axioms the_first_time
#print axioms however_often
#print axioms as_from_nothing
#print axioms whatever_was_done

end StayedWrongly
