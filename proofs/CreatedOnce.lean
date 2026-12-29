/-!
# A job is made once, whoever asks for it at the same moment (`ports/slean-lake/src/build/creating.rs`, spec 031 FR103)

Several of a build's modules ask for one job at the same moment. The first one makes it, the others wait until it has ended and find what it stored. Who asks looks first where the jobs are;
then it takes the key, if nobody has it; then it looks once more, since somebody may have stored the job and given the key back in between. And only then it makes the job, stores it, and
gives the key back. The keys lie in a table in shares (proofs/TableInShares.lean): taking one is a step of its own, but nothing holds between two of them, nor between a key and the
place where the jobs are.

What has to hold, for any number of threads, and whatever each of them does between two steps of another one:

* `stored_once`: **while everybody who finds the key taken waits, the job of a key is stored at most once,** however many ask for it.
* `gets_what_is_stored`: whoever gets one gets the one that's there, and none is ever another one afterwards.
* `nobody_is_left`: who waits, waits for somebody who's at work on it: the key is taken as long as somebody makes it, and by nobody otherwise.

Not here: who would wait for itself makes the job a second time, as Lake does (`needs`; `no_caller_waits_for_itself` in tests/creating.rs); then the one of these that's stored last is
the store's, and no answer depends on which, since both are one function of the same modules. And that a key is given back also where the making panics is `Done`'s `Drop`.

| here | in the code | as read |
|---|---|---|
| `Step`, `At` | `ports/slean-lake/src/build/creating.rs` `Creating::find_or_create` | `baaef992` |
| `At.waits`, `Step.wakes` | `ports/slean-lake/src/build/creating.rs` `Pending::wait` | `d6c97b76` |
| `World.job`: looked for | `ports/slean-lake/src/build/fetch.rs` `job_in` | `a7d35ef0` |
| the same: stored | `ports/slean-lake/src/build/fetch.rs` `put_job` | `afb9df02` |
-/

namespace CreatedOnce

variable {Job : Type}

/-- Where a thread is that asks for the job. -/
inductive At (Job : Type) where
  | looks
  /-- It found none, and goes to take the key. -/
  | takes
  /-- The key is its own, and it looks once more. -/
  | looksAgain
  | makes
  /-- It has stored the job, and goes to give the key back. -/
  | gives (j : Job)
  /-- Another one has the key. -/
  | waits
  | got (j : Job)

/-- What there is of one key: the job, once somebody stored it; who has the key; how often a job was stored; and where each thread is. -/
structure World (Job : Type) where
  job : Option Job
  key : Option Nat
  stored : Nat
  at_ : Nat → At Job

def World.goes (w : World Job) (t : Nat) (a : At Job) : World Job :=
  { w with at_ := fun u => if u = t then a else w.at_ u }

/-- One step of one thread. -/
inductive Step : World Job → World Job → Prop
  | finds {w : World Job} {t j} : w.at_ t = .looks → w.job = some j → Step w (w.goes t (.got j))
  | none {w : World Job} {t} : w.at_ t = .looks → w.job = none → Step w (w.goes t .takes)
  | takes {w : World Job} {t} : w.at_ t = .takes → w.key = none → Step w ({ w with key := some t }.goes t .looksAgain)
  | isTaken {w : World Job} {t u} : w.at_ t = .takes → w.key = some u → Step w (w.goes t .waits)
  /-- It was stored since: the key goes back. -/
  | findsNow {w : World Job} {t j} : w.at_ t = .looksAgain → w.job = some j → Step w ({ w with key := none }.goes t (.got j))
  | isToMake {w : World Job} {t} : w.at_ t = .looksAgain → w.job = none → Step w (w.goes t .makes)
  | stores {w : World Job} {t} (j : Job) : w.at_ t = .makes → Step w ({ w with job := some j, stored := w.stored + 1 }.goes t (.gives j))
  /-- The making failed, or it panicked: nothing is stored, and the key goes back. -/
  | fails {w : World Job} {t} : w.at_ t = .makes → Step w ({ w with key := none }.goes t .looks)
  | gives {w : World Job} {t j} : w.at_ t = .gives j → Step w ({ w with key := none }.goes t (.got j))
  /-- The one that it waited for has given the key back (or another one took it meanwhile: then it's looked for again, too). -/
  | wakes {w : World Job} {t} : w.at_ t = .waits → Step w (w.goes t .looks)

inductive Steps : World Job → World Job → Prop
  | refl {w} : Steps w w
  | step {w w' w''} : Steps w w' → Step w' w'' → Steps w w''

def World.begin : World Job := ⟨none, none, 0, fun _ => .looks⟩

/-- Whether a thread that's there has the key. -/
def At.has : At Job → Prop
  | .looksAgain | .makes | .gives _ => True
  | _ => False

/-- What holds at every moment. -/
structure Right (w : World Job) : Prop where
  /-- Who's between taking the key and giving it back has it, and nobody else; and it's taken by somebody who's there. -/
  has : ∀ t, (w.at_ t).has ↔ w.key = some t
  /-- Who makes it knows that there's none. -/
  makes : ∀ t, w.at_ t = .makes → w.job = none
  gives : ∀ t j, w.at_ t = .gives j → w.job = some j
  got : ∀ t j, w.at_ t = .got j → w.job = some j
  once : w.stored = if w.job.isSome then 1 else 0

theorem begin_right : Right (World.begin : World Job) := by
  constructor <;> simp [World.begin, At.has]

theorem step_right {w w' : World Job} (r : Right w) (s : Step w w') : Right w' := by
  have alone : ∀ {t u}, (w.at_ t).has → (w.at_ u).has → u = t := by
    intro t u ht hu
    have := (r.has t).1 ht; have := (r.has u).1 hu; simp_all
  cases s with
  | @finds t j a h | @none t a h | @isTaken t _ a h | @wakes t a | @isToMake t a h =>
    refine ⟨fun u => ?_, fun u => ?_, fun u j => ?_, fun u j => ?_, r.once⟩ <;> simp only [World.goes] <;> split
    all_goals first
      | (subst_vars; have := r.has u; simp_all [At.has]; done)
      | exact r.has u
      | exact r.makes u
      | exact r.gives u j
      | exact r.got u j
      | (subst_vars; simp_all)
  | @takes t a h =>
    refine ⟨fun u => ?_, fun u => ?_, fun u j => ?_, fun u j => ?_, r.once⟩ <;> simp only [World.goes] <;> split
    · simp_all [At.has]
    · have := r.has u; simp_all; exact fun e => by simp_all
    all_goals first
      | exact r.makes u
      | exact r.gives u j
      | exact r.got u j
      | (subst_vars; simp_all)
  | @findsNow t j a h =>
    have ht : (w.at_ t).has := by simp [a, At.has]
    refine ⟨fun u => ?_, fun u => ?_, fun u j => ?_, fun u j => ?_, r.once⟩ <;> simp only [World.goes] <;> split
    · simp [At.has]
    · have := fun hu => alone (u := u) ht hu; simp_all
    all_goals first
      | exact r.makes u
      | exact r.gives u j
      | exact r.got u j
      | (subst_vars; simp_all)
  | @fails t a =>
    have ht : (w.at_ t).has := by simp [a, At.has]
    refine ⟨fun u => ?_, fun u => ?_, fun u j => ?_, fun u j => ?_, r.once⟩ <;> simp only [World.goes] <;> split
    · simp [At.has]
    · have := fun hu => alone (u := u) ht hu; simp_all
    all_goals first
      | exact r.makes u
      | exact r.gives u j
      | exact r.got u j
      | (subst_vars; simp_all)
  | @gives t j a =>
    have ht : (w.at_ t).has := by simp [a, At.has]
    refine ⟨fun u => ?_, fun u => ?_, fun u j => ?_, fun u j => ?_, r.once⟩ <;> simp only [World.goes] <;> split
    · simp [At.has]
    · have := fun hu => alone (u := u) ht hu; simp_all
    all_goals first
      | exact r.makes u
      | exact r.gives u j
      | exact r.got u j
      | (subst_vars; have := r.gives _ _ a; simp_all)
  | @stores t j a =>
    have ht : (w.at_ t).has := by simp [a, At.has]
    have none := r.makes t a
    have once : w.stored = 0 := by simpa [none] using r.once
    refine ⟨fun u => ?_, fun u h => ?_, fun u j' h => ?_, fun u j' h => ?_, by simp [World.goes, once]⟩ <;> simp only [World.goes] at * <;> split at *
    · subst_vars; have := (r.has _).1 ht; simp_all [At.has]
    · exact r.has u
    · cases h
    · next c => exact absurd (alone ht (by simp [h, At.has])) c
    · cases h; rfl
    · next c => exact absurd (alone ht (by simp [h, At.has])) c
    · cases h
    · have := r.got u j' h; simp_all

theorem steps_right {w w' : World Job} (r : Right w) (s : Steps w w') : Right w' := by
  induction s with
  | refl => exact r
  | step _ s ih => exact step_right ih s

/-- **However many ask for a key's job at the same moment, it's stored at most once.** -/
theorem stored_once {w : World Job} (s : Steps .begin w) : w.stored ≤ 1 := by
  rw [(steps_right begin_right s).once]; split <;> omega

/-- **Whoever got a job got the one that's there,** and so have all others who got one. -/
theorem gets_what_is_stored {w : World Job} (s : Steps .begin w) {t j} (h : w.at_ t = .got j) : w.job = some j :=
  (steps_right begin_right s).got t j h

/-- A job that's there is never another one afterwards. -/
theorem stays {w w' : World Job} (s : Steps .begin w) (s' : Steps w w') {j} (h : w.job = some j) : w'.job = some j := by
  have r := steps_right begin_right s
  clear s
  induction s' with
  | refl => exact h
  | @step a b s₁ s₂ ih =>
    have r' := steps_right r s₁
    cases s₂ with
    | @stores t j' at_ => have := r'.makes t at_; simp_all
    | _ => exact ih

/-- **Who waits, waits for somebody who has the key and is at work:** if the key is taken, whoever has it has a step to do that isn't waiting. -/
theorem nobody_is_left {w : World Job} (s : Steps .begin w) {t} (h : w.key = some t) : w.at_ t = .looksAgain ∨ w.at_ t = .makes ∨ ∃ j, w.at_ t = .gives j := by
  have := ((steps_right begin_right s).has t).2 h
  cases e : w.at_ t <;> simp_all [At.has]

/-! ## A control: without the second look, two threads store one each -/

/-- As `none`, `takes` and `stores`, where who has taken the key makes the job at once. -/
inductive Hasty : World Job → World Job → Prop
  | step {w w' : World Job} : Step w w' → Hasty w w'
  | makes {w : World Job} {t} : w.at_ t = .looksAgain → Hasty w (w.goes t .makes)

inductive Hastys : World Job → World Job → Prop
  | refl {w} : Hastys w w
  | step {w w' w''} : Hastys w w' → Hasty w' w'' → Hastys w w''

theorem two_are_stored : ∃ w : World Bool, Hastys .begin w ∧ w.stored = 2 := by
  refine ⟨_, ((((((((Hastys.refl (w := .begin)).step (.step (.none (t := 0) rfl rfl))).step (.step (.none (t := 1) rfl rfl))).step (.step (.takes (t := 0) rfl rfl))).step
    (.makes (t := 0) rfl)).step (.step (.stores (t := 0) true rfl))).step (.step (.gives (t := 0) (j := true) rfl))).step (.step (.takes (t := 1) rfl rfl))).step
    (.makes (t := 1) rfl) |>.step (.step (.stores (t := 1) false rfl)), rfl⟩

#print axioms stored_once
#print axioms gets_what_is_stored
#print axioms stays
#print axioms nobody_is_left
#print axioms two_are_stored

end CreatedOnce
