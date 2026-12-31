/-!
# Each file has one answer, by what was there since it came, and none waits for good (`slean check --stream`, spec 033 FR2, FR15, DEC-6)

`slean check` has the files itself, those of a list from the start and those of a stream as they come, and says which process checks which one (`Queue`). Files that import the same are given to one
worker, which has that import. A file that can't share a process, or leaves it, has one of its own.

A stream's worker is kept for files that come later, and meanwhile a module can be built anew. So the answer to a file that came after its worker had imported counts only once the worker was asked,
after that file had come, whether an import made now would read the same, and says yes. The file is checked beside the question, and if the answer is no what was found goes for nothing: another
worker checks it, which imports what's there now.

**What is to be shown,** for any files, any workers, and whatever happens to them in whatever order:

* `answers_are_of_the_file_s_time`: an answer that counts is by an import that read what was on the disk at some time after its file had come, and before the answer: what `lean` can find that's started
  as the file comes;
* `each_has_one_answer`: no file has two, and none has one that hasn't come;
* `nothing_stands_still`: as long as a file has no answer the command can give it to a process, or a process that has it has something to do or to say;
* `it_ends`: once no file comes any more only so much can happen as there's to do. So with the one before it each file has its answer at the end.

The controls: without one of the two rules an answer counts that's by an import from before its file came (`bug_an_old_answer_counts`, `bug_an_old_yes_counts`).

What a file finds in a process that it shares is `CheckedBesideOthers.lean`'s.

**Taken as given:**
* An import reads what's on the disk at one time. One that's made while files change can read some from before and some from after, here as in `lean`; the question asks for each file, so its answer is
  no then.
* An import that would read the same gives the same: what a program of an import's reads at the import itself, a file or the clock, it reads once for all files of that worker.
* A process that's started, asked or told to end comes to that at some time, or ends: whatever holds it up. One that's by itself always has an answer, also one that crashes, which is run once more
  (`alone`); the last one is meant here.
* That the command has a place and the memory for a file isn't said: where it has neither, somebody is at work, or a worker is told to end that's only kept. `every_file_has_one_answer`, a test beside
  the code, looks for that in 600 runs by chance.

| here | in the code | as read |
|---|---|---|
| `Event.comes` | `engines/slean-driver/src/check_queue.rs` `Queue::comes` | `1c2f5ae3` |
| `Queue.goesTo` | `engines/slean-driver/src/check_queue.rs` `Queue::waits` | `2b8ccae4` |
| `Event.noMore` | `engines/slean-driver/src/check_queue.rs` `Queue::no_more_come` | `a90fa189` |
| `Event.starts`; `goesAlone`, where it would be the worker's only one | `engines/slean-driver/src/check_queue.rs` `Queue::starts` | `80ee2dd3` |
| `Event.gives` | `engines/slean-driver/src/check_queue.rs` `Queue::gives` | `da866f0e` |
| `Event.goesAlone` | `engines/slean-driver/src/check_queue.rs` `Queue::goes_alone` | `92bd3d8f` |
| `Event.asks`, and which of all these is next | `engines/slean-driver/src/check_queue.rs` `Queue::next` | `5445b7ad` |
| `Event.tells` | `engines/slean-driver/src/check_queue.rs` `Queue::ends` | `cf12d6e0` |
| `Event.imported` | `engines/slean-driver/src/check_queue.rs` `Queue::imported` | `964316ef` |
| `Event.begins` | `engines/slean-driver/src/check_queue.rs` `Queue::begins` | `4dbe158d` |
| `Event.checks` | `engines/slean-driver/src/check_queue.rs` `Queue::is_checked` | `09d71331` |
| `Event.leaves` | `engines/slean-driver/src/check_queue.rs` `Queue::leaves` | `c5c62a8a` |
| `Event.retires`, `Queue.noMoreFor` | `engines/slean-driver/src/check_queue.rs` `Queue::takes_no_more` | `fa524c39` |
| `Event.stillSo` | `engines/slean-driver/src/check_queue.rs` `Queue::is_still_so` | `f107c0cd` |
| `Event.stale` | `engines/slean-driver/src/check_queue.rs` `Queue::is_stale` | `c39e150b` |
| `Event.ended` | `engines/slean-driver/src/check_queue.rs` `Queue::ended` | `aef370e1` |
| `Event.wasAlone` | `engines/slean-driver/src/check_queue.rs` `Queue::was_alone` | `52be3582` |
| who tells the queue of each event, and whose answer goes out | `engines/slean-driver/src/check.rs` `Command::hears` | `060c32ca` |
| what's done of what's next | `engines/slean-driver/src/check.rs` `Command::does` | `fe3acb03` |
| a worker begins with each file that it's given, and answers what it's asked | `engines/slean-driver/src/check.rs` `does_as_told` | `1f7476a2` |
| `Event.looks` | `engines/slean-driver/src/check.rs` `Work::is_as_on_the_disk` | `4e52f38f` |
| `disk`: what an import would read | `ports/slean-lean/src/env/module_data.rs` `reads_the_same` | `33e22c6c` |
| the same: whether it's what this one has read | `ports/slean-lean/src/elab/import.rs` `has_read` | `f3f6d382` |
-/

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace CheckedAsTheyCome

/-- `f`, but `v` at `a`. -/
def upd {K X : Type} [DecidableEq K] (f : K → X) (a : K) (v : X) : K → X := fun x => if x = a then v else f x

/-! ## The files and the workers -/


/-- Where a file is that has come. -/
inductive Place where
  /-- It waits for a worker with its header, or for a process of its own. -/
  | waits
  | waitsAlone
  | alone
  /-- The worker is at work on it, and has begun with it or not. -/
  | at (w : Nat) (begun : Bool)
  /-- The worker has checked it, and its answer doesn't count yet. -/
  | checked (w : Nat)
  | answered
  deriving DecidableEq

/-- The worker has it. -/
def Place.with (w : Nat) : Place → Bool
  | .at w' _ => w' = w
  | .checked w' => w' = w
  | _ => false

/-- The command's files and workers. `D`: what an import reads, all of it. -/
structure Queue (D : Type) where
  now : Nat := 0
  isOpen : Bool := true
  /-- The files that have come, when each did, and what it imports; `none` where it can't share a process. -/
  files : List Nat := []
  came : Nat → Nat := fun _ => 0
  header : Nat → Option Nat := fun _ => none
  place : Nat → Place := fun _ => .waits
  /-- The headers that leave what files can't share, and which worker takes the files of the others. -/
  apart : Nat → Bool := fun _ => false
  takes : Nat → Option Nat := fun _ => none
  /-- The workers that are there, their headers, and how many have started: they have their numbers in that order. -/
  there : List Nat := []
  of : Nat → Nat := fun _ => 0
  started : Nat := 0
  /-- What each has imported, until when that was known to be what's on the disk, when it was asked whether it still is, and what it has seen since. -/
  has : Nat → Option D := fun _ => none
  soAt : Nat → Nat := fun _ => 0
  asked : Nat → Option Nat := fun _ => none
  saw : Nat → Option Bool := fun _ => none
  /-- Whether it has begun with a file, has said that its import isn't what's on the disk, was told to end. -/
  begun : Nat → Bool := fun _ => false
  old : Nat → Bool := fun _ => false
  ends : Nat → Bool := fun _ => false
  /-- What a file's own process has imported. -/
  hasAlone : Nat → Option D := fun _ => none
  /-- The answers that count, each with the import that it's by (none: its process has ended before that). -/
  answers : List (Nat × Option D) := []

/-- What the command does, and what it hears. -/
inductive Event where
  | comes (f : Nat) (header : Option Nat)
  /-- No file comes any more; of those that wait these have a process of their own then. -/
  | noMore (these : Nat → Bool)
  | starts (f : Nat)
  | gives (w f : Nat)
  | goesAlone (f : Nat)
  | asks (w : Nat)
  | tells (w : Nat)
  | imported (w : Nat)
  | begins (w f : Nat)
  | checks (w f : Nat)
  | leaves (w f : Nat)
  /-- Something stays behind in the worker: it gets no more files. -/
  | retires (w : Nat)
  /-- The worker looks whether an import would read the same, some time after it was asked; and later still the command hears that it would, or that it wouldn't. -/
  | looks (w : Nat)
  | stillSo (w : Nat)
  | stale (w : Nat)
  /-- The worker is gone, whyever. -/
  | ended (w : Nat)
  | importedAlone (f : Nat)
  | wasAlone (f : Nat)

variable {D : Type} [DecidableEq D]

/-- The command waits for nothing of the worker. -/
def Queue.idle (s : Queue D) (w : Nat) : Bool := s.files.all fun f => !(s.place f).with w
/-- The file came after the worker's import was last known to be what's on the disk. -/
def Queue.late (s : Queue D) (w f : Nat) : Bool := s.soAt w < s.came f
/-- Where a file goes that needs a process. -/
def Queue.goesTo (s : Queue D) (header : Option Nat) : Place := if header.any (!s.apart ·) then .waits else .waitsAlone
def Queue.takerOf (s : Queue D) (f : Nat) : Option Nat := (s.header f).bind s.takes

/-- When each can happen. -/
def Queue.can (s : Queue D) : Event → Prop
  | .comes f _ => f ∉ s.files ∧ s.isOpen
  | .noMore _ => s.isOpen
  | .starts f => f ∈ s.files ∧ s.place f = .waits ∧ s.takerOf f = none ∧ (s.header f).isSome
  | .gives w f => f ∈ s.files ∧ s.place f = .waits ∧ s.takerOf f = some w
  | .goesAlone f => f ∈ s.files ∧ (s.place f = .waitsAlone ∨ s.place f = .waits)
  | .asks w => w ∈ s.there ∧ (s.has w).isSome ∧ s.asked w = none ∧ ∃ f ∈ s.files, (s.place f).with w ∧ s.late w f
  | .tells w => w ∈ s.there ∧ s.ends w = false ∧ s.idle w
  | .imported w => w ∈ s.there ∧ s.has w = none
  | .begins w f => f ∈ s.files ∧ s.place f = .at w false ∧ (s.has w).isSome
  | .checks w f => f ∈ s.files ∧ s.place f = .at w true
  | .leaves w f => f ∈ s.files ∧ ∃ b, s.place f = .at w b
  | .retires w => w ∈ s.there ∧ s.takes (s.of w) = some w
  | .looks w => (s.asked w).isSome ∧ s.saw w = none
  | .stillSo w => (s.asked w).isSome ∧ s.saw w = some true
  | .stale w => (s.asked w).isSome ∧ s.saw w = some false
  | .ended w => w ∈ s.there
  | .importedAlone f => f ∈ s.files ∧ s.place f = .alone ∧ s.hasAlone f = none
  | .wasAlone f => f ∈ s.files ∧ s.place f = .alone

/-- What the code keeps to besides, each left out by a control below. -/
structure Keeps where
  /-- The answer to a late file waits for the worker's. -/
  waits : Bool := true
  /-- A yes counts for those files alone that had come by the question. -/
  byTheQuestion : Bool := true

/-- The worker takes no more files. -/
def Queue.noMoreFor (s : Queue D) (w : Nat) : Nat → Option Nat := fun h => if s.takes h = some w then none else s.takes h

/-- What becomes of it. `disk t`: what an import reads that's made at the time `t`. -/
def Queue.act (r : Keeps) (disk : Nat → D) (s : Queue D) (e : Event) : Queue D :=
  let q := { s with now := s.now + 1 }
  match e with
  | .comes f header => { q with files := f :: s.files, came := upd s.came f s.now, header := upd s.header f header, place := upd s.place f (s.goesTo header), hasAlone := upd s.hasAlone f none }
  | .noMore these => { q with isOpen := false, place := fun f => if s.place f = .waits ∧ these f then .waitsAlone else s.place f }
  | .starts f =>
    let w := s.started
    let h := (s.header f).getD 0
    { q with started := w + 1, there := w :: s.there, of := upd s.of w h, takes := upd s.takes h (some w), soAt := upd s.soAt w s.now, has := upd s.has w none
             asked := upd s.asked w none, begun := upd s.begun w false, old := upd s.old w false, ends := upd s.ends w false, place := upd s.place f (.at w false) }
  | .gives w f => { q with place := upd s.place f (.at w false) }
  | .goesAlone f => { q with place := upd s.place f .alone }
  | .asks w => { q with asked := upd s.asked w (some s.now), saw := upd s.saw w none }
  | .tells w => { q with ends := upd s.ends w true, takes := s.noMoreFor w }
  | .imported w => { q with has := upd s.has w (some (disk s.now)) }
  | .begins w f => { q with place := upd s.place f (.at w true), begun := upd s.begun w true }
  | .checks w f =>
    if s.late w f ∧ r.waits then { q with place := upd s.place f (.checked w) }
    else { q with place := upd s.place f .answered, answers := (f, s.has w) :: s.answers }
  | .leaves _ f => { q with place := upd s.place f .waitsAlone }
  | .retires w => { q with takes := s.noMoreFor w }
  | .looks w => { q with saw := upd s.saw w (some (s.has w = some (disk s.now))) }
  | .stillSo w =>
    let so := if r.byTheQuestion then (s.asked w).getD 0 else s.now
    let counts f := s.place f = .checked w ∧ s.came f ≤ so
    { q with asked := upd s.asked w none, soAt := upd s.soAt w so, place := fun f => if counts f then .answered else s.place f
             answers := (s.files.filter (counts ·)).map (·, s.has w) ++ s.answers }
  | .stale w =>
    { q with asked := upd s.asked w none, old := upd s.old w true, begun := upd s.begun w true, takes := s.noMoreFor w
             place := fun f => if (s.place f).with w ∧ s.late w f then s.goesTo (s.header f) else s.place f }
  | .ended w =>
    -- (it had files and has begun with none: its header leaves what they can't share)
    let isApart := !s.begun w && !s.idle w
    let apart := if isApart then upd s.apart (s.of w) true else s.apart
    { q with there := s.there.filter (· ≠ w), asked := upd s.asked w none, apart := apart
             takes := fun h => if h = s.of w ∧ isApart then none else s.noMoreFor w h
             place := fun f =>
               if s.place f = .at w false ∧ !isApart then s.goesTo (s.header f)
               else if (s.place f).with w ∨ s.place f = .waits ∧ s.header f = some (s.of w) ∧ isApart then .waitsAlone else s.place f }
  | .importedAlone f => { q with hasAlone := upd s.hasAlone f (some (disk s.now)) }
  | .wasAlone f => { q with place := upd s.place f .answered, answers := (f, s.hasAlone f) :: s.answers }

/-- What the command and its processes can come to, whatever these do. -/
inductive Reached (r : Keeps) (disk : Nat → D) : Queue D → Prop where
  | begins : Reached r disk {}
  | goes_on {s : Queue D} (e : Event) (h : Reached r disk s) (can : s.can e) : Reached r disk (s.act r disk e)

/-- What holds at any time. -/
structure Holds (disk : Nat → D) (s : Queue D) : Prop where
  once : s.files.Nodup
  came : ∀ f ∈ s.files, s.came f < s.now
  right : ∀ a ∈ s.answers, ∀ d, a.2 = some d → ∃ t, s.came a.1 ≤ t ∧ t < s.now ∧ disk t = d
  one : (s.answers.map (·.1)).Nodup
  has_one : ∀ f, f ∈ s.answers.map (·.1) ↔ f ∈ s.files ∧ s.place f = .answered
  has : ∀ w d, s.has w = some d → ∃ t, s.soAt w ≤ t ∧ t < s.now ∧ disk t = d
  soAt : ∀ w, s.soAt w ≤ s.now
  asked : ∀ w t, s.asked w = some t → t < s.now ∧ w ∈ s.there ∧ s.old w = false ∧ ∃ f ∈ s.files, s.soAt w < s.came f ∧ s.came f ≤ t
  saw : ∀ w t, s.asked w = some t → s.saw w = some true → ∃ t', t ≤ t' ∧ t' < s.now ∧ s.has w = some (disk t')
  there : ∀ f ∈ s.files, ∀ w, (s.place f).with w → w ∈ s.there
  begun : ∀ f ∈ s.files, ∀ w, s.place f = .at w true → (s.has w).isSome
  checked : ∀ f ∈ s.files, ∀ w, s.place f = .checked w → (s.has w).isSome ∧ s.late w f
  alone : ∀ f ∈ s.files, ∀ d, s.hasAlone f = some d → ∃ t, s.came f ≤ t ∧ t < s.now ∧ disk t = d
  workers : s.there.Nodup ∧ ∀ w ∈ s.there, w < s.started
  takes : ∀ h w, s.takes h = some w → w ∈ s.there ∧ s.of w = h ∧ s.old w = false
  old : ∀ w ∈ s.there, s.old w → ∀ f ∈ s.files, (s.place f).with w → s.late w f = false
  waits : ∀ f ∈ s.files, s.place f = .waits → (s.header f).isSome

/-! ## What holds at any time -/

open Queue

attribute [local grind] upd Place.with Queue.late Queue.idle Queue.takerOf Queue.noMoreFor
attribute [local grind cases] Place

@[local grind =] theorem goesTo_waits (s : Queue D) (h : Option Nat) : s.goesTo h = .waits ↔ ∃ x, h = some x ∧ s.apart x = false := by
  unfold Queue.goesTo; cases h <;> simp

theorem goesTo_or (s : Queue D) (h : Option Nat) : s.goesTo h = .waits ∨ s.goesTo h = .waitsAlone := by
  unfold Queue.goesTo; split <;> simp
grind_pattern goesTo_or => s.goesTo h

@[local grind →] theorem taker {s : Queue D} {f w : Nat} (e : (s.header f).bind s.takes = some w) : ∃ h, s.header f = some h ∧ s.takes h = some w := by
  simpa [Option.bind_eq_some_iff] using e

theorem at_first (disk : Nat → D) : Holds disk ({} : Queue D) := by constructor <;> simp [Place.with]


theorem comes_right {disk : Nat → D} {s : Queue D} (h : Holds disk s) (f : Nat) (header : Option Nat) (can : s.can (.comes f header)) : Holds disk (s.act {} disk (.comes f header)) := by
  obtain ⟨once, came, right, one, has_one, has, soAt, asked, saw, there, begun, checked, alone, workers, takes, old, waits⟩ := h
  simp only [Queue.can] at can; simp only [Queue.act]; constructor <;> grind

theorem noMore_right {disk : Nat → D} {s : Queue D} (h : Holds disk s) (these : Nat → Bool) (can : s.can (.noMore these)) : Holds disk (s.act {} disk (.noMore these)) := by
  obtain ⟨once, came, right, one, has_one, has, soAt, asked, saw, there, begun, checked, alone, workers, takes, old, waits⟩ := h
  simp only [Queue.can] at can; simp only [Queue.act]; constructor <;> grind

theorem starts_right {disk : Nat → D} {s : Queue D} (h : Holds disk s) (f : Nat) (can : s.can (.starts f)) : Holds disk (s.act {} disk (.starts f)) := by
  obtain ⟨once, came, right, one, has_one, has, soAt, asked, saw, there, begun, checked, alone, workers, takes, old, waits⟩ := h
  simp only [Queue.can] at can; simp only [Queue.act]; constructor <;> grind

theorem gives_right {disk : Nat → D} {s : Queue D} (h : Holds disk s) (w f : Nat) (can : s.can (.gives w f)) : Holds disk (s.act {} disk (.gives w f)) := by
  obtain ⟨once, came, right, one, has_one, has, soAt, asked, saw, there, begun, checked, alone, workers, takes, old, waits⟩ := h
  simp only [Queue.can] at can; simp only [Queue.act]; constructor <;> grind

theorem goesAlone_right {disk : Nat → D} {s : Queue D} (h : Holds disk s) (f : Nat) (can : s.can (.goesAlone f)) : Holds disk (s.act {} disk (.goesAlone f)) := by
  obtain ⟨once, came, right, one, has_one, has, soAt, asked, saw, there, begun, checked, alone, workers, takes, old, waits⟩ := h
  simp only [Queue.can] at can; simp only [Queue.act]; constructor <;> grind

theorem asks_right {disk : Nat → D} {s : Queue D} (h : Holds disk s) (w : Nat) (can : s.can (.asks w)) : Holds disk (s.act {} disk (.asks w)) := by
  obtain ⟨once, came, right, one, has_one, has, soAt, asked, saw, there, begun, checked, alone, workers, takes, old, waits⟩ := h
  simp only [Queue.can] at can; simp only [Queue.act]; constructor <;> grind

theorem tells_right {disk : Nat → D} {s : Queue D} (h : Holds disk s) (w : Nat) (can : s.can (.tells w)) : Holds disk (s.act {} disk (.tells w)) := by
  obtain ⟨once, came, right, one, has_one, has, soAt, asked, saw, there, begun, checked, alone, workers, takes, old, waits⟩ := h
  simp only [Queue.can] at can; simp only [Queue.act]; constructor <;> grind

theorem imported_right {disk : Nat → D} {s : Queue D} (h : Holds disk s) (w : Nat) (can : s.can (.imported w)) : Holds disk (s.act {} disk (.imported w)) := by
  obtain ⟨once, came, right, one, has_one, has, soAt, asked, saw, there, begun, checked, alone, workers, takes, old, waits⟩ := h
  simp only [Queue.can] at can; simp only [Queue.act]; constructor <;> grind

theorem begins_right {disk : Nat → D} {s : Queue D} (h : Holds disk s) (w f : Nat) (can : s.can (.begins w f)) : Holds disk (s.act {} disk (.begins w f)) := by
  obtain ⟨once, came, right, one, has_one, has, soAt, asked, saw, there, begun, checked, alone, workers, takes, old, waits⟩ := h
  simp only [Queue.can] at can; simp only [Queue.act]; constructor <;> grind

theorem checks_right {disk : Nat → D} {s : Queue D} (h : Holds disk s) (w f : Nat) (can : s.can (.checks w f)) : Holds disk (s.act {} disk (.checks w f)) := by
  obtain ⟨once, came, right, one, has_one, has, soAt, asked, saw, there, begun, checked, alone, workers, takes, old, waits⟩ := h
  simp only [Queue.can] at can; simp only [Queue.act]; split <;> constructor <;> grind

theorem leaves_right {disk : Nat → D} {s : Queue D} (h : Holds disk s) (w f : Nat) (can : s.can (.leaves w f)) : Holds disk (s.act {} disk (.leaves w f)) := by
  obtain ⟨once, came, right, one, has_one, has, soAt, asked, saw, there, begun, checked, alone, workers, takes, old, waits⟩ := h
  simp only [Queue.can] at can; simp only [Queue.act]; constructor <;> grind

theorem retires_right {disk : Nat → D} {s : Queue D} (h : Holds disk s) (w : Nat) (can : s.can (.retires w)) : Holds disk (s.act {} disk (.retires w)) := by
  obtain ⟨once, came, right, one, has_one, has, soAt, asked, saw, there, begun, checked, alone, workers, takes, old, waits⟩ := h
  simp only [Queue.can] at can; simp only [Queue.act]; constructor <;> grind

theorem looks_right {disk : Nat → D} {s : Queue D} (h : Holds disk s) (w : Nat) (can : s.can (.looks w)) : Holds disk (s.act {} disk (.looks w)) := by
  obtain ⟨once, came, right, one, has_one, has, soAt, asked, saw, there, begun, checked, alone, workers, takes, old, waits⟩ := h
  simp only [Queue.can] at can; simp only [Queue.act]; constructor <;> grind

theorem stillSo_right {disk : Nat → D} {s : Queue D} (h : Holds disk s) (w : Nat) (can : s.can (.stillSo w)) : Holds disk (s.act {} disk (.stillSo w)) := by
  obtain ⟨once, came, right, one, has_one, has, soAt, asked, saw, there, begun, checked, alone, workers, takes, old, waits⟩ := h
  obtain ⟨ia, sa⟩ := can
  obtain ⟨a, ea⟩ := Option.isSome_iff_exists.1 ia
  obtain ⟨t', _, _, hd⟩ := saw w a ea sa
  simp only [Queue.act, ea, Option.getD_some, ite_true]
  constructor <;> grind

theorem stale_right {disk : Nat → D} {s : Queue D} (h : Holds disk s) (w : Nat) (can : s.can (.stale w)) : Holds disk (s.act {} disk (.stale w)) := by
  obtain ⟨once, came, right, one, has_one, has, soAt, asked, saw, there, begun, checked, alone, workers, takes, old, waits⟩ := h
  simp only [Queue.can] at can; simp only [Queue.act]; constructor <;> grind

theorem ended_right {disk : Nat → D} {s : Queue D} (h : Holds disk s) (w : Nat) (can : s.can (.ended w)) : Holds disk (s.act {} disk (.ended w)) := by
  obtain ⟨once, came, right, one, has_one, has, soAt, asked, saw, there, begun, checked, alone, workers, takes, old, waits⟩ := h
  simp only [Queue.can] at can; simp only [Queue.act]; constructor <;> grind

theorem importedAlone_right {disk : Nat → D} {s : Queue D} (h : Holds disk s) (f : Nat) (can : s.can (.importedAlone f)) : Holds disk (s.act {} disk (.importedAlone f)) := by
  obtain ⟨once, came, right, one, has_one, has, soAt, asked, saw, there, begun, checked, alone, workers, takes, old, waits⟩ := h
  simp only [Queue.can] at can; simp only [Queue.act]; constructor <;> grind

theorem wasAlone_right {disk : Nat → D} {s : Queue D} (h : Holds disk s) (f : Nat) (can : s.can (.wasAlone f)) : Holds disk (s.act {} disk (.wasAlone f)) := by
  obtain ⟨once, came, right, one, has_one, has, soAt, asked, saw, there, begun, checked, alone, workers, takes, old, waits⟩ := h
  simp only [Queue.can] at can; simp only [Queue.act]; constructor <;> grind

theorem act_right {disk : Nat → D} {s : Queue D} (h : Holds disk s) : (e : Event) → s.can e → Holds disk (s.act {} disk e)
  | .comes f header, can => comes_right h f header can
  | .noMore these, can => noMore_right h these can
  | .starts f, can => starts_right h f can
  | .gives w f, can => gives_right h w f can
  | .goesAlone f, can => goesAlone_right h f can
  | .asks w, can => asks_right h w can
  | .tells w, can => tells_right h w can
  | .imported w, can => imported_right h w can
  | .begins w f, can => begins_right h w f can
  | .checks w f, can => checks_right h w f can
  | .leaves w f, can => leaves_right h w f can
  | .retires w, can => retires_right h w can
  | .looks w, can => looks_right h w can
  | .stillSo w, can => stillSo_right h w can
  | .stale w, can => stale_right h w can
  | .ended w, can => ended_right h w can
  | .importedAlone f, can => importedAlone_right h f can
  | .wasAlone f, can => wasAlone_right h f can

/-- **Theorem.** All that holds at any time. -/
theorem holds {disk : Nat → D} {s : Queue D} (h : Reached {} disk s) : Holds disk s := by
  induction h with
  | begins => exact at_first disk
  | goes_on e _ can ih => exact act_right ih e can

/-- **Theorem.** An answer that counts is by an import that found what was on the disk at some time after its file had come: what `lean` can find that's started then. (Or by none: its process has
ended before it had one.) -/
theorem answers_are_of_the_file_s_time {disk : Nat → D} {s : Queue D} (h : Reached {} disk s) (f : Nat) (d : D) (a : (f, some d) ∈ s.answers) :
    ∃ t, s.came f ≤ t ∧ t < s.now ∧ disk t = d := (holds h).right _ a d rfl

/-- **Theorem.** Each file has one answer at most, and none has one that hasn't come. -/
theorem each_has_one_answer {disk : Nat → D} {s : Queue D} (h : Reached {} disk s) : (s.answers.map (·.1)).Nodup ∧ ∀ a ∈ s.answers, a.1 ∈ s.files :=
  ⟨(holds h).one, fun a ha => ((holds h).has_one a.1).1 (List.mem_map_of_mem ha) |>.1⟩

/-- Somebody has something to do, or is about to say something: the command, or one of its processes. -/
def Event.isOf (s : Queue D) : Event → Bool
  | .comes .. | .noMore _ | .goesAlone _ => false
  | .ended w => s.ends w
  | _ => true

/-- **Theorem.** As long as a file has no answer something is to happen: the command can give it to somebody, or somebody at work on it can go on, or a worker that it waits for is there. (That the
command has the places and the memory for it isn't said here: `Queue::next` waits only where a process is at work, or where it has one end first that's only kept.) -/
theorem nothing_stands_still {disk : Nat → D} {s : Queue D} (h : Reached {} disk s) (f : Nat) (hf : f ∈ s.files) (no : f ∉ s.answers.map (·.1)) :
    s.can (.starts f) ∨ (∃ w, s.can (.gives w f)) ∨ s.can (.goesAlone f) ∨ s.can (.wasAlone f) ∨
      ∃ w ∈ s.there, s.can (.imported w) ∨ s.can (.begins w f) ∨ s.can (.checks w f) ∨ s.can (.asks w) ∨ s.can (.looks w) ∨ s.can (.stillSo w) ∨ s.can (.stale w) := by
  obtain ⟨_, _, _, _, has_one, _, _, _, _, there, begun, checked, _, _, _, _, _⟩ := holds h
  have np : s.place f ≠ .answered := fun e => no ((has_one f).2 ⟨hf, e⟩)
  cases p : s.place f with
  | answered => exact absurd p np
  | waits => exact .inr (.inr (.inl ⟨hf, .inr p⟩))
  | waitsAlone => exact .inr (.inr (.inl ⟨hf, .inl p⟩))
  | alone => exact .inr (.inr (.inr (.inl ⟨hf, p⟩)))
  | «at» w b =>
    have hw := there f hf w (by simp [p, Place.with])
    refine .inr (.inr (.inr (.inr ⟨w, hw, ?_⟩)))
    cases b with
    | true => exact .inr (.inr (.inl ⟨hf, p⟩))
    | false =>
      cases i : s.has w with
      | none => exact .inl ⟨hw, i⟩
      | some _ => exact .inr (.inl ⟨hf, p, by simp [i]⟩)
  | checked w =>
    have hw := there f hf w (by simp [p, Place.with])
    obtain ⟨i, l⟩ := checked f hf w p
    refine .inr (.inr (.inr (.inr ⟨w, hw, ?_⟩)))
    cases a : s.asked w with
    | none => exact .inr (.inr (.inr (.inl ⟨hw, i, a, f, hf, by simp [p, Place.with], l⟩)))
    | some _ =>
      cases o : s.saw w with
      | none => exact .inr (.inr (.inr (.inr (.inl ⟨by simp [a], o⟩))))
      | some b => cases b with
        | true => exact .inr (.inr (.inr (.inr (.inr (.inl ⟨by simp [a], o⟩)))))
        | false => exact .inr (.inr (.inr (.inr (.inr (.inr ⟨by simp [a], o⟩)))))

/-! ## It comes to its end

What's still to do at most is two numbers, of which the first counts more: how often a file may have to go to another worker, and how far each is from its answer. -/

def Queue.lateBy (s : Queue D) (w f : Nat) : Nat := if s.soAt w < s.came f then (match s.asked w with | some t => if s.came f ≤ t then 3 else 5 | none => 5) else 0
def Queue.waitsBy (s : Queue D) (f : Nat) : Nat := match s.header f with | some h => (match s.takes h with | some w => s.lateBy w f | none => 0) | none => 0
def Queue.again (s : Queue D) (f : Nat) : Nat :=
  match s.place f with
  | .waits => 2 + s.waitsBy f
  | .at w false => 2 + s.lateBy w f
  | .at w true | .checked w => s.lateBy w f
  | _ => 0
def Queue.againFor (s : Queue D) (w : Nat) : Nat := if s.begun w ∨ (s.asked w).isSome then 1 else 0
def Queue.far (s : Queue D) (f : Nat) : Nat :=
  match s.place f with
  | .waits => 11
  | .at _ false => 6
  | .at _ true => 5
  | .checked _ => 4
  | .waitsAlone => 3
  | .alone => if s.hasAlone f = none then 2 else 1
  | .answered => 0
def Queue.farFrom (s : Queue D) (w : Nat) : Nat :=
  1 + (if s.has w = none then 1 else 0) + (if s.takes (s.of w) = some w then 1 else 0) + (if s.ends w then 0 else 1) +
    (if (s.asked w).isSome then (if s.saw w = none then 2 else 1) else 0)

def sum (l : List Nat) (g : Nat → Nat) : Nat := (l.map g).sum

theorem sum_cons (a : Nat) (l : List Nat) (g : Nat → Nat) : sum (a :: l) g = g a + sum l g := rfl

theorem sum_le {l : List Nat} {g g' : Nat → Nat} (h : ∀ x ∈ l, g' x ≤ g x) : sum l g' ≤ sum l g := by
  induction l with
  | nil => simp [sum]
  | cons a l ih => have := ih fun x hx => h x (List.mem_cons_of_mem _ hx); have := h a (List.mem_cons_self ..); simp_all [sum]; omega

theorem sum_less {l : List Nat} {g g' : Nat → Nat} (k : Nat) (h : ∀ x ∈ l, g' x ≤ g x) (one : ∃ x ∈ l, g' x + k ≤ g x) : sum l g' + k ≤ sum l g := by
  induction l with
  | nil => simp at one
  | cons a l ih =>
    have ha := h a (List.mem_cons_self ..)
    have hl := fun x hx => h x (List.mem_cons_of_mem _ hx)
    obtain ⟨x, hx, le⟩ := one
    rcases List.mem_cons.1 hx with rfl | hx
    · have := sum_le hl; simp_all [sum]; omega
    · have := ih hl ⟨x, hx, le⟩; simp_all [sum]; omega

/-- At one place it may be more, by `k`. -/
theorem sum_more {l : List Nat} {g g' : Nat → Nat} (k a : Nat) (once : l.Nodup) (h : ∀ x ∈ l, x ≠ a → g' x ≤ g x) (one : g' a ≤ g a + k) : sum l g' ≤ sum l g + k := by
  induction l with
  | nil => simp [sum]
  | cons b l ih =>
    obtain ⟨nb, once⟩ := List.nodup_cons.1 once
    by_cases e : b = a
    · subst e
      have := sum_le (l := l) (g := g) (g' := g') fun x hx => h x (List.mem_cons_of_mem _ hx) fun e => nb (e ▸ hx)
      simp_all [sum]; omega
    · have := ih once fun x hx => h x (List.mem_cons_of_mem _ hx)
      have := h b (List.mem_cons_self ..) e
      simp_all [sum]; omega

theorem sum_without {l : List Nat} {g g' : Nat → Nat} (a : Nat) (h : ∀ x ∈ l, x ≠ a → g' x ≤ g x) (there : a ∈ l) : sum (l.filter (· ≠ a)) g' + g a ≤ sum l g := by
  have less : ∀ l : List Nat, (∀ x ∈ l, x ≠ a → g' x ≤ g x) → sum (l.filter (· ≠ a)) g' ≤ sum l g := by
    intro l hl
    induction l with
    | nil => simp [sum]
    | cons c l ih =>
      have := ih fun x hx => hl x (List.mem_cons_of_mem _ hx)
      have := hl c (List.mem_cons_self ..)
      by_cases e : c = a <;> simp_all [sum] <;> omega
  induction l with
  | nil => simp at there
  | cons b l ih =>
    have hl := fun x hx => h x (List.mem_cons_of_mem _ hx)
    by_cases e : b = a
    · have le := less l hl
      have f : (b :: l).filter (· ≠ a) = l.filter (· ≠ a) := by simp [e]
      rw [f, show sum (b :: l) g = g b + sum l g from rfl, e]; omega
    · have hb := h b (List.mem_cons_self ..) e
      have := ih hl ((List.mem_cons.1 there).resolve_left fun x => e x.symm)
      have f : (b :: l).filter (· ≠ a) = b :: l.filter (· ≠ a) := by simp [e]
      rw [f, show sum (b :: l) g = g b + sum l g from rfl, show sum (b :: l.filter (· ≠ a)) g' = g' b + sum (l.filter (· ≠ a)) g' from rfl]; omega

/-- There's less to do. -/
def Queue.todo (s : Queue D) : Nat × Nat := (sum s.files s.again + sum s.there s.againFor, sum s.files s.far + sum s.there s.farFrom + if s.isOpen then 1 else 0)
def Less (s' s : Queue D) : Prop := s'.todo.1 < s.todo.1 ∨ s'.todo.1 ≤ s.todo.1 ∧ s'.todo.2 < s.todo.2

/-- Nothing is more anywhere, and at one place it's less. -/
theorem less_there {s s' : Queue D} (e1 : s'.files = s.files) (e2 : s'.there = s.there) (e3 : s'.isOpen = s.isOpen)
    (a : ∀ x ∈ s.files, s'.again x ≤ s.again x ∧ s'.far x ≤ s.far x) (b : ∀ w ∈ s.there, s'.againFor w ≤ s.againFor w ∧ s'.farFrom w ≤ s.farFrom w)
    (some : (∃ x ∈ s.files, s'.far x + 1 ≤ s.far x) ∨ ∃ w ∈ s.there, s'.farFrom w + 1 ≤ s.farFrom w) : Less s' s := by
  have a1 := sum_le fun x hx => (a x hx).1; have a2 := sum_le fun x hx => (b x hx).1
  have b1 := sum_le fun x hx => (a x hx).2; have b2 := sum_le fun x hx => (b x hx).2
  refine .inr ⟨?_, ?_⟩ <;> simp only [Queue.todo, e1, e2, e3]
  · omega
  · rcases some with some | some
    · have := sum_less 1 (fun x hx => (a x hx).2) some; omega
    · have := sum_less 1 (fun x hx => (b x hx).2) some; omega

/-- A file is less often to go on by two, and its worker may count one more. -/
theorem less_twice {s s' : Queue D} (w : Nat) (once : s.there.Nodup) (e1 : s'.files = s.files) (e2 : s'.there = s.there)
    (a : ∀ x ∈ s.files, s'.again x ≤ s.again x) (some : ∃ x ∈ s.files, s'.again x + 2 ≤ s.again x)
    (b : ∀ x ∈ s.there, x ≠ w → s'.againFor x ≤ s.againFor x) (one : s'.againFor w ≤ s.againFor w + 1) : Less s' s := by
  have := sum_less 2 a some; have := sum_more 1 w once b one
  refine .inl ?_
  simp only [Queue.todo, e1, e2]; omega

attribute [local grind] Queue.lateBy Queue.waitsBy Queue.again Queue.againFor Queue.far Queue.farFrom

/-- What the next theorem needs besides: a worker that takes files in the place of the one that has this one began after it had come. -/
structure Fits (s : Queue D) : Prop where
  mine : ∀ f ∈ s.files, ∀ w, (s.place f).with w → s.header f = some (s.of w)
  newer : ∀ f ∈ s.files, ∀ w w', (s.place f).with w → s.takes (s.of w) = some w' → w' = w ∨ s.came f ≤ s.soAt w'

set_option hygiene false in
/-- What each step below goes by. -/
macro "knows" : tactic => `(tactic| (
    obtain ⟨mine, newer⟩ := t
    have there := h.there; have workers := h.workers; have takes := h.takes; have came := h.came; have once := h.once
    have asked : ∀ w t, s.asked w = some t → s.soAt w ≤ t := by
      intro w t a; obtain ⟨_, _, _, f, _, l, m⟩ := h.asked w t a; omega))

theorem comes_fits {disk : Nat → D} {s : Queue D} (h : Holds disk s) (t : Fits s) (f : Nat) (header : Option Nat) (can : s.can (.comes f header)) : Fits (s.act {} disk (.comes f header)) := by
  knows
  clear h
  simp only [Queue.can] at can; simp only [Queue.act]
  constructor <;> grind

theorem noMore_fits {disk : Nat → D} {s : Queue D} (h : Holds disk s) (t : Fits s) (these : Nat → Bool) (can : s.can (.noMore these)) : Fits (s.act {} disk (.noMore these)) := by
  knows
  clear h
  simp only [Queue.can] at can; simp only [Queue.act]
  constructor <;> grind

theorem starts_fits {disk : Nat → D} {s : Queue D} (h : Holds disk s) (t : Fits s) (f : Nat) (can : s.can (.starts f)) : Fits (s.act {} disk (.starts f)) := by
  knows
  clear h
  simp only [Queue.can] at can
  obtain ⟨hf, hw, ht, hs⟩ := can; obtain ⟨x, hx⟩ := Option.isSome_iff_exists.1 hs
  simp only [Queue.act, hx, Option.getD_some]
  constructor <;> grind

theorem gives_fits {disk : Nat → D} {s : Queue D} (h : Holds disk s) (t : Fits s) (w f : Nat) (can : s.can (.gives w f)) : Fits (s.act {} disk (.gives w f)) := by
  knows
  clear h
  simp only [Queue.can] at can; simp only [Queue.act]
  constructor <;> grind

theorem goesAlone_fits {disk : Nat → D} {s : Queue D} (h : Holds disk s) (t : Fits s) (f : Nat) (can : s.can (.goesAlone f)) : Fits (s.act {} disk (.goesAlone f)) := by
  knows
  clear h
  simp only [Queue.can] at can; simp only [Queue.act]
  constructor <;> grind

theorem asks_fits {disk : Nat → D} {s : Queue D} (h : Holds disk s) (t : Fits s) (w : Nat) (can : s.can (.asks w)) : Fits (s.act {} disk (.asks w)) := by
  knows
  clear h
  simp only [Queue.can] at can; simp only [Queue.act]
  constructor <;> grind

theorem tells_fits {disk : Nat → D} {s : Queue D} (h : Holds disk s) (t : Fits s) (w : Nat) (can : s.can (.tells w)) : Fits (s.act {} disk (.tells w)) := by
  knows
  clear h
  simp only [Queue.can] at can; simp only [Queue.act]
  constructor <;> grind

theorem imported_fits {disk : Nat → D} {s : Queue D} (h : Holds disk s) (t : Fits s) (w : Nat) (can : s.can (.imported w)) : Fits (s.act {} disk (.imported w)) := by
  knows
  clear h
  simp only [Queue.can] at can; simp only [Queue.act]
  constructor <;> grind

theorem begins_fits {disk : Nat → D} {s : Queue D} (h : Holds disk s) (t : Fits s) (w f : Nat) (can : s.can (.begins w f)) : Fits (s.act {} disk (.begins w f)) := by
  knows
  clear h
  simp only [Queue.can] at can; simp only [Queue.act]
  constructor <;> grind

theorem checks_fits {disk : Nat → D} {s : Queue D} (h : Holds disk s) (t : Fits s) (w f : Nat) (can : s.can (.checks w f)) : Fits (s.act {} disk (.checks w f)) := by
  knows
  clear h
  simp only [Queue.can] at can; simp only [Queue.act]
  split <;> constructor <;> grind

theorem leaves_fits {disk : Nat → D} {s : Queue D} (h : Holds disk s) (t : Fits s) (w f : Nat) (can : s.can (.leaves w f)) : Fits (s.act {} disk (.leaves w f)) := by
  knows
  clear h
  simp only [Queue.can] at can; simp only [Queue.act]
  constructor <;> grind

theorem retires_fits {disk : Nat → D} {s : Queue D} (h : Holds disk s) (t : Fits s) (w : Nat) (can : s.can (.retires w)) : Fits (s.act {} disk (.retires w)) := by
  knows
  clear h
  simp only [Queue.can] at can; simp only [Queue.act]
  constructor <;> grind

theorem looks_fits {disk : Nat → D} {s : Queue D} (h : Holds disk s) (t : Fits s) (w : Nat) (can : s.can (.looks w)) : Fits (s.act {} disk (.looks w)) := by
  knows
  clear h
  simp only [Queue.can] at can; simp only [Queue.act]
  constructor <;> grind

theorem stillSo_fits {disk : Nat → D} {s : Queue D} (h : Holds disk s) (t : Fits s) (w : Nat) (can : s.can (.stillSo w)) : Fits (s.act {} disk (.stillSo w)) := by
  knows
  clear h
  simp only [Queue.can] at can
  obtain ⟨ia, sa⟩ := can; obtain ⟨a, ea⟩ := Option.isSome_iff_exists.1 ia
  simp only [Queue.act, ea, Option.getD_some, ite_true]
  constructor <;> grind

theorem stale_fits {disk : Nat → D} {s : Queue D} (h : Holds disk s) (t : Fits s) (w : Nat) (can : s.can (.stale w)) : Fits (s.act {} disk (.stale w)) := by
  knows
  clear h
  simp only [Queue.can] at can; simp only [Queue.act]
  constructor <;> grind

theorem ended_fits {disk : Nat → D} {s : Queue D} (h : Holds disk s) (t : Fits s) (w : Nat) (can : s.can (.ended w)) : Fits (s.act {} disk (.ended w)) := by
  knows
  clear h
  simp only [Queue.can] at can; simp only [Queue.act]
  constructor <;> grind

theorem importedAlone_fits {disk : Nat → D} {s : Queue D} (h : Holds disk s) (t : Fits s) (f : Nat) (can : s.can (.importedAlone f)) : Fits (s.act {} disk (.importedAlone f)) := by
  knows
  clear h
  simp only [Queue.can] at can; simp only [Queue.act]
  constructor <;> grind

theorem wasAlone_fits {disk : Nat → D} {s : Queue D} (h : Holds disk s) (t : Fits s) (f : Nat) (can : s.can (.wasAlone f)) : Fits (s.act {} disk (.wasAlone f)) := by
  knows
  clear h
  simp only [Queue.can] at can; simp only [Queue.act]
  constructor <;> grind

theorem act_fits {disk : Nat → D} {s : Queue D} (h : Holds disk s) (t : Fits s) : (e : Event) → s.can e → Fits (s.act {} disk e)
  | .comes f header, can => comes_fits h t f header can
  | .noMore these, can => noMore_fits h t these can
  | .starts f, can => starts_fits h t f can
  | .gives w f, can => gives_fits h t w f can
  | .goesAlone f, can => goesAlone_fits h t f can
  | .asks w, can => asks_fits h t w can
  | .tells w, can => tells_fits h t w can
  | .imported w, can => imported_fits h t w can
  | .begins w f, can => begins_fits h t w f can
  | .checks w f, can => checks_fits h t w f can
  | .leaves w f, can => leaves_fits h t w f can
  | .retires w, can => retires_fits h t w can
  | .looks w, can => looks_fits h t w can
  | .stillSo w, can => stillSo_fits h t w can
  | .stale w, can => stale_fits h t w can
  | .ended w, can => ended_fits h t w can
  | .importedAlone f, can => importedAlone_fits h t f can
  | .wasAlone f, can => wasAlone_fits h t f can

theorem noMore_less {disk : Nat → D} {s : Queue D} (h : Holds disk s) (t : Fits s) (these : Nat → Bool) (can : s.can (.noMore these)) : Less (s.act {} disk (.noMore these)) s := by
  knows
  simp only [Queue.can] at can
  have a1 := sum_le (l := s.files) (g := s.again) (g' := Queue.again (s.act {} disk (.noMore these))) fun x hx => by
    simp only [act, again, far, againFor, farFrom, waitsBy, lateBy, noMoreFor, upd]; clear h there takes mine newer; grind
  have b1 := sum_le (l := s.files) (g := s.far) (g' := Queue.far (s.act {} disk (.noMore these))) fun x hx => by
    simp only [act, again, far, againFor, farFrom, waitsBy, lateBy, noMoreFor, upd]; clear h there takes mine newer; grind
  exact .inr ⟨Nat.add_le_add_right a1 _, by
    have : sum s.there (Queue.farFrom (s.act {} disk (.noMore these))) = sum s.there s.farFrom := rfl
    simp only [Queue.todo, show (s.act {} disk (.noMore these)).files = s.files from rfl, show (s.act {} disk (.noMore these)).there = s.there from rfl,
      show (s.act {} disk (.noMore these)).isOpen = false from rfl, can, this]
    simp; omega⟩

theorem starts_less {disk : Nat → D} {s : Queue D} (h : Holds disk s) (t : Fits s) (f : Nat) (can : s.can (.starts f)) : Less (s.act {} disk (.starts f)) s := by
  knows
  simp only [Queue.can] at can
  obtain ⟨hf, hp, ht, hs⟩ := can; obtain ⟨y, hy⟩ := Option.isSome_iff_exists.1 hs
  have ty : s.takes y = none := by simpa [Queue.takerOf, hy] using ht
  have nw : ∀ x ∈ s.there, x ≠ s.started := fun x hx e => absurd (workers.2 x hx) (by omega)
  generalize hq : s.act {} disk (.starts f) = q
  have qf : q.files = s.files := by subst hq; rfl
  have qt : q.there = s.started :: s.there := by subst hq; rfl
  have qo : q.isOpen = s.isOpen := by subst hq; rfl
  have a1 := sum_le (l := s.files) (g := s.again) (g' := q.again) fun x hx => by
    subst hq; have := came x hx; have := there x hx; clear h asked came mine newer there
    simp only [Queue.act, hy, Option.getD_some, Queue.again, Queue.waitsBy, Queue.lateBy, upd]; grind
  have a2 := sum_le (l := s.there) (g := s.againFor) (g' := q.againFor) fun x hx => by
    subst hq; have := nw x hx; simp [Queue.act, Queue.againFor, upd, this]
  have a3 : q.againFor s.started = 0 := by subst hq; simp [Queue.act, Queue.againFor, upd]
  have b1 := sum_less (l := s.files) (g := s.far) (g' := q.far) 5 (fun x hx => by
    subst hq; clear h asked came mine newer there; simp only [Queue.act, Queue.far, upd]; grind)
    ⟨f, hf, by subst hq; simp [Queue.act, Queue.far, upd, hp]⟩
  have b2 := sum_le (l := s.there) (g := s.farFrom) (g' := q.farFrom) fun x hx => by
    subst hq; have := nw x hx; clear h asked came mine newer there; simp only [Queue.act, hy, Option.getD_some, Queue.farFrom, upd, this, ite_false]; grind
  have b3 : q.farFrom s.started = 4 := by subst hq; simp [Queue.act, hy, Queue.farFrom, upd]
  refine .inr ⟨?_, ?_⟩ <;> simp only [Queue.todo, qf, qt, qo, sum_cons, a3, b3] <;> omega

theorem gives_less {disk : Nat → D} {s : Queue D} (h : Holds disk s) (t : Fits s) (w f : Nat) (can : s.can (.gives w f)) : Less (s.act {} disk (.gives w f)) s := by
  knows
  simp only [Queue.can] at can
  obtain ⟨y, hy, ty⟩ := taker can.2.2
  have hf := can.1; have hp := can.2.1; clear h asked came there workers takes
  refine less_there rfl rfl rfl ?_ ?_ ?_
  · intro x hx
    constructor <;> simp only [act, again, far, againFor, farFrom, waitsBy, lateBy, noMoreFor, upd] <;> grind
  · intro x hx
    constructor <;> simp only [act, again, far, againFor, farFrom, waitsBy, lateBy, noMoreFor, upd] <;> grind
  · exact .inl ⟨f, can.1, by simp [act, again, far, againFor, farFrom, waitsBy, lateBy, noMoreFor, upd, can.2.1]⟩

theorem goesAlone_less {disk : Nat → D} {s : Queue D} (h : Holds disk s) (t : Fits s) (f : Nat) (can : s.can (.goesAlone f)) : Less (s.act {} disk (.goesAlone f)) s := by
  knows
  simp only [Queue.can] at can
  obtain ⟨hf, hp⟩ := can
  clear h asked came there workers takes
  refine less_there rfl rfl rfl ?_ ?_ ?_
  · intro x hx
    constructor <;> simp only [act, again, far, againFor, farFrom, waitsBy, lateBy, noMoreFor, upd] <;> grind
  · intro x hx
    constructor <;> simp only [act, again, far, againFor, farFrom, waitsBy, lateBy, noMoreFor, upd] <;> grind
  · refine .inl ⟨f, hf, ?_⟩; rcases hp with hp | hp <;> simp only [act, again, far, againFor, farFrom, waitsBy, lateBy, noMoreFor, upd, hp] <;> grind

theorem asks_less {disk : Nat → D} {s : Queue D} (h : Holds disk s) (t : Fits s) (w : Nat) (can : s.can (.asks w)) : Less (s.act {} disk (.asks w)) s := by
  knows
  simp only [Queue.can] at can
  obtain ⟨hw, hi, ha, f, hf, hp, hl⟩ := can
  have by_ : ∀ w' x, x ∈ s.files → Queue.lateBy (s.act {} disk (.asks w)) w' x ≤ s.lateBy w' x := by
    intro w' x hx; have := came x hx; have := asked w'; clear h there takes mine newer
    by_cases e : w' = w <;> simp only [Queue.act, Queue.lateBy, upd, e] <;> grind
  have wb : ∀ x ∈ s.files, Queue.waitsBy (s.act {} disk (.asks w)) x ≤ s.waitsBy x := by
    intro x hx; have := fun w' => by_ w' x hx; clear h there takes mine newer
    simp only [Queue.act] at this ⊢; simp only [Queue.waitsBy]; grind
  refine less_twice w workers.1 rfl rfl ?_ ⟨f, hf, ?_⟩ ?_ ?_
  · intro x hx; have := wb x hx; have := fun w' => by_ w' x hx
    simp only [Queue.act] at *; simp only [Queue.again]; clear h there takes mine newer; grind
  · have := came f hf; have l : s.soAt w < s.came f := by simpa [Queue.late] using hl
    clear h there takes mine newer
    cases p : s.place f with
    | «at» w' b => simp only [p, Place.with, decide_eq_true_eq] at hp; subst hp; cases b <;> simp [act, again, far, againFor, farFrom, waitsBy, lateBy, noMoreFor, upd, p, ha, l, Nat.le_of_lt this]
    | checked w' => simp only [p, Place.with, decide_eq_true_eq] at hp; subst hp; simp [act, again, far, againFor, farFrom, waitsBy, lateBy, noMoreFor, upd, p, ha, l, Nat.le_of_lt this]
    | _ => simp [p, Place.with] at hp
  · intro x hx e; simp [act, again, far, againFor, farFrom, waitsBy, lateBy, noMoreFor, upd, e]
  · simp only [act, again, far, againFor, farFrom, waitsBy, lateBy, noMoreFor, upd]; grind

theorem tells_less {disk : Nat → D} {s : Queue D} (h : Holds disk s) (t : Fits s) (w : Nat) (can : s.can (.tells w)) : Less (s.act {} disk (.tells w)) s := by
  knows
  simp only [Queue.can] at can
  refine less_there rfl rfl rfl ?_ ?_ ?_
  · intro x hx
    constructor <;> simp only [act, again, far, againFor, farFrom, waitsBy, lateBy, noMoreFor, upd] <;> grind
  · intro x hx
    constructor <;> simp only [act, again, far, againFor, farFrom, waitsBy, lateBy, noMoreFor, upd] <;> grind
  · exact .inr ⟨w, can.1, by simp only [act, again, far, againFor, farFrom, waitsBy, lateBy, noMoreFor, upd]; grind⟩

theorem imported_less {disk : Nat → D} {s : Queue D} (h : Holds disk s) (t : Fits s) (w : Nat) (can : s.can (.imported w)) : Less (s.act {} disk (.imported w)) s := by
  knows
  simp only [Queue.can] at can
  refine less_there rfl rfl rfl ?_ ?_ ?_
  · intro x hx
    constructor <;> simp only [act, again, far, againFor, farFrom, waitsBy, lateBy, noMoreFor, upd] <;> grind
  · intro x hx
    constructor <;> simp only [act, again, far, againFor, farFrom, waitsBy, lateBy, noMoreFor, upd] <;> grind
  · exact .inr ⟨w, can.1, by simp only [act, again, far, againFor, farFrom, waitsBy, lateBy, noMoreFor, upd, can.2]; grind⟩

theorem begins_less {disk : Nat → D} {s : Queue D} (h : Holds disk s) (t : Fits s) (w f : Nat) (can : s.can (.begins w f)) : Less (s.act {} disk (.begins w f)) s := by
  knows
  simp only [Queue.can] at can
  obtain ⟨hf, hp, hi⟩ := can
  refine less_twice w workers.1 rfl rfl ?_ ⟨f, hf, ?_⟩ ?_ ?_
  · intro x hx; simp only [act, again, far, againFor, farFrom, waitsBy, lateBy, noMoreFor, upd]; grind
  · simp only [act, again, far, againFor, farFrom, waitsBy, lateBy, noMoreFor, upd, hp]; grind
  · intro x hx e; simp [act, again, far, againFor, farFrom, waitsBy, lateBy, noMoreFor, upd, e]
  · simp only [act, again, far, againFor, farFrom, waitsBy, lateBy, noMoreFor, upd]; grind

theorem checks_less {disk : Nat → D} {s : Queue D} (h : Holds disk s) (t : Fits s) (w f : Nat) (can : s.can (.checks w f)) : Less (s.act {} disk (.checks w f)) s := by
  knows
  simp only [Queue.can] at can
  obtain ⟨hf, hp⟩ := can
  simp only [Queue.act]
  split
  all_goals
    refine less_there rfl rfl rfl ?_ ?_ (.inl ⟨f, hf, ?_⟩)
    · intro x hx; constructor <;> simp only [act, again, far, againFor, farFrom, waitsBy, lateBy, noMoreFor, upd] <;> grind
    · intro x hx; constructor <;> simp [act, again, far, againFor, farFrom, waitsBy, lateBy, noMoreFor, upd]
    · simp [act, again, far, againFor, farFrom, waitsBy, lateBy, noMoreFor, upd, hp]

theorem leaves_less {disk : Nat → D} {s : Queue D} (h : Holds disk s) (t : Fits s) (w f : Nat) (can : s.can (.leaves w f)) : Less (s.act {} disk (.leaves w f)) s := by
  knows
  simp only [Queue.can] at can
  obtain ⟨hf, b, hp⟩ := can
  refine less_there rfl rfl rfl ?_ ?_ ?_
  · intro x hx
    constructor <;> simp only [act, again, far, againFor, farFrom, waitsBy, lateBy, noMoreFor, upd] <;> grind
  · intro x hx
    constructor <;> simp only [act, again, far, againFor, farFrom, waitsBy, lateBy, noMoreFor, upd] <;> grind
  · exact .inl ⟨f, hf, by cases b <;> simp [act, again, far, againFor, farFrom, waitsBy, lateBy, noMoreFor, upd, hp]⟩

theorem retires_less {disk : Nat → D} {s : Queue D} (h : Holds disk s) (t : Fits s) (w : Nat) (can : s.can (.retires w)) : Less (s.act {} disk (.retires w)) s := by
  knows
  simp only [Queue.can] at can
  refine less_there rfl rfl rfl ?_ ?_ ?_
  · intro x hx
    constructor <;> simp only [act, again, far, againFor, farFrom, waitsBy, lateBy, noMoreFor, upd] <;> grind
  · intro x hx
    constructor <;> simp only [act, again, far, againFor, farFrom, waitsBy, lateBy, noMoreFor, upd] <;> grind
  · exact .inr ⟨w, can.1, by simp only [act, again, far, againFor, farFrom, waitsBy, lateBy, noMoreFor, upd]; grind⟩

theorem looks_less {disk : Nat → D} {s : Queue D} (h : Holds disk s) (t : Fits s) (w : Nat) (can : s.can (.looks w)) : Less (s.act {} disk (.looks w)) s := by
  knows
  simp only [Queue.can] at can
  refine less_there rfl rfl rfl ?_ ?_ ?_
  · intro x hx
    constructor <;> simp only [act, again, far, againFor, farFrom, waitsBy, lateBy, noMoreFor, upd] <;> grind
  · intro x hx
    constructor <;> simp only [act, again, far, againFor, farFrom, waitsBy, lateBy, noMoreFor, upd] <;> grind
  · refine .inr ⟨w, (h.asked w _ (Option.some_get can.1).symm).2.1, ?_⟩; simp only [act, again, far, againFor, farFrom, waitsBy, lateBy, noMoreFor, upd, can.2]; have := can.1; grind

theorem stillSo_less {disk : Nat → D} {s : Queue D} (h : Holds disk s) (t : Fits s) (w : Nat) (can : s.can (.stillSo w)) : Less (s.act {} disk (.stillSo w)) s := by
  knows
  simp only [Queue.can] at can
  obtain ⟨ia, sa⟩ := can; obtain ⟨a, ea⟩ := Option.isSome_iff_exists.1 ia
  have by_ : ∀ w' x, x ∈ s.files → Queue.lateBy (s.act {} disk (.stillSo w)) w' x ≤ s.lateBy w' x := by
    intro w' x hx; have := came x hx; have := asked w'; clear h there takes mine newer
    by_cases e : w' = w <;> simp only [Queue.act, Queue.lateBy, upd, e, ea, Option.getD_some, ite_true] <;> grind
  have wb : ∀ x ∈ s.files, Queue.waitsBy (s.act {} disk (.stillSo w)) x ≤ s.waitsBy x := by
    intro x hx; have := fun w' => by_ w' x hx; clear h there takes mine newer
    simp only [Queue.act] at this ⊢; simp only [Queue.waitsBy]; grind
  refine less_there rfl rfl rfl ?_ ?_ (.inr ⟨w, (h.asked w _ ea).2.1, ?_⟩)
  · intro x hx; have := wb x hx; have := fun w' => by_ w' x hx
    simp only [Queue.act] at *; clear h there takes mine newer
    constructor <;> simp only [Queue.again, Queue.far] <;> grind
  · intro x hx; clear h there takes mine newer; constructor <;> simp only [act, again, far, againFor, farFrom, waitsBy, lateBy, noMoreFor, upd, ea, Option.getD_some, ite_true] <;> grind
  · simp [act, again, far, againFor, farFrom, waitsBy, lateBy, noMoreFor, upd, ea, sa]

theorem stale_less {disk : Nat → D} {s : Queue D} (h : Holds disk s) (t : Fits s) (w : Nat) (can : s.can (.stale w)) : Less (s.act {} disk (.stale w)) s := by
  knows
  simp only [Queue.can] at can
  obtain ⟨ia, sa⟩ := can; obtain ⟨a, ea⟩ := Option.isSome_iff_exists.1 ia
  have hw := (h.asked w _ ea).2.1
  generalize hq : s.act {} disk (.stale w) = q
  have qf : q.files = s.files := by subst hq; rfl
  have qt : q.there = s.there := by subst hq; rfl
  have qo : q.isOpen = s.isOpen := by subst hq; rfl
  have lb : ∀ w' x, w' ≠ w → q.lateBy w' x = s.lateBy w' x := by
    intro w' x e; subst hq
    simp only [Queue.lateBy, show (s.act {} disk (.stale w)).soAt = s.soAt from rfl, show (s.act {} disk (.stale w)).came = s.came from rfl,
      show (s.act {} disk (.stale w)).asked w' = s.asked w' from ite_eq_right e]
  have l0 : ∀ w' x, s.came x ≤ s.soAt w' → q.lateBy w' x = 0 := by
    intro w' x l; subst hq; simp only [Queue.act, Queue.lateBy]; exact ite_eq_right (by omega)
  have l3 : ∀ w' x, s.soAt w' < s.came x → 3 ≤ s.lateBy w' x := by intro w' x l; simp only [Queue.lateBy, l, ite_true]; split <;> (try split) <;> omega
  have qh : q.header = s.header := by subst hq; rfl
  have tk : ∀ y w', q.takes y = some w' → w' ≠ w ∧ s.takes y = some w' := by
    intro y w' e; subst hq; simp only [Queue.act, Queue.noMoreFor] at e; clear h asked came mine newer there; grind
  have wb : ∀ x, q.waitsBy x ≤ s.waitsBy x := by
    intro x; simp only [Queue.waitsBy, qh]
    cases s.header x with
    | none => exact Nat.le_refl _
    | some y =>
      cases e : q.takes y with
      | none => simp only [e]; exact Nat.zero_le _
      | some w' => obtain ⟨n, e'⟩ := tk y w' e; simp only [e, e', lb w' x n]; exact Nat.le_refl _
  have wn : ∀ x ∈ s.files, (s.place x).with w → q.waitsBy x = 0 := by
    intro x hx c; simp only [Queue.waitsBy, qh, mine x hx w c]
    cases e : q.takes (s.of w) with
    | none => simp only [e]
    | some w' => obtain ⟨n, e'⟩ := tk _ w' e; simp only [e]; exact l0 w' x ((newer x hx w w' c e').resolve_left n)
  have a0 : ∀ x ∈ s.files, q.again x + (if (s.place x).with w ∧ s.soAt w < s.came x then 1 else 0) ≤ s.again x := fun x hx => by
    have g : q.place x = if (s.place x).with w ∧ s.late w x then s.goesTo (s.header x) else s.place x := by subst hq; rfl
    by_cases c : (s.place x).with w ∧ s.soAt w < s.came x
    · have three : 3 ≤ s.again x := by
        have := l3 w x c.2
        cases p : s.place x with
        | «at» w' b => have e : w' = w := by simpa [p, Place.with] using c.1
                       subst e; cases b <;> simp only [Queue.again, p] <;> omega
        | checked w' => have e : w' = w := by simpa [p, Place.with] using c.1
                        subst e; simp only [Queue.again, p]; omega
        | _ => simp [p, Place.with] at c
      have two : q.again x ≤ 2 := by
        simp only [Queue.again, g, Queue.late, decide_eq_true_eq, c, and_self, ite_true]
        rcases goesTo_or s (s.header x) with e | e <;> simp only [e]
        · have := wn x hx c.1; omega
        · omega
      simp only [c, and_self, ite_true]; omega
    · simp only [Queue.again, g, Queue.late, decide_eq_true_eq, c, ite_false, Nat.add_zero]
      have wbx := wb x
      have la : ∀ w', (s.place x).with w' → q.lateBy w' x ≤ s.lateBy w' x := by
        intro w' c'
        by_cases e : w' = w
        · subst e; rw [l0 w' x (by have : ¬ s.soAt w' < s.came x := fun l => c ⟨c', l⟩
                                   omega)]; exact Nat.zero_le _
        · exact Nat.le_of_eq (lb w' x e)
      cases p : s.place x with
      | waits => simp only; omega
      | «at» w' b => have := la w' (by simp [p, Place.with]); cases b <;> simp only <;> omega
      | checked w' => exact la w' (by simp [p, Place.with])
      | _ => exact Nat.le_refl _
  have a1 := sum_le (l := s.files) (g := s.again) (g' := q.again) fun x hx => by have := a0 x hx; omega
  have a2 := sum_le (l := s.there) (g := s.againFor) (g' := q.againFor) fun x hx => by
    subst hq; clear h asked came mine newer there; simp only [Queue.act, Queue.againFor, upd]; grind
  by_cases some : ∃ x ∈ s.files, (s.place x).with w ∧ s.soAt w < s.came x
  · obtain ⟨x, hx, c⟩ := some
    have := sum_less (l := s.files) (g := s.again) (g' := q.again) 1 (fun x hx => by have := a0 x hx; omega) ⟨x, hx, by have := a0 x hx; simpa [c] using this⟩
    refine .inl ?_; simp only [Queue.todo, qf, qt]; omega
  · have b1 := sum_le (l := s.files) (g := s.far) (g' := q.far) fun x hx => by
      subst hq; have n : ¬((s.place x).with w ∧ s.soAt w < s.came x) := fun c => some ⟨x, hx, c⟩
      simp only [Queue.act, Queue.far, Queue.late, decide_eq_true_eq, n, ite_false]; exact Nat.le_refl _
    have b2 := sum_less (l := s.there) (g := s.farFrom) (g' := q.farFrom) 1 (fun x hx => by
      subst hq; clear h asked came mine newer there; simp only [Queue.act, Queue.farFrom, Queue.noMoreFor, upd]; grind)
      ⟨w, hw, by subst hq; clear h asked came mine newer there; simp only [Queue.act, Queue.farFrom, Queue.noMoreFor, upd, ea, sa]; grind⟩
    refine .inr ⟨?_, ?_⟩ <;> simp only [Queue.todo, qf, qt, qo] <;> omega

theorem ended_less {disk : Nat → D} {s : Queue D} (h : Holds disk s) (t : Fits s) (w : Nat) (can : s.can (.ended w)) : Less (s.act {} disk (.ended w)) s := by
  knows
  simp only [Queue.can] at can
  generalize hq : s.act {} disk (.ended w) = q
  have qf : q.files = s.files := by subst hq; rfl
  have qt : q.there = s.there.filter (· ≠ w) := by subst hq; rfl
  have qo : q.isOpen = s.isOpen := by subst hq; rfl
  have lb : ∀ w' x, w' ≠ w → q.lateBy w' x = s.lateBy w' x := by
    intro w' x e; subst hq
    simp only [Queue.lateBy, show (s.act {} disk (.ended w)).soAt = s.soAt from rfl, show (s.act {} disk (.ended w)).came = s.came from rfl,
      show (s.act {} disk (.ended w)).asked w' = s.asked w' from ite_eq_right e]
  have l0 : ∀ w' x, s.came x ≤ s.soAt w' → q.lateBy w' x = 0 := by
    intro w' x l; subst hq; simp only [Queue.act, Queue.lateBy]; exact ite_eq_right (by omega)
  have l3 : ∀ w' x, s.soAt w' < s.came x → 3 ≤ s.lateBy w' x := by intro w' x l; simp only [Queue.lateBy, l, ite_true]; split <;> (try split) <;> omega
  have qh : q.header = s.header := by subst hq; rfl
  have tk : ∀ y w', q.takes y = some w' → w' ≠ w ∧ s.takes y = some w' := by
    intro y w' e; subst hq; simp only [Queue.act, Queue.noMoreFor] at e; clear h asked came mine newer there; grind
  have wb : ∀ x, q.waitsBy x ≤ s.waitsBy x := by
    intro x; simp only [Queue.waitsBy, qh]
    cases s.header x with
    | none => exact Nat.le_refl _
    | some y =>
      cases e : q.takes y with
      | none => simp only [e]; exact Nat.zero_le _
      | some w' => obtain ⟨n, e'⟩ := tk y w' e; simp only [e, e', lb w' x n]; exact Nat.le_refl _
  have wn : ∀ x ∈ s.files, (s.place x).with w → q.waitsBy x = 0 := by
    intro x hx c; simp only [Queue.waitsBy, qh, mine x hx w c]
    cases e : q.takes (s.of w) with
    | none => simp only [e]
    | some w' => obtain ⟨n, e'⟩ := tk _ w' e; simp only [e]; exact l0 w' x ((newer x hx w w' c e').resolve_left n)
  have a1 := sum_le (l := s.files) (g := s.again) (g' := q.again) fun x hx => by
    have g : q.place x = if s.place x = .at w false ∧ !(!s.begun w && !s.idle w) then s.goesTo (s.header x)
      else if (s.place x).with w ∨ s.place x = .waits ∧ s.header x = some (s.of w) ∧ (!s.begun w && !s.idle w) then .waitsAlone else s.place x := by subst hq; rfl
    have wbx := wb x
    cases p : s.place x with
    | waits =>
      have two : q.place x = .waitsAlone ∨ q.place x = .waits := by
        rw [g, p]; simp only [reduceCtorEq, false_and, ite_false]; split
        · exact .inl rfl
        · exact .inr rfl
      rcases two with e | e <;> simp only [Queue.again, e, p] <;> omega
    | «at» w' b =>
      by_cases e : w' = w
      · subst e
        have := wn x hx (by simp [p, Place.with])
        cases b with
        | true => simp [Queue.again, g, p, Place.with]
        | false =>
          have two : q.place x = .waitsAlone ∨ q.place x = .waits := by
            rw [g, p]; split
            · exact (goesTo_or s (s.header x)).symm
            · exact .inl (by simp [Place.with])
          rcases two with e | e <;> simp only [Queue.again, e, p] <;> omega
      · have := lb w' x e; cases b <;> simp [Queue.again, g, p, Place.with, e, this]
    | checked w' =>
      by_cases e : w' = w
      · subst e; simp [Queue.again, g, p, Place.with]
      · have := lb w' x e; simp [Queue.again, g, p, Place.with, e, this]
    | _ => simp [Queue.again, g, p, Place.with]
  have a2 := sum_without (l := s.there) (g := s.againFor) (g' := q.againFor) w (fun x hx e => by subst hq; simp [Queue.act, Queue.againFor, upd, e]) can
  have b2 := sum_without (l := s.there) (g := s.farFrom) (g' := q.farFrom) w (fun x hx e => by
    subst hq; clear h asked came mine newer there; simp only [Queue.act, Queue.farFrom, Queue.noMoreFor, upd, e, ite_false]; grind) can
  cases bw : s.begun w with
  | true =>
    have : s.againFor w = 1 := by simp [Queue.againFor, bw]
    refine .inl ?_; simp only [Queue.todo, qf, qt]; omega
  | false =>
    have b1 := sum_le (l := s.files) (g := s.far) (g' := q.far) fun x hx => by
      subst hq; have i : (s.place x).with w → s.idle w = false := by
        intro c; simp only [Queue.idle, List.all_eq_false]; exact ⟨x, hx, by simp [c]⟩
      clear h asked came mine newer there; simp only [Queue.act, Queue.far, bw]; grind
    have : 1 ≤ s.farFrom w := by simp only [Queue.farFrom]; omega
    refine .inr ⟨?_, ?_⟩ <;> simp only [Queue.todo, qf, qt, qo] <;> omega

theorem importedAlone_less {disk : Nat → D} {s : Queue D} (h : Holds disk s) (t : Fits s) (f : Nat) (can : s.can (.importedAlone f)) : Less (s.act {} disk (.importedAlone f)) s := by
  knows
  simp only [Queue.can] at can
  refine less_there rfl rfl rfl ?_ ?_ ?_
  · intro x hx
    constructor <;> simp only [act, again, far, againFor, farFrom, waitsBy, lateBy, noMoreFor, upd] <;> grind
  · intro x hx
    constructor <;> simp only [act, again, far, againFor, farFrom, waitsBy, lateBy, noMoreFor, upd] <;> grind
  · exact .inl ⟨f, can.1, by simp [act, again, far, againFor, farFrom, waitsBy, lateBy, noMoreFor, upd, can.2.1, can.2.2]⟩

theorem wasAlone_less {disk : Nat → D} {s : Queue D} (h : Holds disk s) (t : Fits s) (f : Nat) (can : s.can (.wasAlone f)) : Less (s.act {} disk (.wasAlone f)) s := by
  knows
  simp only [Queue.can] at can
  obtain ⟨hf, hp⟩ := can
  refine less_there rfl rfl rfl ?_ ?_ ?_
  · intro x hx
    constructor <;> simp only [act, again, far, againFor, farFrom, waitsBy, lateBy, noMoreFor, upd] <;> grind
  · intro x hx
    constructor <;> simp only [act, again, far, againFor, farFrom, waitsBy, lateBy, noMoreFor, upd] <;> grind
  · exact .inl ⟨f, hf, by simp [act, again, far, againFor, farFrom, waitsBy, lateBy, noMoreFor, upd, hp]; split <;> omega⟩

/-- Whether no file comes with it. -/
def Event.isNoFile : Event → Bool
  | .comes .. => false
  | _ => true

theorem act_less {disk : Nat → D} {s : Queue D} (h : Holds disk s) (t : Fits s) : (e : Event) → s.can e → e.isNoFile → Less (s.act {} disk e) s
  | .comes f header, _, n => by simp [Event.isNoFile] at n
  | .noMore these, can, _ => noMore_less h t these can
  | .starts f, can, _ => starts_less h t f can
  | .gives w f, can, _ => gives_less h t w f can
  | .goesAlone f, can, _ => goesAlone_less h t f can
  | .asks w, can, _ => asks_less h t w can
  | .tells w, can, _ => tells_less h t w can
  | .imported w, can, _ => imported_less h t w can
  | .begins w f, can, _ => begins_less h t w f can
  | .checks w f, can, _ => checks_less h t w f can
  | .leaves w f, can, _ => leaves_less h t w f can
  | .retires w, can, _ => retires_less h t w can
  | .looks w, can, _ => looks_less h t w can
  | .stillSo w, can, _ => stillSo_less h t w can
  | .stale w, can, _ => stale_less h t w can
  | .ended w, can, _ => ended_less h t w can
  | .importedAlone f, can, _ => importedAlone_less h t f can
  | .wasAlone f, can, _ => wasAlone_less h t f can

theorem fits {disk : Nat → D} {s : Queue D} (h : Reached {} disk s) : Fits s := by
  induction h with
  | begins => constructor <;> simp
  | goes_on e h can ih => exact act_fits (holds h) ih e can

/-- **Theorem.** It comes to its end once no file comes any more, whatever the processes do: no state is followed by others without end. (And by `nothing_stands_still` the last one has an answer
for each file.) -/
theorem it_ends (disk : Nat → D) : WellFounded fun s' s : Queue D => Reached {} disk s ∧ ∃ e, s.can e ∧ e.isNoFile ∧ s' = s.act {} disk e := by
  refine Subrelation.wf (r := InvImage (Prod.Lex (· < ·) (· < ·)) Queue.todo) ?_ (InvImage.wf _ (Prod.lex Nat.lt_wfRel Nat.lt_wfRel).wf)
  rintro s' s ⟨r, e, can, n, rfl⟩
  rcases act_less (holds r) (fits r) e can n with l | ⟨l, m⟩
  · exact Prod.Lex.left _ _ l
  · rcases Nat.lt_or_eq_of_le l with l | l
    · exact Prod.Lex.left _ _ l
    · show Prod.Lex _ _ (Queue.todo _) (Queue.todo _)
      rw [show (s.act {} disk e).todo = ((s.act {} disk e).todo.1, (s.act {} disk e).todo.2) from rfl, l]
      exact Prod.Lex.right _ m

/-! ## Controls -/

instance (s : Queue D) (e : Event) : Decidable (s.can e) := by cases e <;> simp only [Queue.can] <;> infer_instance

/-- These events one after the other, if each can happen. -/
def goes (r : Keeps) (disk : Nat → D) : List Event → Queue D → Option (Queue D)
  | [], s => some s
  | e :: es, s => if s.can e then goes r disk es (s.act r disk e) else none

theorem goes_reaches {r : Keeps} {disk : Nat → D} : ∀ (es : List Event) {s s' : Queue D}, Reached r disk s → goes r disk es s = some s' → Reached r disk s'
  | [], _, _, h, e => by simp only [goes, Option.some.injEq] at e; exact e ▸ h
  | e :: es, s, _, h, g => by
    simp only [goes] at g; split at g
    · next can => exact goes_reaches es (.goes_on e h can) g
    · exact absurd g (by simp)

/-- A worker for the file 0, which has imported at 2. -/
def oneWorker : List Event := [.comes 0 (some 7), .starts 0, .imported 0]

/-- **Control.** Another file comes at 3, as the disk has changed, and is checked by that worker: if its answer counted at once it would be by what was there before. -/
def anOldAnswer : List Event := oneWorker ++ [.comes 1 (some 7), .gives 0 1, .begins 0 1, .checks 0 1]
theorem bug_an_old_answer_counts : ((goes { waits := false } (fun t => decide (3 ≤ t)) anOldAnswer {}).map fun s => (s.answers, s.came 1)) = some ([(1, some false)], 3) := by decide

/-- **Control.** The worker has looked at 7, and says so later. The disk has changed meanwhile, and the file 2 has come: if the yes counted for it as well its answer would be by what was there before. -/
def anOldYes : List Event := oneWorker ++ [.comes 1 (some 7), .gives 0 1, .begins 0 1, .asks 0, .looks 0, .comes 2 (some 7), .gives 0 2, .begins 0 2, .checks 0 2, .stillSo 0]
theorem bug_an_old_yes_counts : ((goes { byTheQuestion := false } (fun t => decide (8 ≤ t)) anOldYes {}).map fun s => (s.answers, s.came 2)) = some ([(2, some false)], 8) := by decide
/-- With both rules neither answer counts yet. -/
theorem no_old_answer_counts : (goes {} (fun t => decide (3 ≤ t)) anOldAnswer {}).map (·.answers) = some [] ∧ (goes {} (fun t => decide (8 ≤ t)) anOldYes {}).map (·.answers) = some [] := by decide

#print axioms answers_are_of_the_file_s_time
#print axioms each_has_one_answer
#print axioms nothing_stands_still
#print axioms it_ends
#print axioms bug_an_old_answer_counts
#print axioms bug_an_old_yes_counts
#print axioms no_old_answer_counts

end CheckedAsTheyCome
