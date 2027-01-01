/-!
# What runs of a session is counted in one word (`engines/slean-rt-core/src/session.rs`, spec 044 FR39)

A session counts its tasks that are queued or run, and knows whether it has ended, whether its thread goes on after that, whether that thread is done with it, whether
the system has refused it one, and whether it's over: nothing of it runs any more, and nothing ever will. The first five were fields behind a lock, which each task took
twice. Now they're one word, and each task changes it twice, by one step of the processor each time. Two things were done with that lock held and come after the step
now: whether the session is among those that are left over (`LEFT_OVER`), and that whoever waits for its tasks looks again.

**Over.** One of the session's tasks may wait in the list of another session's, whose end lets it run at any moment. Whoever let go of what an ended session holds had to
know that none does, and took the locks of all tasks there are for that. Now one step of the same word says that it's over, if nothing of it runs at that moment. One
thread alone takes that step, gives up the tasks that wait, one by one, and lets go of what the session holds. Whoever finds later that one of them could run is told by
the word that he comes too late: that task never runs.

**What is to be shown,** for any number of threads and whatever each does between two steps of another one:

* each function makes of the word what it made of the fields, and answers the same (`word_queued` to `word_isLeft`). As it's one step, what threads do to it at the
  same moment is done one after the other, as with the lock;
* once nothing of a session runs (it has ended, its thread doesn't go on, no task is counted), it's over, or somebody was told and is about to say so
  (`it_is_let_go_of`);
* what it holds is let go of once, only where nothing of it runs, and nothing of it runs at any later moment (`nobody_lets_go_before`, `it_stays_over`);
* once all who changed something have said so, the session is counted as left over exactly if it has ended and something of it runs (`left_over_is_right`); whoever has
  queued a task of a session that has ended finds it counted from then on, for as long as that task isn't over, and so does whoever has ended the session, for each task
  that he found there (`whoever_has_said_so_finds_it_counted`); and the number never goes below what the other sessions add to it (`over_is_right`);
* nobody sleeps who waits for a session of which nothing runs, or for which a thread was refused, once all who have changed something have said so and told him
  (`nobody_waits_for_nothing`).

**Taken as given:** that whoever has something to say or to look for gets to it.

**Not here:** a session with a thread that's stopped for good in it (`State::stuck`), of which nothing is let go: that never went by the lock. And that a task is
counted before anybody can run it, and until it's over, and that one that comes too late isn't handed on: that's the callers' (`TaskOwnership.lean`).

| here | in the code | as read |
|---|---|---|
| `word_ended`, `word_goesOn`, `word_isOver`, `word_refused`, `word_served`, `word_over` | `engines/slean-rt-core/src/session.rs` `Life::changes` | `9915b254` |
| `word` | `engines/slean-rt-core/src/session.rs` `Life::is` | `85a492b9` |
| `word_queued`, `word_is_over`, `Step.queued`, `queuedMine`, `tooLate`, `takenBack` | `engines/slean-rt-core/src/session.rs` `Session::task_queued` | `54d33797` |
| `Step.queued` where it hasn't ended, then `Step.ran`: whoever tells it to leave counts as one of its tasks meanwhile | `engines/slean-rt-core/src/session.rs` `Session::is_told_to_leave` | `2bb1c149` |
| `word_ran`, `word_isLast`, `Step.ran`, `ranMine` | `engines/slean-rt-core/src/session.rs` `Session::task_ran` | `e71770fd` |
| `word_ended`, `Step.ends`, `endsMine` | `engines/slean-rt-core/src/session.rs` `Session::set_ended` | `a2230816` |
| `Step.ends`, `endsMine`, `hasLooked` | `engines/slean-rt-core/src/task.rs` `end_session` | `4a4f3017` |
| `word_isAllOver`, `Step.hasLooked` | `engines/slean-rt-core/src/session.rs` `Session::all_over` | `d603d64c` |
| `word_over`, `Step.release` | `engines/slean-rt-core/src/session.rs` `Session::release` | `40fe72b0` |
| `word_isActive`, `Step.looks` | `engines/slean-rt-core/src/session.rs` `Session::active` | `0d239c1c` |
| `word_has_ended` | `engines/slean-rt-core/src/session.rs` `Session::has_ended` | `4bee9d7b` |
| `ENDED` | `engines/slean-rt-core/src/session.rs` `ENDED` | `3c2edf1d` |
| `RUNS_ON` | `engines/slean-rt-core/src/session.rs` `RUNS_ON` | `b642c7f8` |
| `DONE` | `engines/slean-rt-core/src/session.rs` `DONE` | `6293f563` |
| `REFUSED` | `engines/slean-rt-core/src/session.rs` `REFUSED` | `01974a29` |
| `OVER` | `engines/slean-rt-core/src/session.rs` `OVER` | `253c0287` |
| `A_TASK` | `engines/slean-rt-core/src/session.rs` `A_TASK` | `978d7847` |
| `word_goesOn`, `Step.goesOn` | `engines/slean-rt-core/src/session.rs` `Session::end_without_its_thread` | `d8390c61` |
| `word_isOver`, `Step.isOver` | `engines/slean-rt-core/src/session.rs` `Session::run_over` | `ed3a85cf` |
| `word_isLeft`, `Step.says`, `saysMine`, `tells` | `engines/slean-rt-core/src/session.rs` `Session::says_what_is_left` | `29d439ed` |
| `word_refused`, `Step.refused` | `engines/slean-rt-core/src/session.rs` `Work::is_refused` | `2918296c` |
| `word_served`, `Step.sees`, `serves`, `looks`, `sleeps`, `wakes` | `engines/slean-rt-core/src/session.rs` `Session::is_idle_within` | `be8c96eb` |
-/

namespace LifeInOneWord

/-- The fields, as they were behind the lock, and whether it's over. -/
structure Fields where
  active : Nat := 0
  over : Bool := false
  refused : Bool := false
  done : Bool := false
  runsOn : Bool := false
  ended : Bool := false

/-- It has ended, and nothing of it runs any more. -/
def Fields.nothingRuns (f : Fields) : Bool := f.ended && !f.runsOn && f.active == 0

/-- `all_over`. (What the word counts once it's over says nothing.) -/
def Fields.isAllOver (f : Fields) : Bool := f.over || f.nothingRuns

/-- `active`. -/
def Fields.isActive (f : Fields) : Bool := !f.over && decide (0 < f.active)

/-- It's left over. -/
def Fields.isLeft (f : Fields) : Bool := f.ended && f.isActive

/-! ## The word -/

abbrev ENDED : BitVec 64 := 1
abbrev RUNS_ON : BitVec 64 := 2
abbrev DONE : BitVec 64 := 4
abbrev REFUSED : BitVec 64 := 8
abbrev OVER : BitVec 64 := 16
abbrev A_TASK : BitVec 64 := 32

/-- All of them in one: the tasks, and below them five bits. (There's room for 2^59 tasks: more fit into no memory.) -/
def Fields.flags (f : Fields) : BitVec 5 :=
  (if f.over then 16 else 0) ||| (if f.refused then 8 else 0) ||| (if f.done then 4 else 0) ||| (if f.runsOn then 2 else 0) ||| (if f.ended then 1 else 0)

def word (f : Fields) : BitVec 64 := BitVec.ofNat 59 f.active ++ f.flags

/-- What a step does with the bits below: `|= m`, `& m`, `&= !m`. -/
theorem or_low (a : BitVec 59) (x m : BitVec 5) : (a ++ x) ||| (0#59 ++ m) = a ++ (x ||| m) := by rw [BitVec.or_append, BitVec.or_zero]
theorem and_low (a : BitVec 59) (x m : BitVec 5) : (a ++ x) &&& (0#59 ++ m) = 0#59 ++ (x &&& m) := by rw [BitVec.and_append, BitVec.and_zero]
theorem and_not_low (a : BitVec 59) (x m : BitVec 5) : (a ++ x) &&& ~~~(0#59 ++ m) = a ++ (x &&& ~~~m) := by
  rw [BitVec.not_append, BitVec.and_append, BitVec.not_zero, BitVec.and_allOnes]

/-- Lean's library has it (`BitVec.toNat_append_eq_mul_add`) from v4.36 on. -/
theorem toNat_append_eq_mul_add {m n : Nat} (x : BitVec m) (y : BitVec n) : (x ++ y).toNat = x.toNat * 2 ^ n + y.toNat := by
  rw [BitVec.toNat_append, ← Nat.shiftLeft_add_eq_or_of_lt y.isLt, Nat.shiftLeft_eq]

theorem low_eq (x y : BitVec 5) : 0#59 ++ x = (0#59 ++ y : BitVec 64) ↔ x = y := by
  constructor
  · intro h
    have h := congrArg BitVec.toNat h
    rw [toNat_append_eq_mul_add, toNat_append_eq_mul_add] at h
    exact BitVec.eq_of_toNat_eq (by simpa using h)
  · rintro rfl; rfl

theorem toNat_word (f : Fields) (h : f.active < 2 ^ 59) : (word f).toNat = 32 * f.active + f.flags.toNat := by
  unfold word
  rw [toNat_append_eq_mul_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt h]; omega

theorem toNat_A_TASK : A_TASK.toNat = 32 := rfl

/-- `was < A_TASK`: none is counted. -/
theorem none_counted (f : Fields) (h : f.active < 2 ^ 59) : word f < A_TASK ↔ f.active = 0 := by
  have := f.flags.isLt
  rw [BitVec.lt_def, toNat_word f h, toNat_A_TASK]
  omega

/-- `was / A_TASK`: how many are. -/
theorem how_many (f : Fields) (h : f.active < 2 ^ 59) : (word f / A_TASK).toNat = f.active := by
  have := f.flags.isLt
  rw [BitVec.toNat_udiv, toNat_word f h, toNat_A_TASK]
  omega

/-- `task_queued`. -/
theorem word_queued (f : Fields) (h : f.active + 1 < 2 ^ 59) : word f + A_TASK = word { f with active := f.active + 1 } := by
  apply BitVec.eq_of_toNat_eq
  have := f.flags.isLt
  rw [BitVec.toNat_add, toNat_word f (by omega), toNat_word { f with active := f.active + 1 } h, toNat_A_TASK]
  have : ({ f with active := f.active + 1 } : Fields).flags = f.flags := rfl
  rw [this]
  dsimp only
  omega

/-- `task_ran`, and `task_queued` of a session that's over, which takes back what it has just added. -/
theorem word_ran (f : Fields) (n : Nat) (a : f.active = n + 1) (h : f.active < 2 ^ 59) : word f - A_TASK = word { f with active := n } := by
  have := word_queued { f with active := n } (by dsimp only; omega)
  dsimp only at this
  have e : f = { f with active := n + 1 } := by rw [← a]
  rw [e, ← this, BitVec.add_sub_cancel]

/-- `was & ENDED`. -/
theorem word_has_ended (f : Fields) : word f &&& ENDED = 0 ↔ f.ended = false := by
  rw [word, show ENDED = 0#59 ++ 1#5 from rfl, show (0 : BitVec 64) = 0#59 ++ 0#5 from rfl, and_low, low_eq]
  rcases f with ⟨_, _ | _, _ | _, _ | _, _ | _, _ | _⟩ <;> simp [Fields.flags]

/-- `was & OVER`. -/
theorem word_is_over (f : Fields) : word f &&& OVER = 0 ↔ f.over = false := by
  rw [word, show OVER = 0#59 ++ 16#5 from rfl, show (0 : BitVec 64) = 0#59 ++ 0#5 from rfl, and_low, low_eq]
  rcases f with ⟨_, _ | _, _ | _, _ | _, _ | _, _ | _⟩ <;> simp [Fields.flags]

/-- `set_ended`. -/
theorem word_ended (f : Fields) : word f ||| ENDED = word { f with ended := true } := by
  rw [word, word, show ENDED = 0#59 ++ 1#5 from rfl, or_low]
  rcases f with ⟨_, _ | _, _ | _, _ | _, _ | _, _ | _⟩ <;> simp [Fields.flags]

/-- `is_refused`. -/
theorem word_refused (f : Fields) : word f ||| REFUSED = word { f with refused := true } := by
  rw [word, word, show REFUSED = 0#59 ++ 8#5 from rfl, or_low]
  rcases f with ⟨_, _ | _, _ | _, _ | _, _ | _, _ | _⟩ <;> simp [Fields.flags]

/-- `is_idle_within`: whoever waits does what nobody comes for, and has to only once. -/
theorem word_served (f : Fields) : word f &&& ~~~REFUSED = word { f with refused := false } ∧ (word f &&& REFUSED = 0 ↔ f.refused = false) := by
  constructor
  · rw [word, word, show REFUSED = 0#59 ++ 8#5 from rfl, and_not_low]
    rcases f with ⟨_, _ | _, _ | _, _ | _, _ | _, _ | _⟩ <;> simp [Fields.flags]
  · rw [word, show REFUSED = 0#59 ++ 8#5 from rfl, show (0 : BitVec 64) = 0#59 ++ 0#5 from rfl, and_low, low_eq]
    rcases f with ⟨_, _ | _, _ | _, _ | _, _ | _, _ | _⟩ <;> simp [Fields.flags]

/-- `end_without_its_thread`: that thread goes on, unless it's done, or the session has ended. -/
theorem word_goesOn (f : Fields) :
    (if word f &&& (ENDED ||| DONE) = 0 then word f ||| RUNS_ON else word f) = word { f with runsOn := f.runsOn || (!f.ended && !f.done) } := by
  have a : word f &&& (ENDED ||| DONE) = 0 ↔ (f.ended || f.done) = false := by
    rw [word, show ENDED ||| DONE = 0#59 ++ 5#5 from rfl, show (0 : BitVec 64) = 0#59 ++ 0#5 from rfl, and_low, low_eq]
    rcases f with ⟨_, _ | _, _ | _, _ | _, _ | _, _ | _⟩ <;> simp [Fields.flags]
  split
  · rename_i h
    rw [a] at h
    rw [word, word, show RUNS_ON = 0#59 ++ 2#5 from rfl, or_low]
    rcases f with ⟨_, _ | _, _ | _, _ | _, _ | _, _ | _⟩ <;> simp [Fields.flags] at h ⊢
  · rename_i h
    rw [a] at h
    rcases f with ⟨_, _ | _, _ | _, _ | _, _ | _, _ | _⟩ <;> simp [Fields.flags, word] at h ⊢

/-- `run_over`, and what it answers. -/
theorem word_isOver (f : Fields) (h : f.active < 2 ^ 59) :
    (word f ||| DONE) &&& ~~~RUNS_ON = word { f with done := true, runsOn := false } ∧
    (word f &&& (ENDED ||| RUNS_ON) = ENDED ||| RUNS_ON ∧ word f < A_TASK ↔ (f.runsOn && f.ended) = true ∧ f.active = 0) := by
  constructor
  · rw [word, word, show DONE = 0#59 ++ 4#5 from rfl, show RUNS_ON = 0#59 ++ 2#5 from rfl, or_low, and_not_low]
    rcases f with ⟨_, _ | _, _ | _, _ | _, _ | _, _ | _⟩ <;> simp [Fields.flags]
  · rw [none_counted f h, word, show ENDED ||| RUNS_ON = 0#59 ++ 3#5 from rfl, and_low, low_eq]
    rcases f with ⟨_, _ | _, _ | _, _ | _, _ | _, _ | _⟩ <;> simp [Fields.flags]

/-- `task_ran`'s answer: this was the last one, of a session of which nothing runs then. -/
theorem word_isLast (f : Fields) (h : f.active < 2 ^ 59) :
    (word f < A_TASK ∧ word f &&& (ENDED ||| RUNS_ON) = ENDED) ↔ f.nothingRuns = true := by
  rw [none_counted f h, word, show ENDED ||| RUNS_ON = 0#59 ++ 3#5 from rfl, show ENDED = 0#59 ++ 1#5 from rfl, and_low, low_eq]
  rcases f with ⟨_, _ | _, _ | _, _ | _, _ | _, _ | _⟩ <;> simp [Fields.flags, Fields.nothingRuns]

/-- `all_over`, asked by whoever has ended it. -/
theorem word_isAllOver (f : Fields) (h : f.active < 2 ^ 59) (e : f.ended = true) :
    (word f &&& OVER ≠ 0 ∨ word f < A_TASK ∧ word f &&& RUNS_ON = 0) ↔ f.isAllOver = true := by
  rw [ne_eq, word_is_over, none_counted f h, word, show RUNS_ON = 0#59 ++ 2#5 from rfl, show (0 : BitVec 64) = 0#59 ++ 0#5 from rfl, and_low, low_eq]
  rcases f with ⟨_, _ | _, _ | _, _ | _, _ | _, _ | _⟩ <;> cases e <;> simp [Fields.flags, Fields.isAllOver, Fields.nothingRuns]

/-- `release`: what it asks, and the step that it takes if that's so. -/
theorem word_over (f : Fields) (h : f.active < 2 ^ 59) :
    word f ||| OVER = word { f with over := true } ∧
    ((word f < A_TASK ∧ word f &&& (ENDED ||| RUNS_ON ||| OVER) = ENDED) ↔ f.nothingRuns = true ∧ f.over = false) := by
  constructor
  · rw [word, word, show OVER = 0#59 ++ 16#5 from rfl, or_low]
    rcases f with ⟨_, _ | _, _ | _, _ | _, _ | _, _ | _⟩ <;> simp [Fields.flags]
  · rw [none_counted f h, word, show ENDED ||| RUNS_ON ||| OVER = 0#59 ++ 19#5 from rfl, show ENDED = 0#59 ++ 1#5 from rfl, and_low, low_eq]
    rcases f with ⟨_, _ | _, _ | _, _ | _, _ | _, _ | _⟩ <;> simp [Fields.flags, Fields.nothingRuns]

/-- `active`. -/
theorem word_isActive (f : Fields) (h : f.active < 2 ^ 59) : (word f &&& OVER = 0 ∧ ¬word f < A_TASK) ↔ f.isActive = true := by
  rw [word_is_over, none_counted f h]
  cases o : f.over <;> simp [Fields.isActive, o, Nat.pos_iff_ne_zero]

/-- `says_what_is_left`: whether it's left over. -/
theorem word_isLeft (f : Fields) (h : f.active < 2 ^ 59) : (word f &&& (ENDED ||| OVER) = ENDED ∧ ¬word f < A_TASK) ↔ f.isLeft = true := by
  rw [none_counted f h, word, show ENDED ||| OVER = 0#59 ++ 17#5 from rfl, show ENDED = 0#59 ++ 1#5 from rfl, and_low, low_eq]
  rcases f with ⟨_, _ | _, _ | _, _ | _, _ | _, _ | _⟩ <;> simp [Fields.flags, Fields.isLeft, Fields.isActive, Nat.pos_iff_ne_zero]

/-! ## What comes after the step -/

/-- What the code does so and not otherwise. -/
structure Rules where
  /-- Whoever says what's left has the lock then that the one who waits has from his look to his sleep. -/
  locks : Bool := true
  /-- Each task that's queued in a session that has ended is said, not the first one alone. -/
  each : Bool := true
  /-- A thread that goes on goes on, however often it's asked for that. -/
  keeps : Bool := true
  /-- Whoever was told to let go of what it holds asks once more whether nothing of it runs, in the step that says that it's over. -/
  asks : Bool := true

/-- One task and one thread, whichever: he has queued it after the session's end, and says so before he hands it on; or he has ended the session, and it was there. -/
inductive Mine where
  | none
  | queued
  | said
deriving DecidableEq

/-- Where the one is that waits for the session's tasks (`wait_idle`). -/
inductive Waits where
  | no
  /-- He's about to take the lock. -/
  | wants
  /-- He has it, and looks: then he has found something that runs, and then no thread that was refused. -/
  | looks
  | sawOne
  | willSleep
  | sleeps
  /-- Without the lock he does what nobody comes for. -/
  | serves
deriving DecidableEq

def Waits.hasLock : Waits → Bool
  | .looks | .sawOne | .willSleep => true
  | _ => false

structure State where
  f : Fields := {}
  /-- Those that have added a task of a session that was over by then, and have yet to take that back. -/
  late : Nat := 0
  /-- Those that were told to let go of what it holds, and have yet to say that it's over; and how often what it holds was let go of. -/
  releasers : Nat := 0
  letGo : Nat := 0
  /-- Those that have ended it and have yet to look whether that was the last thing. -/
  lookers : Nat := 0
  /-- Whether `LEFT_OVER` counts it, how many others that has, and the number itself. -/
  isCounted : Bool := false
  rest : Nat := 0
  over : Nat := 0
  /-- Those that have changed something and have yet to say so, and those that have said so and have yet to wake who waits. -/
  sayers : Nat := 0
  tells : Nat := 0
  mine : Mine := .none
  waits : Waits := .no

/-- One task less, and what `task_ran` answers: whoever's told so is about to `release`. -/
def State.oneLess (s : State) : State :=
  let f := { s.f with active := s.f.active - 1 }
  { s with f, releasers := s.releasers + (if f.nothingRuns then 1 else 0), sayers := s.sayers + if f.active = 0 then 1 else 0 }

/-- What `says_what_is_left` does with the lock held. -/
def State.counts (s : State) : State :=
  { s with
    isCounted := s.f.isLeft
    over := match s.isCounted, s.f.isLeft with
      | false, true => s.over + 1
      | true, false => s.over - 1
      | _, _ => s.over }

/-- One step of any thread. -/
inductive Step (r : Rules) : State → State → Prop
  /-- `task_queued`. -/
  | queued {s} (o : s.f.over = false) : Step r s { s with f := { s.f with active := s.f.active + 1 }, sayers := s.sayers + if s.f.ended then 1 else 0 }
  /-- The same, for the one that's followed here. -/
  | queuedMine {s} (m : s.mine = .none) (o : s.f.over = false) (e : s.f.ended = true) :
      Step r s { s with f := { s.f with active := s.f.active + 1 }, mine := if r.each || s.f.active == 0 then .queued else .said }
  /-- The same where it's over: that task isn't counted, and never runs. -/
  | tooLate {s} (o : s.f.over = true) : Step r s { s with f := { s.f with active := s.f.active + 1 }, late := s.late + 1 }
  | takenBack {s} (l : 0 < s.late) : Step r s { s with f := { s.f with active := s.f.active - 1 }, late := s.late - 1 }
  | saysMine {s} (m : s.mine = .queued) (l : r.locks = true → s.waits.hasLock = false) : Step r s { s.counts with mine := .said, tells := s.tells + 1 }
  /-- `task_ran`, of one that was counted. -/
  | ran {s} (a : s.late + (if s.mine = .none then 0 else 1) < s.f.active) : Step r s s.oneLess
  | ranMine {s} (m : s.mine = .said) : Step r s { s.oneLess with mine := .none }
  /-- `set_ended`. Whoever has ended it with nothing running looks again after that (`hasLooked`), and may in any case. -/
  | ends {s} (e : s.f.ended = false) (n : Nat) (l : s.f.active = 0 → 0 < n) :
      Step r s { s with f := { s.f with ended := true }, sayers := s.sayers + 1, lookers := s.lookers + n }
  /-- The same, by the one that's followed here, who has found that task there. It may be over before he has said so, and he says it all the same. -/
  | endsMine {s} (m : s.mine = .none) (e : s.f.ended = false) (a : 0 < s.f.active) (n : Nat) :
      Step r s { s with f := { s.f with ended := true }, mine := .queued, lookers := s.lookers + n }
  | ranBefore {s} (m : s.mine = .queued) : Step r s { s.oneLess with mine := .none, sayers := s.oneLess.sayers + 1 }
  | hasLooked {s} (l : 0 < s.lookers) : Step r s { s with lookers := s.lookers - 1, releasers := s.releasers + if s.f.isAllOver then 1 else 0 }
  | goesOn {s} : Step r s { s with f := { s.f with runsOn := (r.keeps && s.f.runsOn) || (!s.f.ended && !s.f.done) } }
  /-- `run_over`. (Unless it was the last thing the session is ended then, if that wasn't done: `ends`.) -/
  | isOver {s} : Step r s { s with
      f := { s.f with done := true, runsOn := false }, releasers := s.releasers + if s.f.runsOn && s.f.ended && s.f.active == 0 then 1 else 0 }
  /-- `release`: since he was told somebody may have let one of its tasks run, whose end tells again; and another one may have done it. -/
  | release {s} (l : 0 < s.releasers) : Step r s { s with
      f := { s.f with over := s.f.over || s.f.nothingRuns || !r.asks }, releasers := s.releasers - 1
      letGo := s.letGo + if !s.f.over && (s.f.nothingRuns || !r.asks) then 1 else 0 }
  | says {s} (a : 0 < s.sayers) (l : r.locks = true → s.waits.hasLock = false) : Step r s { s.counts with sayers := s.sayers - 1, tells := s.tells + 1 }
  | tells {s} (a : 0 < s.tells) : Step r s { s with tells := s.tells - 1, waits := if s.waits = .sleeps then .wants else s.waits }
  | refused {s} : Step r s { s with f := { s.f with refused := true }, sayers := s.sayers + 1 }
  /-- Other sessions. -/
  | othersMore {s} (n : Nat) : Step r s { s with rest := s.rest + n, over := s.over + n }
  | othersLess {s} (n : Nat) (h : n ≤ s.rest) : Step r s { s with rest := s.rest - n, over := s.over - n }
  /-- `is_idle_within`, from its first line on. -/
  | asks {s} (w : s.waits = .no) : Step r s { s with f := { s.f with refused := true }, waits := .wants }
  | takes {s} (w : s.waits = .wants ∨ s.waits = .serves) : Step r s { s with waits := .looks }
  | looks {s} (w : s.waits = .looks) : Step r s { s with waits := if s.f.isActive then .sawOne else .no }
  | serves {s} (w : s.waits = .sawOne) : Step r s { s with f := { s.f with refused := false }, waits := if s.f.refused then .serves else .willSleep }
  | sleeps {s} (w : s.waits = .willSleep) : Step r s { s with waits := .sleeps }
  /-- By itself, or since his time is over; and he may give up. -/
  | wakes {s} (w : s.waits = .sleeps) : Step r s { s with waits := .wants }
  | givesUp {s} (w : s.waits = .willSleep) : Step r s { s with waits := .no }

/-- Whatever threads do, in any order, from the session's start on. -/
inductive Comes (r : Rules) (rest : Nat) : State → Prop
  | start : Comes r rest { rest, over := rest }
  | step {s s'} : Comes r rest s → Step r s s' → Comes r rest s'

/-- Who lets go of what it holds. -/
structure LetsGo (s : State) : Prop where
  /-- Where nothing of it runs, it's over, or somebody was told, or has yet to look. -/
  isTold : s.f.nothingRuns = true → s.f.over = true ∨ 0 < s.releasers + s.lookers
  /-- Once it's over nothing of it runs: what's counted then are those that come too late. -/
  over : s.f.over = true → s.f.ended = true ∧ s.f.runsOn = false ∧ s.f.active = s.late
  late : s.f.over = false → s.late = 0
  once : s.letGo = if s.f.over then 1 else 0

/-- What `LEFT_OVER` counts. -/
structure Counts (s : State) : Prop where
  said : s.isCounted ≠ s.f.isLeft → 0 < s.sayers ∨ s.mine = .queued
  over : s.over = s.rest + if s.isCounted then 1 else 0
  mine : s.mine ≠ .none → s.f.isLeft = true
  mineSaid : s.mine = .said → s.isCounted = true

/-- Who waits. -/
structure Wakes (s : State) : Prop where
  looked : s.waits = .sawOne ∨ s.waits = .willSleep → s.f.isActive = false → 0 < s.sayers
  willSleep : s.waits = .willSleep → s.f.refused = true → 0 < s.sayers
  sleeps : s.waits = .sleeps → s.f.isActive = false ∨ s.f.refused = true → 0 < s.sayers + s.tells

attribute [local grind =] State.oneLess State.counts Fields.isAllOver Fields.nothingRuns Fields.isActive Fields.isLeft Waits.hasLock

theorem letsGo_step {s s' : State} (h : LetsGo s) (c : Counts s) (st : Step {} s s') : LetsGo s' := by
  obtain ⟨isTold, over, late, once⟩ := h
  have mine := c.mine
  cases st <;> constructor <;> grind

theorem counts_step {s s' : State} (h : Counts s) (l : LetsGo s) (st : Step {} s s') : Counts s' := by
  obtain ⟨said, over, mine, mineSaid⟩ := h
  have isOver := l.over
  have late := l.late
  cases st <;> constructor <;> grind

theorem wakes_step {s s' : State} (h : Wakes s) (l : LetsGo s) (c : Counts s) (st : Step {} s s') : Wakes s' := by
  obtain ⟨looked, willSleep, sleeps⟩ := h
  have isOver := l.over
  have late := l.late
  have mine := c.mine
  cases st <;> constructor <;> grind

structure Right (s : State) : Prop where
  letsGo : LetsGo s
  counts : Counts s
  wakes : Wakes s

/-- That's so at each moment. -/
theorem right {rest : Nat} {s : State} (h : Comes {} rest s) : Right s := by
  induction h with
  | start => refine ⟨⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩⟩ <;> simp [Fields.nothingRuns, Fields.isActive, Fields.isLeft]
  | step _ st h => exact ⟨letsGo_step h.letsGo h.counts st, counts_step h.counts h.letsGo st, wakes_step h.wakes h.letsGo h.counts st⟩

/-- **Theorem.** Once nothing of a session runs, it's over, or somebody was told to let go of what it holds and is about to, or has yet to look (whoever has ended it,
`all_over`). -/
theorem it_is_let_go_of {rest : Nat} {s : State} (h : Comes {} rest s) (o : s.f.nothingRuns = true) : s.f.over = true ∨ 0 < s.releasers + s.lookers :=
  (right h).letsGo.isTold o

/-- **Theorem.** What it holds is let go of once at the most, and nothing of it runs then: the session has ended, its thread doesn't go on, and all that the word counts
are tasks whose threads were told that they come too late, and which they are about to take back. So no task of it is at work, in a queue or being made. -/
theorem nobody_lets_go_before {rest : Nat} {s : State} (h : Comes {} rest s) :
    s.letGo ≤ 1 ∧ (0 < s.letGo → s.f.over = true ∧ s.f.ended = true ∧ s.f.runsOn = false ∧ s.f.active = s.late) := by
  have ⟨_, over, _, once⟩ := (right h).letsGo
  cases o : s.f.over <;> simp_all

/-- **Theorem.** And that's so from then on: a session that's over stays so, whatever anybody does. -/
theorem it_stays_over {r : Rules} {s s' : State} (st : Step r s s') (o : s.f.over = true) : s'.f.over = true := by
  cases st <;> simp_all [State.oneLess, State.counts]

/-- **Theorem.** Once all who have changed something have said so, it's counted as left over exactly if it has ended and something of it runs. -/
theorem left_over_is_right {rest : Nat} {s : State} (h : Comes {} rest s) (n : s.sayers = 0) (m : s.mine ≠ .queued) : s.isCounted = s.f.isLeft := by
  have := (right h).counts.said
  cases h' : decide (s.isCounted = s.f.isLeft) <;> simp_all

/-- **Theorem.** Whoever has queued a task of a session that has ended, and has said so, finds it counted, for as long as that task isn't over, whatever the others have
yet to say. So does whoever has ended it, for each task that he found there: he never waits for one that may have no end. -/
theorem whoever_has_said_so_finds_it_counted {rest : Nat} {s : State} (h : Comes {} rest s) (m : s.mine = .said) : 0 < s.over := by
  have := (right h).counts
  simp [this.over, this.mineSaid m]

/-- **Theorem.** What this session adds to the number is nothing or one, at each moment: so the number is never below what the others add, and none of its steps takes
from 0. -/
theorem over_is_right {rest : Nat} {s : State} (h : Comes {} rest s) : s.over = s.rest + if s.isCounted then 1 else 0 := (right h).counts.over

/-- **Theorem.** Whoever sleeps, though nothing of the session runs or a thread was refused, is about to be woken: somebody has yet to say it, or has said it and is
about to wake him. -/
theorem nobody_waits_for_nothing {rest : Nat} {s : State} (h : Comes {} rest s) (w : s.waits = .sleeps) (n : s.f.isActive = false ∨ s.f.refused = true) :
    0 < s.sayers + s.tells := (right h).wakes.sleeps w n

/-! ## Controls: each rule is needed -/

/-- **Control.** If whoever says it didn't take the lock that the waiting one has from his look to his sleep, that one would sleep for good beside a session of which
nothing runs. -/
theorem bug_without_the_lock : ∃ s, Comes { locks := false } 0 s ∧ s.waits = .sleeps ∧ s.f.active = 0 ∧ s.sayers + s.tells = 0 := by
  have h : Comes { locks := false } 0 { rest := 0, over := 0 } := .start
  have h := h.step (.queued rfl)
  have h := h.step (.asks rfl)
  have h := h.step (.takes (.inl rfl))
  have h := h.step (.looks rfl)
  have h := h.step (.serves rfl)
  have h := h.step (.takes (.inr rfl))
  have h := h.step (.looks rfl)
  have h := h.step (.serves rfl)
  -- the last task ends, and says so to nobody: he's about to sleep
  have h := h.step (.ran (by decide))
  have h := h.step (.says (by decide) (by intro h; cases h))
  have h := h.step (.tells (by decide))
  have h := h.step (.sleeps rfl)
  exact ⟨_, h, rfl, rfl, rfl⟩

/-- **Control.** If only the first task that's queued after the session's end were said, the one who has queued the second one could go on, and end the process, with
nothing counted yet. -/
theorem bug_only_the_first_says_it : ∃ s, Comes { each := false } 0 s ∧ s.mine = .said ∧ s.over = 0 := by
  have h : Comes { each := false } 0 { rest := 0, over := 0 } := .start
  have h := h.step (.ends rfl 1 (by decide))
  have h := h.step (.says (by decide) (by decide))
  have h := h.step (.queued rfl)
  have h := h.step (.queuedMine rfl rfl rfl)
  exact ⟨_, h, rfl, rfl⟩

/-- **Control.** The session's thread goes on, though it has ended without it. If a second one that asks for that took it back (as was written first), nothing would run
and nobody would be told: what it holds would stay for good. -/
theorem bug_a_thread_that_goes_on_is_forgotten : ∃ s, Comes { keeps := false } 0 s ∧ s.f.nothingRuns = true ∧ s.f.over = false ∧ s.releasers + s.lookers = 0 := by
  have h : Comes { keeps := false } 0 { rest := 0, over := 0 } := .start
  have h := h.step .goesOn
  have h := h.step (.ends rfl 1 (by decide))
  have h := h.step (.hasLooked (by decide))
  have h := h.step .goesOn
  exact ⟨_, h, rfl, rfl, rfl⟩

/-- **Control.** If whoever was told to let go of what a session holds didn't ask again, it could be over with one of its tasks at work: another session's task has let
that one run in between. -/
theorem bug_nobody_asks_again : ∃ s, Comes { asks := false } 0 s ∧ s.letGo = 1 ∧ s.late < s.f.active := by
  have h : Comes { asks := false } 0 { rest := 0, over := 0 } := .start
  have h := h.step (.ends rfl 1 (by decide))
  have h := h.step (.hasLooked (by decide))
  have h := h.step (.queued rfl)
  have h := h.step (.release (by decide))
  exact ⟨_, h, rfl, by decide⟩

#print axioms word_has_ended
#print axioms word_is_over
#print axioms none_counted
#print axioms how_many
#print axioms word_queued
#print axioms word_ran
#print axioms word_ended
#print axioms word_refused
#print axioms word_served
#print axioms word_goesOn
#print axioms word_isOver
#print axioms word_isLast
#print axioms word_isAllOver
#print axioms word_over
#print axioms word_isActive
#print axioms word_isLeft
#print axioms it_is_let_go_of
#print axioms nobody_lets_go_before
#print axioms it_stays_over
#print axioms left_over_is_right
#print axioms whoever_has_said_so_finds_it_counted
#print axioms over_is_right
#print axioms nobody_waits_for_nothing
#print axioms bug_without_the_lock
#print axioms bug_only_the_first_says_it
#print axioms bug_a_thread_that_goes_on_is_forgotten
#print axioms bug_nobody_asks_again
end LifeInOneWord
