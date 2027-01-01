/-!
# A run ahead of its turn is the one that its turn would have (`ports/slean-lake/src/build/early.rs`, spec 031 FR151)

What an executable `needs` is made before anything of the executable, so its root's `lean` waits for all of it. slean's Lake runs that `lean` while it waits, aside, and nobody hears of it. As the root's own turn
comes, behind its needs, Lake does all that it does up to where it would start `lean`: there it takes that run's result, or starts `lean` as ever.

**What is to be shown,** whatever the needs write meanwhile, and whenever the run begins, ends, or is told to leave:

* `taken_is_the_turns_own`: a run that was given what `lean` would be given at the turn, and each of whose questions has the same answer then as it got, has the result that `lean` has at the turn;
* `taken_once`: it's taken once at most, and only at the turn. What the module has is that run's result or the one of its own `lean`, never of both;
* `nothing_is_left`: as the build ends, or the turn takes another way, the file that the run has written is gone, whatever it was at in that moment.

That a run does nothing outside until it's taken is proofs/CheckedBesideOthers.lean (`nothing_is_done_outside`): it leaves before it changes anything outside, and before any code of its file's own runs. What it
prints lies in files that Lake alone has.

The controls: without the questions a run is taken that has read a file which a need writes after that (`bug_nobody_asks_again`); and a run that's told to leave while it writes its file leaves that behind, if nobody
waits for its end (`bug_nobody_waits`).

**Taken as given:**
* What a run is given: the program, its arguments, its variables, its setup, and its source, and of each module that it imports the pack that this build's traces name (`Given`, `Names::are`, spec 017 FR88).
  Its working directory and what else a process has are one process's here: the same for both.
* That its record has every question that a program put to what's outside Lean, or says that nobody can say it (`Record::whole`; proofs/ChangedNames.lean, `Record.noted`). One that was asked twice with two answers
  is of the latter kind.
* That the answers stay as they are from the moment when they're asked again until this `lean` would have asked: that's one moment here. Who writes a file while a build reads it gets this or that with stock Lake, too.

| here | in the code | as read |
|---|---|---|
| `Run`, `given`: the command that the run and the turn each have | `ports/slean-lake/src/build/actions.rs` `command_of` | `4be4e1c6` |
| the same: compared, without the name that the pack is written by | `ports/slean-lake/src/build/early.rs` `By::of` | `82754634` |
| the same: the setup, by what its text says, which is what `lean` has of it (proofs/SetupInMemory.lean) | `ports/slean-lake/src/build/actions.rs` `setup_text` | `d45d9068` |
| `right`: all that's asked at the turn before the result is taken | `ports/slean-lake/src/build/early.rs` `Turn::takes` | `818db0de` |
| the same: each question once more | `ports/slean-lake/src/build/kept.rs` `moved` | `e406a542` |
| `Act.begins`, `Act.writes`, `Act.ends` | `ports/slean-lake/src/build/early.rs` `Early::runs` | `40ee5393` |
| the same: that it has written nothing where it left | `engines/slean-rt-core/src/runs.rs` `asks_to_write_its_result` | `ae86b5b2` |
| the same: from there on nobody else ends it | `engines/slean-rt-core/src/session.rs` `writes_its_own` | `821a2420` |
| the same: it can be told to leave until then, and leaves by itself at any time | `engines/slean-rt-core/src/session.rs` `Session::leaves_from` | `242a91eb` |
| `Act.nobody` | `ports/slean-lake/src/build/early.rs` `Early::ends` | `7919c31d` |
| `Act.turn`, once it doesn't go | `ports/slean-lake/src/build/early.rs` `Early::takes` | `9b7f97fa` |
| the same, and `atRest`: somebody waits for its end | `ports/slean-lake/src/build/early.rs` `Early::at_rest` | `c223a5a1` |
| the turn comes once | `ports/slean-lake/src/build/early.rs` `comes` | `7e0037d0` |
| the build's end | `ports/slean-lake/src/build/early.rs` `ends` | `4940f265` |
| which roots run early, and that nothing of them is in the build's store | `ports/slean-lake/src/build/early.rs` `begins` | `3f29cf26` |
| the same, once their imports are there | `ports/slean-lake/src/build/early.rs` `prepares` | `a805b8d4` |
| the same: only one that `lean` runs for in any case | `ports/slean-lake/src/build/kept.rs` `runs_for_sure` | `f7696115` |
-/

namespace RunBeforeItsTurn

/-! ## What a run gives -/

/-- What `lean` does with what it's given: it asks something outside, and goes on by the answer, until it has its result. -/
inductive Run (Q A R : Type) where
  | done (r : R)
  | ask (q : Q) (next : A → Run Q A R)

variable {Q A R G : Type}

/-- Its result where each question has the answer that `w` gives. -/
def Run.result (w : Q → A) : Run Q A R → R
  | .done r => r
  | .ask q next => (next (w q)).result w

/-- A run that goes on while others change what's outside: each question was asked at a moment of its own, and `record` has them all with the answers that it got. -/
inductive Went (w : Nat → Q → A) : Run Q A R → List (Q × A) → R → Prop where
  | done (r : R) : Went w (.done r) [] r
  | ask {q next record r} (t : Nat) (h : Went w (next (w t q)) record r) : Went w (.ask q next) ((q, w t q) :: record) r

/-- **A run that was given the same, and that would get the same answers now, has the result that `lean` would have now.** -/
theorem taken_is_the_turns_own (lean : G → Run Q A R) {given given' : G} {w : Nat → Q → A} {now : Nat} {record : List (Q × A)} {r : R}
    (early : Went w (lean given) record r) (same : given = given') (asked_again : ∀ qa ∈ record, w now qa.1 = qa.2) :
    r = (lean given').result (w now) := by
  subst same
  generalize lean given = one at early
  induction early with
  | done r => rfl
  | @ask q next record r t _ ih =>
    have now_too : w now q = w t q := asked_again (q, w t q) (by simp)
    rw [Run.result, now_too]
    exact ih fun qa h => asked_again qa (List.mem_cons_of_mem _ h)

/-- A run that reads one file, which a need writes at the moment 1: early, at 0, it had something else. -/
theorem bug_nobody_asks_again : ∃ (lean : Unit → Run Unit Nat Nat) (w : Nat → Unit → Nat) (record : List (Unit × Nat)) (r : Nat),
    Went w (lean ()) record r ∧ r ≠ (lean ()).result (w 1) :=
  ⟨fun _ => .ask () .done, fun t _ => t, [((), 0)], 0, .ask 0 (.done _), by simp [Run.result]⟩

/-! ## Who has it -/

/-- `State`: where a run is. -/
inductive At (R : Type) where
  | waits
  | goes (wanted : Bool)
  /-- It's through: with a result, whose file is there, or without. -/
  | done (r : Option R)
  | over

structure World (R : Type) where
  at_ : At R := .waits
  /-- The file that it has written under a name of its own is there. -/
  file : Bool := false
  /-- What was put in the module's place, each time. -/
  put : List R := []

inductive Act (R : Type) where
  /-- It has a slot. -/
  | begins
  | writes
  /-- It's through, has left, or panicked. -/
  | ends (r : Option R)
  /-- The module's turn: `right` if all is the same now. It waits for one that goes: no step before that's over. -/
  | turn (right : Bool)
  /-- Nobody wants it any more: the turn has another result, or the build is over. -/
  | nobody

def World.act (s : World R) : Act R → World R
  | .begins => match s.at_ with
    | .waits => { s with at_ := .goes true }
    | _ => s
  | .writes => match s.at_ with
    | .goes _ => { s with file := true }
    | _ => s
  | .ends r => match s.at_ with
    | .goes true => { s with at_ := .done r, file := s.file && r.isSome }
    | .goes false => { s with at_ := .over, file := false }
    | _ => s
  | .turn right => match s.at_ with
    | .goes _ => s
    | .done (some r) => { at_ := .over, file := false, put := if right then r :: s.put else s.put }
    | _ => { s with at_ := .over }
  | .nobody => match s.at_ with
    | .goes _ => { s with at_ := .goes false }
    | _ => { s with at_ := .over, file := false }

def run (s : World R) (acts : List (Act R)) : World R := acts.foldl World.act s

/-- What holds at every moment. -/
structure Right (s : World R) : Prop where
  file : s.file = true → (∃ b, s.at_ = .goes b) ∨ ∃ r, s.at_ = .done (some r)
  once : s.put.length ≤ 1
  put : s.put ≠ [] → s.at_ = .over

theorem act_right {s : World R} (h : Right s) (a : Act R) : Right (s.act a) := by
  obtain ⟨file, once, put⟩ := h
  have empty : s.at_ ≠ .over → s.put = [] := fun ne => Classical.byContradiction fun some => ne (put some)
  rcases s with ⟨at_, f, p⟩
  cases a with
  | begins => cases at_ <;> constructor <;> simp_all [World.act]
  | writes => cases at_ <;> constructor <;> simp_all [World.act]
  | ends r =>
    cases at_ with
    | goes b => cases b <;> cases r <;> constructor <;> simp_all [World.act]
    | _ => constructor <;> simp_all [World.act]
  | turn right =>
    cases at_ with
    | done r => cases r <;> cases right <;> constructor <;> simp_all [World.act]
    | _ => constructor <;> simp_all [World.act]
  | nobody => cases at_ <;> constructor <;> simp_all [World.act]

theorem right (acts : List (Act R)) : Right (run ({} : World R) acts) := by
  have go : ∀ (acts : List (Act R)) (s : World R), Right s → Right (run s acts) := by
    intro acts
    induction acts with
    | nil => exact fun _ h => h
    | cons a acts ih => exact fun s h => ih (s.act a) (act_right h a)
  exact go acts {} ⟨by simp, by simp, by simp⟩

/-- **It's taken once at most:** whatever happens in which order, nothing is put in the module's place twice. -/
theorem taken_once (acts : List (Act R)) : (run ({} : World R) acts).put.length ≤ 1 := (right acts).once

/-- Whoever waits until it doesn't go. -/
def atRest (s : World R) : Prop := ∀ b, s.at_ ≠ .goes b

/-- The steps of the run itself, which are all that comes behind the build's end: it has no slot by then, or goes on to its end. -/
def itsOwn : Act R → Prop
  | .begins | .writes | .ends _ => True
  | _ => False

/-- Once nobody wants it, it's over or goes with nobody to want it, and stays so. -/
def Unwanted (s : World R) : Prop := s.at_ = .over ∧ s.file = false ∨ s.at_ = .goes false

theorem unwanted_stays {s : World R} (h : Unwanted s) {a : Act R} (own : itsOwn a) : Unwanted (s.act a) := by
  rcases s with ⟨at_, f, p⟩
  rcases h with ⟨h, g⟩ | h <;> cases a <;> simp_all [World.act, Unwanted, itsOwn]

/-- **Nothing of it is left:** once the build has said that nobody wants it, and it's at rest, its file is gone, and it doesn't begin any more. -/
theorem nothing_is_left (before after : List (Act R)) (own : ∀ a ∈ after, itsOwn a)
    (rest : atRest (run (run ({} : World R) (before ++ [.nobody])) after)) :
    let s := run (run ({} : World R) (before ++ [.nobody])) after
    s.file = false ∧ s.at_ = .over := by
  have told : Unwanted (run ({} : World R) (before ++ [.nobody])) := by
    simp only [run, List.foldl_append, List.foldl_cons, List.foldl_nil]
    generalize List.foldl World.act {} before = s
    rcases s with ⟨at_, f, p⟩
    cases at_ <;> simp [World.act, Unwanted]
  have go : ∀ (acts : List (Act R)) (s : World R), (∀ a ∈ acts, itsOwn a) → Unwanted s → Unwanted (run s acts) := by
    intro acts
    induction acts with
    | nil => exact fun _ _ h => h
    | cons a acts ih => exact fun s own h => ih (s.act a) (fun b m => own b (by simp [m])) (unwanted_stays h (own a (by simp)))
  rcases go after _ own told with ⟨a, b⟩ | goes
  · exact ⟨b, a⟩
  · exact absurd goes (rest false)

/-- Who doesn't wait for its end leaves what it writes just then. -/
theorem bug_nobody_waits : (run ({} : World Nat) [.begins, .nobody, .writes]).file = true := rfl

/-- And one that's taken is, as it stands there. -/
example : (run ({} : World Nat) [.begins, .writes, .ends (some 7), .turn true, .nobody]).put = [7] := rfl
example : (run ({} : World Nat) [.begins, .writes, .ends (some 7), .turn false, .nobody]).put = [] := rfl

#print axioms taken_is_the_turns_own
#print axioms taken_once
#print axioms nothing_is_left
#print axioms bug_nobody_asks_again
#print axioms bug_nobody_waits

end RunBeforeItsTurn
