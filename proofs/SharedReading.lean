/-!
# One reading of a module for all objects of a build (`engines/slean-ir/src/fileenv/modules.rs`, spec 015 FR107)

A module's object is made of what the files of thousands of modules say. Each object read them all by itself. Now it takes each
module as another object's job has read it, and once it's made, each of these files is asked what it is. If one is another than before
that reading, the object is made again, of what the files say now.

What has to hold: **the object is one that's made of the files alone**, by somebody who reads each file at some moment while the
object is made (`the_object_is_one_of_the_files`), whoever writes files meanwhile and whatever the other jobs do. So where no file changes
while an object is made, it's the object that everybody makes of these files (`the_object_is_the_files_object`).

## The model

At each moment a path *is* something (`FileId`: nothing, a directory, or a file by its place, its size and its times), and *holds*
something. Of what isn't there, and of a directory, that's all that anybody asks (the real path of one is a path of its own here). Work reads
paths one after the other, each chosen by what those before held: so does looking for a module and reading it (`Place::in_dir`,
`Place::read`, `Module::read`, and what's read of its files later), and so does all of an object's making. Nothing is said of what the work
does with what it reads. What's read through a file's mapping was read at the last moment when the path was that file.

Modules may be read before the making comes to them, many at once, each by a thread of its own: `Holds` asks of a reading that somebody has done it, by whomever and whenever, and `Took` that
each module that was taken is current when the object is made. Which modules are taken, and in which order, goes by the making alone.

| here | in the code | as read |
|---|---|---|
| the moment `since` | `engines/slean-ir/src/fileenv/modules.rs` `Modules::begin` | `8979d1f2` |
| `Holds`: somebody has read it, or whoever asks does; `Current` by the reading itself, where its `at` isn't before `since` | `engines/slean-ir/src/fileenv/modules.rs` `Modules::get` | `fe621760` |
| the same: what somebody has read, for one who won't read it himself | `engines/slean-ir/src/fileenv/modules.rs` `Modules::known` | `b79d00a3` |
| `work`: a module's reading, every file noted before it | `engines/slean-ir/src/fileenv/modules.rs` `Modules::module` | `042d472b` |
| `work`: which directory a package is in | `engines/slean-ir/src/fileenv/modules.rs` `Modules::dir` | `de44ecf9` |
| `noted`: what a path is, before it's asked for more | `engines/slean-ir/src/fileenv/modules.rs` `Asked::noted` | `9031ceb2` |
| `noted` | `engines/slean-ir/src/fileenv/modules.rs` `Noted::of` | `55aacfcf` |
| `tells` | `engines/slean-ir/src/fileenv/modules.rs` `Noted::shows` | `730a7afa` |
| `Current`: each path is still what it was | `engines/slean-ir/src/fileenv/modules.rs` `Noted::is_same` | `3f76facc` |
| `Current`: somebody has looked since, or does now | `engines/slean-ir/src/fileenv/modules.rs` `Modules::is_since` | `7897ffaa` |
| the same: whether what was read last will do for whoever asks; without a `since` he looks at the end (`Took`) | `engines/slean-ir/src/fileenv/modules.rs` `Modules::will_do` | `c734e49c` |
| `take`: a module that others have, or one that it reads itself | `engines/slean-ir/src/fileenv.rs` `FileEnv::add` | `088f25d5` |
| the same: those that nobody has read yet are read at once, by as many threads as are free, before the making comes to them | `engines/slean-ir/src/fileenv.rs` `FileEnv::reads_with_its_imports` | `65c97b13` |
| `take`: a package's directory | `engines/slean-ir/src/fileenv.rs` `FileEnv::dir_of` | `4f947370` |
| `Took`: each module that was taken is current at the end | `engines/slean-ir/src/fileenv.rs` `FileEnv::is_as_its_files` | `5d6befb1` |
| `making`; and again, where `Took` isn't so, each module `Current` as it's taken | `engines/slean-ir/src/exe_object.rs` `module_object_among` | `d3ded11d` |

## What's taken for granted

`World.changes_show`: where the system said of a file, when it was asked what's there, that a change will show, and the path is the same
later, then nothing changed in between. For a file on ext4, XFS and btrfs that's the kernel's word (spec 011 FR32): a change has a time that's
later than all before it, so what the path was doesn't come back. On other file systems it's so of a pack whose first 4 KiB are the same,
unless a program stores into it through a mapping (spec 011 FR33); a loose file isn't shared there. A pack that Lake writes its records
into holds the module that it held: its content id covers all else (spec 017 FR74). Left out is a directory that is moved away, has another
one in its place while one module of it is read, and is moved back.

Whoever shares his modules with nobody (`Modules::default`: a program's link, `lean --run`) reads the files himself, and is none of `Took`: he's in `Gives`.
He opens each pack once, and asks once whether a directory is there, when he first comes to it (`slean_pack::held::InOneGo`): so all that he reads of one of
these has one moment, which `Gives` allows as it allows any other between `since` and `now`.

An object's making asks one thing that no module says: whether the names of the C functions that it calls are free in the C compiler's
headers (spec 003 FR26). `making` is the making with these answers, and the same question is taken to have the same answer while an object
is made. (What a C compiler reads itself, for a module's C too, is in no trace.)

What of two readings an environment finds under a name is its own: `Declared::with_hash` leaves out all that it has no place for
(`FileEnv::places`, and `own_places` for what it has read itself).
-/

namespace SharedReading

variable {File Id Contents Module Reading Object R S : Type}

structure World (File Id Contents : Type) where
  /-- What a path is, at each moment. -/
  is : Nat → File → Id
  holds : Nat → File → Contents
  /-- Whether that's nothing, or a directory. -/
  noFile : Id → Prop
  that_is_all : ∀ f t t', noFile (is t f) → is t' f = is t f → holds t' f = holds t f
  /-- Whether the system says, asked at this moment, that a later change of the file shows in what it is. -/
  tells : Nat → File → Prop
  changes_show : ∀ f t t', ¬ noFile (is t f) → tells t f → is t' f = is t f → ∀ u, t ≤ u → u ≤ t' → holds u f = holds t' f

/-- Work that reads files, each chosen by what those before held. -/
inductive Work (File Contents R : Type) where
  | done (r : R)
  | read (f : File) (next : Contents → Work File Contents R)

/-- The work, and then what comes of its result. -/
def Work.andThen : Work File Contents R → (R → Work File Contents S) → Work File Contents S
  | .done r, k => k r
  | .read f next, k => .read f fun c => (next c).andThen k

/-- What the work comes to where the files hold `c`. -/
def Work.of (c : File → Contents) : Work File Contents R → R
  | .done r => r
  | .read f next => (next (c f)).of c

variable (w : World File Id Contents)

/-- The work has read these files, each at its moment, and came to `r`. -/
inductive Went : Work File Contents R → List (File × Nat) → R → Prop where
  | done (r : R) : Went (.done r) [] r
  | read {f next log r} (t : Nat) (h : Went (next (w.holds t f)) log r) : Went (.read f next) ((f, t) :: log) r

/-- What one may come to who does the work himself, and reads each file at a moment from `since` to `now`. -/
def Gives (since now : Nat) (work : Work File Contents R) (r : R) : Prop :=
  ∃ log, Went w work log r ∧ ∀ e ∈ log, since ≤ e.2 ∧ e.2 ≤ now

/-- What somebody has read, and keeps. -/
structure Kept (File R : Type) where
  /-- The files that were read, each with the moment. -/
  log : List (File × Nat)
  /-- When it was asked what each is. -/
  noted : File → Nat
  said : R

/-- It was read: by whomever, whenever. What was no file when it was noted has been asked nothing since, or is said not to tell. -/
structure Holds (work : Work File Contents R) (k : Kept File R) : Prop where
  went : Went w work k.log k.said
  before : ∀ e ∈ k.log, k.noted e.1 ≤ e.2
  no_file : ∀ e ∈ k.log, w.noFile (w.is (k.noted e.1) e.1) → w.tells (k.noted e.1) e.1 → e.2 = k.noted e.1

/-- Whoever began at `since` may take it by now: each file was read since, or was looked at since, after it was read, and was what it had been. -/
def Current (since now : Nat) (k : Kept File R) : Prop :=
  ∀ e ∈ k.log, e.2 ≤ now ∧ (since ≤ e.2 ∨
    w.tells (k.noted e.1) e.1 ∧ ∃ t, since ≤ t ∧ t ≤ now ∧ e.2 ≤ t ∧ w.is t e.1 = w.is (k.noted e.1) e.1)

theorem went_later {since now : Nat} {work : Work File Contents R} {log r} (h : Went w work log r)
    (c : ∀ e ∈ log, ∃ t, since ≤ t ∧ t ≤ now ∧ w.holds t e.1 = w.holds e.2 e.1) : Gives w since now work r := by
  induction h with
  | done r => exact ⟨[], .done r, by simp⟩
  | @read f next log r t _ ih =>
    obtain ⟨t', h1, h2, h3⟩ := c (f, t) (by simp)
    obtain ⟨log', went, all⟩ := ih fun e he => c e (List.mem_cons_of_mem _ he)
    refine ⟨(f, t') :: log', .read t' (h3 ▸ went), ?_⟩
    intro e he
    rcases List.mem_cons.mp he with rfl | he
    · exact ⟨h1, h2⟩
    · exact all e he

/-- **Theorem 1.** What's kept and current is what one may read of the files by oneself. -/
theorem kept_is_read_now {since now : Nat} {work : Work File Contents R} {k : Kept File R}
    (h : Holds w work k) (c : Current w since now k) : Gives w since now work k.said := by
  refine went_later w h.went fun e he => ?_
  obtain ⟨by_now, c⟩ := c e he
  rcases c with since_then | ⟨tells, t, from_, to_, after, same⟩
  · exact ⟨e.2, since_then, by_now, rfl⟩
  · refine ⟨t, from_, to_, ?_⟩
    by_cases none : w.noFile (w.is (k.noted e.1) e.1)
    · rw [w.that_is_all e.1 _ t none same, h.no_file e he none tells]
    · exact (w.changes_show e.1 _ t none tells same e.2 (h.before e he) after).symm

theorem gives_andThen {since now : Nat} {work : Work File Contents R} {k : R → Work File Contents S} {r s}
    (h : Gives w since now work r) (h' : Gives w since now (k r) s) : Gives w since now (work.andThen k) s := by
  obtain ⟨log, went, all⟩ := h
  obtain ⟨log', went', all'⟩ := h'
  refine ⟨log ++ log', ?_, fun e he => (List.mem_append.mp he).elim (all e) (all' e)⟩
  clear all all'
  induction went with
  | done r => exact went'
  | read t _ ih => exact .read t (ih went')

/-- An object's making: it takes modules, each chosen by what those before are (their imports), until it's made. -/
inductive Making (Module Reading Object : Type) where
  | made (o : Object)
  | take (m : Module) (next : Reading → Making Module Reading Object)

/-- The same by itself, as it was before: it reads each module's files. -/
def Making.alone (read : Module → Work File Contents Reading) : Making Module Reading Object → Work File Contents Object
  | .made o => .done o
  | .take m next => (read m).andThen fun r => (next r).alone read

variable (read : Module → Work File Contents Reading)

/-- An object made from `since` to `now` of modules that others may have read, each of which is current by the end. -/
inductive Took (since now : Nat) : Making Module Reading Object → Object → Prop where
  | made (o : Object) : Took since now (.made o) o
  | take {m next o} (k : Kept File Reading) (h : Holds w (read m) k) (c : Current w since now k)
      (rest : Took since now (next k.said) o) : Took since now (.take m next) o

/-- **Theorem 2.** The object is one that's made of the files alone, by somebody who reads each file while it's made. -/
theorem the_object_is_one_of_the_files {since now : Nat} {making : Making Module Reading Object} {o : Object}
    (h : Took w read since now making o) : Gives w since now (making.alone read) o := by
  induction h with
  | made o => exact ⟨[], .done o, by simp⟩
  | take k h c _ ih => exact gives_andThen w (kept_is_read_now w h c) ih

theorem gives_where_nothing_changes {since now : Nat} {work : Work File Contents R} {r : R} {c : File → Contents}
    (same : ∀ t, since ≤ t → t ≤ now → w.holds t = c) (h : Gives w since now work r) : r = work.of c := by
  obtain ⟨log, went, all⟩ := h
  induction went with
  | done r => rfl
  | @read f next log r t _ ih =>
    have at_t := all (f, t) (by simp)
    have := ih fun e he => all e (List.mem_cons_of_mem _ he)
    rw [same t at_t.1 at_t.2] at this
    exact this

/-- **Theorem 3.** Where no file changes while an object is made, it's the one object that anybody makes of these files, whatever others had
read before. -/
theorem the_object_is_the_files_object {since now : Nat} {making : Making Module Reading Object} {o : Object} {c : File → Contents}
    (same : ∀ t, since ≤ t → t ≤ now → w.holds t = c) (h : Took w read since now making o) :
    o = (making.alone read).of c ∧ ∀ o', Gives w since now (making.alone read) o' → o' = o := by
  have := gives_where_nothing_changes w same (the_object_is_one_of_the_files w read h)
  exact ⟨this, fun o' h' => (gives_where_nothing_changes w same h').trans this.symm⟩

/-! ## A control -/

/-- A file that's written at moment 1, and says so. -/
def written : World Unit Nat Nat where
  is t _ := if t = 0 then 0 else 1
  holds t _ := if t = 0 then 0 else 1
  noFile _ := False
  that_is_all := by simp
  tells _ _ := True
  changes_show f t t' _ _ same u h1 h2 := by grind

/-- Without the look at the end, theorem 2 is wrong: what was read at moment 0 is taken from moment 1 on, and nobody who reads the file then
comes to it. -/
theorem without_the_look_it_s_another :
    ∃ (work : Work Unit Nat Nat) (k : Kept Unit Nat), Holds written work k ∧ ¬ Current written 1 2 k ∧
      ¬ Gives written 1 2 work k.said := by
  refine ⟨.read () fun c => .done c, ⟨[((), 0)], fun _ => 0, 0⟩, ⟨.read 0 (.done _), by simp, by simp⟩, ?_, ?_⟩
  · intro h
    obtain ⟨_, h⟩ := h ((), 0) (by simp)
    simp [written] at h
  · rintro ⟨log, went, all⟩
    have one := gives_where_nothing_changes written (c := fun _ => 1) (since := 1) (now := 2)
      (fun t h _ => by funext; simp [written]; omega) ⟨log, went, all⟩
    simp [Work.of] at one

#print axioms kept_is_read_now
#print axioms the_object_is_one_of_the_files
#print axioms the_object_is_the_files_object
#print axioms without_the_look_it_s_another

end SharedReading
