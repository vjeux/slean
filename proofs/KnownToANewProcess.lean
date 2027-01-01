/-!
# Objects that are filled later: each has its own place, and a process that comes out of a `fork` has all that anybody knew of (spec 003 FR33)

An import makes some arrays for each of its modules, on all threads that there are. They lie one behind the other in memory that the process has twice (`slean_os::twice`), and whoever makes some takes
the next bytes there without a lock: he adds what he needs to one number (`fetch_add`).

A process that comes out of this one by a `fork` gets that memory for itself: a copy, which is made before the `fork`, as the C library calls for it, while other threads go on. What has to hold, for any
number of threads and any order of their steps:

* `apart`, `within`: no two parts that were given out have a byte in common, and each lies within the memory, below what counts as given out (`Stretch::taken`), which is what's copied and what's
  searched for an object.
* `the_new_process_has_it`: **whatever had been made, and told, by the moment of the `fork` is in the copy, whole.** So the new process has nothing in its memory that leads to an object which isn't there.

How the second one comes about: whoever has made some objects says so (`NEW`) and asks then whether the process forks (`FORKING`). If it does, he tells nobody of them before that's over. Whoever forks
says first that he does, and looks at `NEW` then. So either the one sees that the process forks, or the other one sees all that was made. (`Controls.without_asking`: where he doesn't ask, the new process
can have an object of which it has no byte. A test was red so, `what_other_threads_made_is_there_whole`: up to 296 of 300 processes.)

| here | in the code | as read |
|---|---|---|
| `Taken.take` | `engines/slean-rt-core/src/given.rs` `Taken::next` | `f21c996a` |
| `Taken.below` | `engines/slean-rt-core/src/given.rs` `Taken::bytes` | `2342ce12` |
| the same, of memory that's the process's own | `engines/slean-rt-core/src/given.rs` `Stretch::part` | `4c8f92a5` |
| the same, of what stays as it is once it's there (`for_good`): a new process shares that memory, and takes none of it | `engines/slean-rt-core/src/for_good.rs` `take` | `7b358d69` |
| `Step.wrote`, `Step.says`, `Step.goes`, `Step.waits`, `Step.is_let` | `engines/slean-rt-core/src/given.rs` `make` | `8001dd21` |
| `Step.locks`, `Step.flags`, `Step.looks`, `Step.copies` | `engines/slean-rt-core/src/given.rs` `before_a_fork` | `8de936e9` |
| `Step.ends` | `engines/slean-rt-core/src/given.rs` `after_a_fork` | `a2eb0b64` |
| what the new process has: the copies, each at the place of its own | `engines/slean-rt-core/src/given.rs` `in_the_new_process` | `457039e9` |
| new memory for more: by whoever has the lock, so none comes while the process forks | `engines/slean-rt-core/src/given.rs` `take` | `6ddc4615` |
| these three are called around each `fork`, from before anything is made there on | `engines/slean-rt-core/src/forks.rs` `are_known` | `097e7abf` |
| the same: the first one before it, once for each `fork` | `engines/slean-rt-core/src/forks.rs` `before` | `4f71e6c5` |
| the same: the second one after it | `engines/slean-rt-core/src/forks.rs` `after` | `1b2dec35` |
| the same: the third one in the new process | `engines/slean-rt-core/src/forks.rs` `in_the_new_process` | `191f6a59` |

What's taken for granted: the operations on `NEW` and `FORKING` have one order for all threads (`SeqCst`), and whoever finds in `NEW` what another one put there, or what came after it, has all that this one
wrote before (each change of `NEW` is a `swap`). A lock is one thread's at a time. The C library calls the three functions around each `fork` (`pthread_atfork`); of a process that's made by a call of the
system's this says nothing: there the memory is the other process's, and nobody takes of it or writes there (`Stretch::is_own`).
-/

namespace KnownToANewProcess

/-! ## Each part is one thread's -/

/-- What's asked of `len` bytes so far, and the parts that were given out, each by where it begins and how long it is, the last one first. -/
structure Taken where
  asked : Nat
  parts : List (Nat × Nat)

namespace Taken

/-- Somebody asks for `size` bytes. He gets those behind all that was asked for before, if there's room. (Whether there seems to be some he looks at first, and that changes nothing here.) -/
def take (len size : Nat) (t : Taken) : Taken :=
  { asked := t.asked + size, parts := if t.asked + size ≤ len then (t.asked, size) :: t.parts else t.parts }

/-- How many of the first bytes count as given out. -/
def below (len : Nat) (t : Taken) : Nat := min t.asked len

/-- After any threads have asked for any sizes, in whatever order. -/
def after (len : Nat) (sizes : List Nat) : Taken := sizes.foldl (fun t size => t.take len size) ⟨0, []⟩

/-- What holds after each step: the parts lie one behind the other, below what was asked for and below `len`. -/
structure Right (len : Nat) (t : Taken) : Prop where
  ends : ∀ p ∈ t.parts, p.1 + p.2 ≤ t.asked ∧ p.1 + p.2 ≤ len
  ordered : t.parts.Pairwise fun p q => q.1 + q.2 ≤ p.1

theorem Right.take {len : Nat} {t : Taken} (r : Right len t) (size : Nat) : Right len (t.take len size) := by
  unfold Taken.take
  split
  · next room =>
    refine ⟨fun p h => ?_, List.pairwise_cons.2 ⟨fun p h => (r.ends p h).1, r.ordered⟩⟩
    rcases List.mem_cons.1 h with h | h
    · subst h; exact ⟨Nat.le_refl _, room⟩
    · exact ⟨Nat.le_trans (r.ends p h).1 (Nat.le_add_right _ _), (r.ends p h).2⟩
  · exact ⟨fun p h => ⟨Nat.le_trans (r.ends p h).1 (Nat.le_add_right _ _), (r.ends p h).2⟩, r.ordered⟩

theorem right (len : Nat) (sizes : List Nat) : Right len (after len sizes) := by
  have more : ∀ (sizes : List Nat) (t : Taken), Right len t → Right len (sizes.foldl (fun t size => t.take len size) t) := by
    intro sizes
    induction sizes with
    | nil => exact fun _ r => r
    | cons size sizes ih => exact fun t r => ih _ (r.take size)
  exact more sizes _ ⟨fun _ h => (List.not_mem_nil h).elim, List.Pairwise.nil⟩

/-- **No two parts have a byte in common.** -/
theorem apart (len : Nat) (sizes : List Nat) :
    (after len sizes).parts.Pairwise fun p q => ∀ byte, ¬((p.1 ≤ byte ∧ byte < p.1 + p.2) ∧ (q.1 ≤ byte ∧ byte < q.1 + q.2)) :=
  (right len sizes).ordered.imp fun {_ _} h _ both => Nat.lt_irrefl _ (Nat.lt_of_lt_of_le both.2.2 (Nat.le_trans h both.1.1))

/-- **Each lies within the memory, below what counts as given out.** -/
theorem within (len : Nat) (sizes : List Nat) (p : Nat × Nat) (h : p ∈ (after len sizes).parts) :
    p.1 + p.2 ≤ (after len sizes).below len :=
  Nat.le_min.2 ((right len sizes).ends p h)

end Taken

/-! ## What a new process has -/

/-- Where a thread is that makes some objects (one that makes more of them later is another one here). -/
inductive Maker where
  /-- It hasn't written all of them. -/
  | makes
  /-- It has. -/
  | wrote
  /-- And has said so. -/
  | said
  /-- The process forks, and it waits. -/
  | waits
  /-- Others may know of them. -/
  | told
  deriving DecidableEq

/-- Whether it has said that they're there. -/
def Maker.has_said : Maker → Prop
  | said | waits | told => True
  | _ => False

/-- Where the thread is that forks the process. -/
inductive Forker where
  | away
  /-- It has the lock. -/
  | locked
  /-- And has said that the process forks. -/
  | flagged
  /-- It has looked at what was made: these had said so. -/
  | looked (seen : Nat → Prop)
  /-- The copy is made: it has what these made. -/
  | copied (has : Nat → Prop)
  /-- The new process is there. It has what these made, and knew of what those did. -/
  | forked (has knows : Nat → Prop)

structure World where
  maker : Nat → Maker
  forker : Forker

def World.set (w : World) (t : Nat) (m : Maker) : World := { w with maker := fun u => if u = t then m else w.maker u }

/-- Whether somebody has the lock. -/
def Forker.has_lock : Forker → Prop
  | away => False
  | _ => True

/-- Whether the process is said to fork. -/
def Forker.is_said : Forker → Prop
  | away | locked => False
  | _ => True

/-- What a thread does. -/
inductive Step : World → World → Prop where
  | wrote (w : World) (t : Nat) (h : w.maker t = .makes) : Step w (w.set t .wrote)
  | says (w : World) (t : Nat) (h : w.maker t = .wrote) : Step w (w.set t .said)
  /-- It asks, and the process doesn't fork. -/
  | goes (w : World) (t : Nat) (h : w.maker t = .said) (no : ¬w.forker.is_said) : Step w (w.set t .told)
  /-- It asks, and it does. -/
  | waits (w : World) (t : Nat) (h : w.maker t = .said) (yes : w.forker.is_said) : Step w (w.set t .waits)
  /-- It gets the lock. -/
  | is_let (w : World) (t : Nat) (h : w.maker t = .waits) (free : ¬w.forker.has_lock) : Step w (w.set t .told)
  | locks (w : World) (h : w.forker = .away) : Step w { w with forker := .locked }
  | flags (w : World) (h : w.forker = .locked) : Step w { w with forker := .flagged }
  | looks (w : World) (h : w.forker = .flagged) : Step w { w with forker := .looked fun t => (w.maker t).has_said }
  /-- The copy has what those made that it has seen. Of what others are writing it may have some, or all. -/
  | copies (w : World) (seen has : Nat → Prop) (h : w.forker = .looked seen) (all : ∀ t, seen t → has t) : Step w { w with forker := .copied has }
  /-- The process forks: the new one knows of what anybody knows of now. -/
  | forks (w : World) (has : Nat → Prop) (h : w.forker = .copied has) : Step w { w with forker := .forked has fun t => w.maker t = .told }
  | ends (w : World) (has knows : Nat → Prop) (h : w.forker = .forked has knows) : Step w { w with forker := .away }

/-- One step after the other. -/
inductive Steps : World → World → Prop where
  | none (w : World) : Steps w w
  | more : Steps u v → Step v w → Steps u w

/-- What holds from the start on: once whoever forks has looked, nobody knows of anything that he hasn't seen. -/
def Right (w : World) : Prop :=
  match w.forker with
  | .looked seen => ∀ t, w.maker t = .told → seen t
  | .copied has => ∀ t, w.maker t = .told → has t
  | .forked has knows => ∀ t, knows t → has t
  | _ => True

/-- Another step of a thread than its last one. -/
theorem Right.set {w : World} (r : Right w) (t : Nat) (m : Maker) (h : m = .told → ¬w.forker.is_said) : Right (w.set t m) := by
  -- (whoever knows of its objects by then knew of them before)
  have was : ∀ (its : Nat → Prop), w.forker.is_said → (∀ u, w.maker u = .told → its u) → ∀ u, (w.set t m).maker u = .told → its u := by
    intro its said all u hu
    by_cases e : u = t
    · subst e
      simp only [World.set, ite_true] at hu
      exact absurd said (h hu)
    · simp only [World.set, e, ite_false] at hu
      exact all u hu
  have same : (w.set t m).forker = w.forker := rfl
  unfold Right at r ⊢
  rw [same]
  cases e : w.forker with
  | looked seen => rw [e] at r; exact was seen (by rw [e]; trivial) r
  | copied has => rw [e] at r; exact was has (by rw [e]; trivial) r
  | forked has knows => rw [e] at r; exact r
  | _ => trivial

theorem Right.step {v w : World} (r : Right v) (s : Step v w) : Right w := by
  cases s with
  | wrote t h => exact r.set t _ nofun
  | says t h => exact r.set t _ nofun
  | goes t h no => exact r.set t _ fun _ => no
  | waits t h yes => exact r.set t _ nofun
  | is_let t h free => exact r.set t _ fun _ said => free (by cases e : v.forker <;> simp_all [Forker.is_said, Forker.has_lock])
  | locks h => trivial
  | flags h => trivial
  | looks h => exact fun t told => by simp only at told ⊢; rw [told]; trivial
  | copies seen has h all => unfold Right at r; rw [h] at r; exact fun t told => all t (r t told)
  | forks has h => unfold Right at r; rw [h] at r; exact r
  | ends has knows h => trivial

/-- **A new process has all that anybody knew of at that moment**, whatever threads were making then, and however often the process had forked before. -/
theorem the_new_process_has_it {v w : World} (start : v.forker = .away) (s : Steps v w) (has knows : Nat → Prop) (h : w.forker = .forked has knows) :
    ∀ t, knows t → has t := by
  have r : Right w := by
    clear h
    induction s with
    | none => unfold Right; rw [start]; trivial
    | more _ t ih => exact ih.step t
  unfold Right at r
  rw [h] at r
  exact r

namespace Controls

/-- As it would be if whoever has made some told of them at once: `goes` whether or not the process forks. -/
inductive StepWithoutAsking : World → World → Prop where
  | step : Step v w → StepWithoutAsking v w
  | goes (w : World) (t : Nat) (h : w.maker t = .said) : StepWithoutAsking w (w.set t .told)

/-- The process forks, and the copy is made of what nobody has made yet. Then a thread makes something and tells of it, and the new process comes: it knows of that and hasn't got it. -/
theorem without_asking : ∃ a b c d e f g h i : World, a.forker = .away ∧
    StepWithoutAsking a b ∧ StepWithoutAsking b c ∧ StepWithoutAsking c d ∧ StepWithoutAsking d e ∧ StepWithoutAsking e f ∧ StepWithoutAsking f g ∧ StepWithoutAsking g h ∧ StepWithoutAsking h i ∧
    ∃ has knows, i.forker = .forked has knows ∧ ∃ t, knows t ∧ ¬has t := by
  let a : World := ⟨fun _ => .makes, .away⟩
  let none : Nat → Prop := fun t => (a.maker t).has_said
  let e : World := { a with forker := .copied none }
  refine ⟨a, { a with forker := .locked }, { a with forker := .flagged }, { a with forker := .looked none }, e, e.set 0 .wrote, (e.set 0 .wrote).set 0 .said,
    ((e.set 0 .wrote).set 0 .said).set 0 .told, _, rfl, .step (.locks _ rfl), .step (.flags _ rfl), .step (.looks _ rfl), .step (.copies _ none none rfl fun _ h => h), .step (.wrote _ 0 rfl),
    .step (.says _ 0 rfl), .goes _ 0 rfl, .step (.forks _ none rfl), none, _, rfl, 0, rfl, fun h => h⟩

end Controls

#print axioms Taken.apart
#print axioms Taken.within
#print axioms the_new_process_has_it
#print axioms Controls.without_asking

end KnownToANewProcess
