/-!
# Who looks whether something was put off waits for nobody who looks, and who waits for room is told (`engines/slean-kernel/src/nbe/run.rs`, spec 014 FR4, FR28)

A check of many declarations puts one off where the run holds too much memory, and lists it. Each thread looks for one there before it takes the next
declaration of the file. Nearly always there's none, and with many small declarations the threads stood in line at the list's one lock. So a thread looks first,
beside all others who look (`RwLock::read`), and asks for the list alone (`RwLock::write`) only where it has seen something.

The desks give the run's threads as many items as there are declarations (`desks::each_by`), and for each a thread checks one to its end, whichever is the next. Where only such
are left that were put off, and there's no room for any, it waits until somebody is through with a check: he has the room, or checks one that comes before them.

Whoever is through looks for himself first, and tells those who wait after that: so he goes on, whose memory is there, and not one of them. In between he owes them something, and he
may neither wait nor leave before he has told them.

What has to hold, for any number of threads and any order of their steps:

* `as_with_one_lock`: whatever a thread hears, it could have heard with one lock around the look and the taking, at one moment: when it looked and found none, or when it had the
  list alone.
* `all_is_checked`: once all items are done, nothing is left of the file and nothing is put off any more.
* `somebody_goes_on`: as long as one sleeps, another one is there whose next step waits for nobody. So nobody sleeps for good: a check comes to an end, and whoever is through with it
  wakes all that sleep.
* `who_says_nothing`: a control. Where whoever is through doesn't look whether somebody waits, one can sleep with nobody there who would wake him.

## What a step is

One operation: at the list, by the lock that it's done under (std's `RwLock` lets nobody write while somebody reads or writes); at the lock beside the condition variable; or at one
atomic number. `through`, `waiting` and what each thread says that it checks are all `SeqCst`, so these come one after another, too.

Which one a thread takes goes by the room that there is and by what was found wrong meanwhile, and whatever comes after a wrong declaration, or rests on one, is left out. All of that can be
anything here. But where nobody checks one, the first of those that were put off has room (`Does.noRoom`): `first_checked` is the end of the file then, and `reserve` looks at nothing
else for the first one.

| here | in the code | as read |
|---|---|---|
| `Step.none`, `Step.some`: a look | `engines/slean-kernel/src/nbe/run.rs` `Run::has_put_off` | `6fa0c925` |
| `Step.takes`, behind a look that found something; `Does.takes`, `Does.noRoom` | `engines/slean-kernel/src/nbe/run.rs` `Run::take_put_off` | `29491b48` |
| `Takes` | `engines/slean-kernel/src/nbe/heavy.rs` `take_put_off` | `5acab927` |
| `Does.noRoom`: not for the first where nobody checks one | `engines/slean-kernel/src/nbe/heavy.rs` `HeavyGate::reserve` | `715e6368` |
| `Does.noRoom`: whether anybody checks one | `engines/slean-kernel/src/nbe/run.rs` `Run::first_checked` | `1c126dc4` |
| `Does.looks`, `Does.none`, `Does.some`; `Does.says` to `Does.again`: who waits | `engines/slean-kernel/src/nbe/run.rs` `Run::take` | `233fdc1e` |
| `Does.next`, `Does.noNext`, behind `Does.noRoom` | `engines/slean-kernel/src/nbe/run.rs` `Run::next` | `5572b540` |
| `Step.puts`, `Does.done`, `Does.putsOff` | `engines/slean-kernel/src/nbe/run.rs` `Run::check_one` | `d83449ed` |
| `Tell.isOver`: who owes the others something, and `At.mayTell`: when he tells them | `engines/slean-kernel/src/nbe/run.rs` `AtIt::tells` | `0bcfbe31` |
| the same, for one who leaves | `engines/slean-kernel/src/nbe/run.rs` `AtIt::drop` | `e82f4fcd` |
| `Does.raises` to `Does.tells` | `engines/slean-kernel/src/nbe/run.rs` `Run::is_through` | `4c5699b1` |
| `Does.begins`: an item | `engines/slean-kernel/src/nbe/run.rs` `Run::work` | `62769f43` |

`waiting` is a number that each thread raises by one and takes back later. Here it's which threads have done the one and not the other (`At.waits`): it's more than 0 where there's one.

Here somebody who has told the others half of it could begin another item meanwhile, where the code comes to the end of it first: that's more orders than there are.

Not here: that a check ends, or gives up once it's told to (the kernel's own); and that somebody begins each item (the desks': proofs/NobodySleepsBesideWork.lean).
-/

namespace LooksBeforeItTakes

/-! ## A look, and the list alone -/

variable {D : Type}

/-- Where a thread is. -/
inductive Pc where
  /-- It has work, or looks for some. -/
  | works
  /-- It has seen that something is put off, and wants the list alone. -/
  | wants

/-- What's put off, and where each thread is. -/
structure State (D : Type) where
  off : List D
  pc : Nat → Pc

def State.at_ (s : State D) (t : Nat) (p : Pc) : State D := { s with pc := fun u => if u = t then p else s.pc u }

/-- What a thread that has the list alone can take of it, and what's left there. -/
structure Takes (D : Type) where
  can : List D → Option D → List D → Prop
  /-- Of nothing nobody takes anything. -/
  nothing : ∀ {d l}, can [] d l → d = none ∧ l = []

/-- A step of the thread `t`, and what it hears by it: whether it has something to check again. -/
inductive Step (T : Takes D) : State D → Nat → Option (Option D) → State D → Prop
  /-- It looks, and there's none. -/
  | none {s t} : s.pc t = .works → s.off = [] → Step T s t (some none) s
  /-- It looks, and there's something. -/
  | some {s t} : s.pc t = .works → s.off ≠ [] → Step T s t none (s.at_ t .wants)
  /-- It has the list alone. -/
  | takes {s t d l} : s.pc t = .wants → T.can s.off d l → Step T s t (Option.some d) ({ s with off := l }.at_ t .works)
  /-- What it was checking is put off. -/
  | puts {s t} (d : D) : s.pc t = .works → Step T s t none { s with off := d :: s.off }

/-- The same with one lock around the look and the taking, as it was. -/
inductive Before (T : Takes D) : State D → Nat → Option (Option D) → State D → Prop
  | none {s t} : s.pc t = .works → s.off = [] → Before T s t (some none) s
  | takes {s t d l} : s.pc t = .works → s.off ≠ [] → T.can s.off d l → Before T s t (some d) { s with off := l }
  | puts {s t} (d : D) : s.pc t = .works → Before T s t none { s with off := d :: s.off }

/-- A thread that has only looked has done nothing yet that anybody could see. -/
def Pc.seen : Pc → Pc
  | .wants => .works
  | p => p

def State.seen (s : State D) : State D := { s with pc := fun t => (s.pc t).seen }

theorem seen_at (s : State D) (t : Nat) (p : Pc) : (s.at_ t p).seen = s.seen.at_ t p.seen := by
  simp only [State.at_, State.seen, State.mk.injEq, true_and]
  funext u
  by_cases h : u = t <;> simp [h]

theorem at_same (s : State D) (t : Nat) {p : Pc} (h : s.pc t = p) : s.at_ t p = s := by
  cases s with | mk off pc =>
  simp only [State.at_, State.mk.injEq, true_and]
  funext u
  by_cases e : u = t
  · subst e; simpa using h.symm
  · simp [e]

/-- **Each step is one of those with one lock, or nobody sees anything of it.** -/
theorem as_with_one_lock {T : Takes D} {s s' : State D} {t : Nat} {hears : Option (Option D)} (h : Step T s t hears s') :
    Before T s.seen t hears s'.seen ∨ (hears = none ∧ s'.seen = s.seen) := by
  cases h with
  | none w e => exact .inl (.none (by simp [State.seen, Pc.seen, w]) e)
  | some w _ =>
    refine .inr ⟨rfl, ?_⟩
    rw [seen_at]
    exact at_same _ _ (by simp [State.seen, Pc.seen, w])
  | takes w can =>
    rename_i d l
    have w' : s.seen.pc t = .works := by simp [State.seen, Pc.seen, w]
    have same : ({ s with off := l }.at_ t Pc.works).seen = { s.seen with off := l } := by
      rw [seen_at]
      exact at_same _ _ w'
    rw [same]
    by_cases e : s.off = []
    · obtain ⟨rfl, rfl⟩ := T.nothing (e ▸ can)
      have : ({ s.seen with off := [] } : State D) = s.seen := by simp [State.seen, e]
      rw [this]
      exact .inl (.none w' e)
    · exact .inl (.takes w' e can)
  | puts d w => exact .inl (.puts d (by simp [State.seen, Pc.seen, w]))

/-! ## Who waits, and who's told -/

/-- Where a thread is with its item. `seen`: how many were through before it began to look. -/
inductive At where
  /-- It has no item. -/
  | away
  | begins
  | looks (seen : Nat)
  | asksTheFile (seen : Nat)
  | looksAgain (seen : Nat)
  | says (seen : Nat)
  | wants (seen : Nat)
  | has (seen : Nat)
  | lies (seen : Nat)
  | sleeps (seen : Nat)
  | goesOn
  | checks

/-- Whether it was through with a declaration, and how far it is with telling those who wait. -/
inductive Tell where
  /-- Nobody has to hear anything of it. -/
  | silent
  | isOver
  | asks
  | knocks
  | tells

namespace At

/-- It's counted among those that wait. -/
def waits : At → Prop
  | wants _ | has _ | lies _ | sleeps _ | goesOn => True
  | _ => False

/-- It has the lock. -/
def hasTurn : At → Prop
  | has _ | lies _ => True
  | _ => False

/-- It has found nothing, by what was there after `seen` were through. -/
def lacks (seen : Nat) : At → Prop
  | says k | wants k | has k | lies k | sleeps k => k = seen
  | _ => False

def sawBefore (most : Nat) : At → Prop
  | looks k | asksTheFile k | looksAgain k | says k | wants k | has k | lies k | sleeps k => k ≤ most
  | _ => True

/-- An item that's still to be done, with no declaration for it. -/
def item : At → Nat
  | away | checks => 0
  | _ => 1

/-- Whoever has something to tell does it here: once he has looked for himself, or has no item any more. -/
def mayTell : At → Prop
  | checks | says _ | away => True
  | _ => False

/-- Whoever sleeps is woken, and wants the lock again. -/
def told : At → At
  | sleeps k => wants k
  | p => p

@[simp, grind =] theorem told_checks (p : At) : (p.told = checks) = (p = checks) := by cases p <;> simp [told]
@[simp, grind =] theorem told_asksTheFile (p : At) (k : Nat) : (p.told = asksTheFile k) = (p = asksTheFile k) := by cases p <;> simp [told]
@[simp, grind =] theorem told_looksAgain (p : At) (k : Nat) : (p.told = looksAgain k) = (p = looksAgain k) := by cases p <;> simp [told]
@[simp, grind =] theorem told_lies (p : At) (k : Nat) : (p.told = lies k) = (p = lies k) := by cases p <;> simp [told]
@[simp, grind =] theorem told_sleeps (p : At) (k : Nat) : (p.told = sleeps k) = False := by cases p <;> simp [told]
@[simp, grind =] theorem told_lacks (p : At) (k : Nat) : p.told.lacks k = p.lacks k := by cases p <;> simp [told, lacks]
@[simp, grind =] theorem told_item (p : At) : p.told.item = p.item := by cases p <;> simp [told, item]

end At

/-- It has said that it's through, and looks who waits. -/
def Tell.comes : Tell → Prop
  | asks | knocks => True
  | _ => False

/-- What there is. -/
structure All where
  /-- Items that nobody has begun. -/
  items : Nat
  /-- What's left of the file, and what's put off. -/
  file : Nat
  off : Nat
  through : Nat
  at_ : Nat → At
  tell : Nat → Tell

def All.goes (s : All) (t : Nat) (p : At) : All := { s with at_ := fun u => if u = t then p else s.at_ u }
def All.hears (s : All) (t : Nat) (p : Tell) : All := { s with tell := fun u => if u = t then p else s.tell u }

/-- It checks a declaration, or hasn't said yet that it's through. -/
def All.isBusy (s : All) (t : Nat) : Prop := s.at_ t = .checks ∨ s.tell t = .isOver

/-- What the thread `t` does next, one of `n`. -/
inductive Does (n : Nat) : All → Nat → All → Prop
  | begins {s t i} : s.at_ t = .away → s.items = i + 1 → Does n s t ({ s with items := i }.goes t .begins)
  | looks {s t} : s.at_ t = .begins → Does n s t (s.goes t (.looks s.through))
  | takes {s t seen k} : s.at_ t = .looks seen → k < s.off → Does n s t ({ s with off := k }.goes t .checks)
  | noRoom {s t seen k} : s.at_ t = .looks seen → k ≤ s.off → (k = 0 ∨ ∃ u, u < n ∧ s.at_ u = .checks) →
      Does n s t ({ s with off := k }.goes t (.asksTheFile seen))
  | next {s t seen k} : s.at_ t = .asksTheFile seen → k < s.file → Does n s t ({ s with file := k }.goes t .checks)
  | noNext {s t seen} : s.at_ t = .asksTheFile seen → Does n s t ({ s with file := 0 }.goes t (.looksAgain seen))
  | none {s t seen} : s.at_ t = .looksAgain seen → s.off = 0 → Does n s t (s.goes t .away)
  | some {s t seen} : s.at_ t = .looksAgain seen → s.off ≠ 0 → Does n s t (s.goes t (.says seen))
  | says {s t seen} : s.at_ t = .says seen → s.tell t = .silent → Does n s t (s.goes t (.wants seen))
  | has {s t seen} : s.at_ t = .wants seen → (∀ u, u < n → ¬(s.at_ u).hasTurn) → Does n s t (s.goes t (.has seen))
  | goesOn {s t seen} : s.at_ t = .has seen → seen ≠ s.through → Does n s t (s.goes t .goesOn)
  | lies {s t seen} : s.at_ t = .has seen → seen = s.through → Does n s t (s.goes t (.lies seen))
  | sleeps {s t seen} : s.at_ t = .lies seen → Does n s t (s.goes t (.sleeps seen))
  | stirs {s t seen} : s.at_ t = .sleeps seen → Does n s t (s.goes t (.wants seen))
  | again {s t} : s.at_ t = .goesOn → Does n s t (s.goes t .begins)
  | done {s t} : s.at_ t = .checks → s.tell t = .silent → Does n s t ((s.goes t .away).hears t .isOver)
  | putsOff {s t} : s.at_ t = .checks → s.tell t = .silent → Does n s t (({ s with off := s.off + 1 }.goes t .begins).hears t .isOver)
  | raises {s t} : s.tell t = .isOver → (s.at_ t).mayTell → Does n s t ({ s with through := s.through + 1 }.hears t .asks)
  | nobody {s t} : s.tell t = .asks → (∀ u, u < n → ¬(s.at_ u).waits) → Does n s t (s.hears t .silent)
  | somebody {s t} : s.tell t = .asks → (∃ u, u < n ∧ (s.at_ u).waits) → Does n s t (s.hears t .knocks)
  | knocks {s t} : s.tell t = .knocks → (∀ u, u < n → ¬(s.at_ u).hasTurn) → Does n s t (s.hears t .tells)
  | tells {s t} : s.tell t = .tells → Does n s t ({ s with at_ := fun u => (s.at_ u).told }.hears t .silent)

/-- A run of `n` threads over `d` declarations, with an item for each. -/
inductive Reaches (n d : Nat) : All → Prop
  | start : Reaches n d ⟨d, d, 0, 0, fun _ => .away, fun _ => .silent⟩
  | step {s s' t} : Reaches n d s → t < n → Does n s t s' → Reaches n d s'

def sum (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => sum f n + f n

theorem sum_same {f g : Nat → Nat} {n : Nat} (h : ∀ t, t < n → f t = g t) : sum f n = sum g n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [sum, ih fun t lt => h t (Nat.lt_succ_of_lt lt), h n (Nat.lt_succ_self n)]

theorem sum_but_one {f g : Nat → Nat} {n t : Nat} (lt : t < n) (h : ∀ u, u ≠ t → f u = g u) : sum f n + g t = sum g n + f t := by
  induction n with
  | zero => cases lt
  | succ n ih =>
    simp only [sum]
    by_cases e : t = n
    · subst e
      have := sum_same (n := t) (f := f) (g := g) fun u lt => h u (Nat.ne_of_lt lt)
      omega
    · have := ih (by omega)
      have := h n (Ne.symm e)
      omega

/-- What holds at every moment. -/
structure Right (n : Nat) (s : All) : Prop where
  before : ∀ t, t < n → (s.at_ t).sawBefore s.through
  /-- Who found nothing put off that had room, and nobody was through since: then nothing is, or somebody is at one. -/
  looked : ∀ t, t < n → ∀ k, s.at_ t = .asksTheFile k ∨ s.at_ t = .looksAgain k → k = s.through → s.off = 0 ∨ ∃ u, u < n ∧ s.isBusy u
  waits : ∀ t, t < n → (s.at_ t).lacks s.through → ∃ u, u < n ∧ s.isBusy u
  told : ∀ t, t < n → ∀ k, s.at_ t = .lies k ∨ s.at_ t = .sleeps k →
    k = s.through ∨ (∃ u, u < n ∧ (s.tell u).comes) ∨ (s.at_ t = .sleeps k ∧ ∃ u, u < n ∧ s.tell u = .tells)
  over : ∀ t, t < n → ∀ k, s.at_ t = .looksAgain k → s.file = 0
  /-- Who waits has told all that he had to tell, and so has whoever begins to check, by the time he's through again. -/
  silent : ∀ t, t < n → (s.at_ t).waits → s.tell t = .silent
  items : s.file + s.off ≤ s.items + sum (fun t => (s.at_ t).item) n

@[simp, grind =] theorem goes_at (s : All) (t : Nat) (p : At) (u : Nat) : (s.goes t p).at_ u = if u = t then p else s.at_ u := rfl
@[simp, grind =] theorem goes_tell (s : All) (t : Nat) (p : At) : (s.goes t p).tell = s.tell := rfl
@[simp, grind =] theorem goes_off (s : All) (t : Nat) (p : At) : (s.goes t p).off = s.off := rfl
@[simp, grind =] theorem goes_file (s : All) (t : Nat) (p : At) : (s.goes t p).file = s.file := rfl
@[simp, grind =] theorem goes_items (s : All) (t : Nat) (p : At) : (s.goes t p).items = s.items := rfl
@[simp, grind =] theorem goes_through (s : All) (t : Nat) (p : At) : (s.goes t p).through = s.through := rfl
@[simp, grind =] theorem hears_at (s : All) (t : Nat) (p : Tell) : (s.hears t p).at_ = s.at_ := rfl
@[simp, grind =] theorem hears_tell (s : All) (t : Nat) (p : Tell) (u : Nat) : (s.hears t p).tell u = if u = t then p else s.tell u := rfl
@[simp, grind =] theorem hears_off (s : All) (t : Nat) (p : Tell) : (s.hears t p).off = s.off := rfl
@[simp, grind =] theorem hears_file (s : All) (t : Nat) (p : Tell) : (s.hears t p).file = s.file := rfl
@[simp, grind =] theorem hears_items (s : All) (t : Nat) (p : Tell) : (s.hears t p).items = s.items := rfl
@[simp, grind =] theorem hears_through (s : All) (t : Nat) (p : Tell) : (s.hears t p).through = s.through := rfl

theorem before_kept {n : Nat} {s s' : All} {t : Nat} (r : Right n s) (lt : t < n) (d : Does n s t s') :
    ∀ u, u < n → (s'.at_ u).sawBefore s'.through := by
  intro u lu
  have hu := r.before u lu
  have ht := r.before t lt
  cases d <;> simp only [goes_at, goes_through, hears_at, hears_through] <;> (try split) <;> cases e : s.at_ u <;> grind [At.sawBefore, At.told]

theorem over_kept {n : Nat} {s s' : All} {t : Nat} (r : Right n s) (d : Does n s t s') :
    ∀ u, u < n → ∀ k, s'.at_ u = .looksAgain k → s'.file = 0 := by
  intro u lu k h
  have hu := r.over u lu k
  cases d <;> simp only [goes_at, goes_file, hears_at, hears_file] at h ⊢ <;> (try split at h) <;> grind [At.told]

theorem silent_kept {n : Nat} {s s' : All} {t : Nat} (r : Right n s) (d : Does n s t s') :
    ∀ u, u < n → (s'.at_ u).waits → s'.tell u = .silent := by
  intro u lu h
  have hu := r.silent u lu
  cases d <;> simp only [goes_at, goes_tell, hears_at, hears_tell] at h ⊢ <;> (try split at h) <;> cases e : s.at_ u <;>
    grind [At.waits, At.told, At.mayTell]

/-- Somebody is busy still, or was through. -/
theorem busy_kept {n : Nat} {s s' : All} {t : Nat} (d : Does n s t s') (b : ∃ u, u < n ∧ s.isBusy u) :
    (∃ u, u < n ∧ s'.isBusy u) ∨ s'.through = s.through + 1 := by
  obtain ⟨u, lu, bu⟩ := b
  cases d with
  | raises p => exact .inr rfl
  | _ =>
    refine .inl ⟨u, lu, ?_⟩
    simp only [All.isBusy, goes_at, goes_tell, hears_at, hears_tell, At.told_checks] at bu ⊢
    by_cases e : u = t
    · subst e; simp_all
    · simpa [e] using bu

theorem through_grows {n : Nat} {s s' : All} {t : Nat} (d : Does n s t s') : s'.through = s.through ∨ s'.through = s.through + 1 := by
  cases d <;> simp

/-- What another thread sees isn't changed by this one's step, but that those who sleep are woken. -/
theorem others {n : Nat} {s s' : All} {t u : Nat} (d : Does n s t s') (h : u ≠ t) : s'.at_ u = s.at_ u ∨ s'.at_ u = (s.at_ u).told := by
  cases d <;> simp [h]

theorem others_tell {n : Nat} {s s' : All} {t u : Nat} (d : Does n s t s') (h : u ≠ t) : s'.tell u = s.tell u := by
  cases d <;> simp [h]

theorem looked_kept {n : Nat} {s s' : All} {t : Nat} (r : Right n s) (lt : t < n) (d : Does n s t s') :
    ∀ u, u < n → ∀ k, s'.at_ u = .asksTheFile k ∨ s'.at_ u = .looksAgain k → k = s'.through → s'.off = 0 ∨ ∃ v, v < n ∧ s'.isBusy v := by
  intro u lu k h e
  have hu := r.looked u lu k
  have bu := r.before u lu
  have kept := busy_kept d
  have grows := through_grows d
  by_cases still_there : s'.at_ u = s.at_ u ∨ s'.at_ u = (s.at_ u).told
  · have at_u : s.at_ u = .asksTheFile k ∨ s.at_ u = .looksAgain k := by
      rcases still_there with q | q <;> rw [q] at h <;> simpa using h
    have le : k ≤ s.through := by rcases at_u with q | q <;> simpa [q, At.sawBefore] using bu
    have still : s'.through = s.through := by omega
    rcases hu at_u (by omega) with z | b
    · cases d with
      | putsOff p q => exact .inr ⟨t, lt, .inr (by simp)⟩
      | _ => first
        | exact .inl z
        | (left; simp_all)
        | (simp_all; omega)
    · rcases kept b with b | no
      · exact .inr b
      · omega
  · have same : u = t := Classical.byContradiction fun ne => still_there (others d ne)
    subst same
    cases d with
    | noRoom p le why =>
      rcases why with rfl | ⟨v, lv, c⟩
      · exact .inl rfl
      · have : v ≠ u := by intro e; subst e; simp [p] at c
        exact .inr ⟨v, lv, .inl (by simp [this, c])⟩
    | noNext p =>
      simp only [goes_at, goes_through, goes_off, ite_true, reduceCtorEq, At.looksAgain.injEq, false_or] at h e hu kept ⊢
      subst h
      rcases hu (.inl p) e with z | b
      · exact .inl z
      · rcases kept b with b | no
        · exact .inr b
        · exact absurd no (by omega)
    | _ => simp_all

theorem waits_kept {n : Nat} {s s' : All} {t : Nat} (r : Right n s) (d : Does n s t s') :
    ∀ u, u < n → (s'.at_ u).lacks s'.through → ∃ v, v < n ∧ s'.isBusy v := by
  intro u lu h
  have hu := r.waits u lu
  have lk := r.looked u lu
  have bu := r.before u lu
  have kept := busy_kept d
  have grows := through_grows d
  -- it's enough that somebody was busy, and that nobody was through since
  have enough : s'.through = s.through → (∃ v, v < n ∧ s.isBusy v) → ∃ v, v < n ∧ s'.isBusy v := by
    intro still b
    rcases kept b with b | no
    · exact b
    · omega
  by_cases still_there : s'.at_ u = s.at_ u ∨ s'.at_ u = (s.at_ u).told
  · have at_u : (s.at_ u).lacks s'.through := by
      rcases still_there with q | q <;> rw [q] at h <;> simpa using h
    have le : s'.through ≤ s.through := by
      cases p : s.at_ u <;> simp_all [At.lacks, At.sawBefore]
    have still : s'.through = s.through := by omega
    exact enough still (hu (still ▸ at_u))
  · have same : u = t := Classical.byContradiction fun ne => still_there (others d ne)
    subst same
    cases d with
    | some p z =>
      simp only [goes_at, goes_through, ite_true, At.lacks] at h
      subst h
      rcases lk _ (.inr p) rfl with no | b
      · exact absurd no z
      · exact enough rfl b
    | says p _ => exact enough rfl (hu (by simpa [p, At.lacks] using h))
    | has p _ => exact enough rfl (hu (by simpa [p, At.lacks] using h))
    | lies p _ => exact enough rfl (hu (by simpa [p, At.lacks] using h))
    | sleeps p => exact enough rfl (hu (by simpa [p, At.lacks] using h))
    | stirs p => exact enough rfl (hu (by simpa [p, At.lacks] using h))
    | _ => simp_all [At.lacks]

theorem told_kept {n : Nat} {s s' : All} {t : Nat} (r : Right n s) (lt : t < n) (d : Does n s t s') :
    ∀ u, u < n → ∀ k, s'.at_ u = .lies k ∨ s'.at_ u = .sleeps k →
      k = s'.through ∨ (∃ v, v < n ∧ (s'.tell v).comes) ∨ (s'.at_ u = .sleeps k ∧ ∃ v, v < n ∧ s'.tell v = .tells) := by
  intro u lu k h
  have hu := r.told u lu k
  by_cases still_there : s'.at_ u = s.at_ u ∨ s'.at_ u = (s.at_ u).told
  · have at_u : s.at_ u = .lies k ∨ s.at_ u = .sleeps k := by
      rcases still_there with q | q <;> rw [q] at h
      · exact h
      · exact .inl (by simpa using h)
    have said : (s.at_ u).waits := by rcases at_u with q | q <;> simp [q, At.waits]
    have asleep : s.at_ u = .sleeps k → s'.at_ u = .sleeps k := by
      intro z
      rcases h with h | h
      · rcases still_there with q | q <;> rw [q, z] at h <;> simp [At.told] at h
      · exact h
    -- one who comes, or tells, and isn't this one, still does
    have comes : ∀ v, v ≠ t → (s.tell v).comes → (s'.tell v).comes := fun v ne c => by rw [others_tell d ne]; exact c
    have tells : ∀ v, v ≠ t → s.tell v = .tells → s'.tell v = .tells := fun v ne c => by rw [others_tell d ne]; exact c
    cases d with
    | raises p _ => exact .inr (.inl ⟨t, lt, by simp [Tell.comes]⟩)
    | somebody p w => exact .inr (.inl ⟨t, lt, by simp [Tell.comes]⟩)
    | nobody p no => exact absurd said (no u lu)
    | knocks p no =>
      have : s.at_ u = .sleeps k := by
        rcases at_u with q | q
        · exact absurd (show (s.at_ u).hasTurn by rw [q]; trivial) (no u lu)
        · exact q
      exact .inr (.inr ⟨by simp [this], t, lt, by simp⟩)
    | tells p =>
      -- nobody sleeps any more, and who lies down has the lock: what he waits for hasn't been said yet
      simp only [hears_at, At.told_lies, At.told_sleeps, or_false] at h
      simp only [hears_at, hears_through, At.told_sleeps, false_and, or_false]
      rcases hu (.inl h) with e | ⟨v, lv, c⟩ | ⟨no, _⟩
      · exact .inl e
      · have : v ≠ t := by intro e; subst e; simp [p, Tell.comes] at c
        exact .inr ⟨v, lv, by simpa [this] using c⟩
      · simp [h] at no
    | _ =>
      -- (this one, if it's he: what he has to tell is as it was, or he had nothing)
      rcases hu at_u with e | ⟨v, lv, c⟩ | ⟨z, v, lv, c⟩
      · exact .inl (by simpa using e)
      · by_cases e : v = t
        · subst e
          first
          | exact .inr (.inl ⟨v, lv, by simpa using c⟩)
          | simp_all [Tell.comes]
        · exact .inr (.inl ⟨v, lv, comes v e c⟩)
      · by_cases e : v = t
        · subst e
          first
          | exact .inr (.inr ⟨asleep z, v, lv, by simpa using c⟩)
          | simp_all
        · exact .inr (.inr ⟨asleep z, v, lv, tells v e c⟩)
  · have same : u = t := Classical.byContradiction fun ne => still_there (others d ne)
    subst same
    cases d with
    | lies p e => simp only [goes_at, goes_through, ite_true, At.lies.injEq, reduceCtorEq, or_false] at h ⊢; exact .inl (h ▸ e)
    | sleeps p =>
      simp only [goes_at, goes_through, goes_tell, ite_true, At.sleeps.injEq, reduceCtorEq, false_or] at h ⊢
      subst h
      rcases hu (.inl p) with e | c | ⟨no, _⟩
      · exact .inl e
      · exact .inr (.inl c)
      · simp [p] at no
    | _ => simp_all

theorem items_kept {n : Nat} {s s' : All} {t : Nat} (r : Right n s) (lt : t < n) (d : Does n s t s') :
    s'.file + s'.off ≤ s'.items + sum (fun u => (s'.at_ u).item) n := by
  have h := r.items
  have over := r.over t lt
  -- what one thread's change is to the sum
  have but : ∀ p {q}, s.at_ t = q → sum (fun u => (if u = t then p else s.at_ u).item) n + q.item = sum (fun u => (s.at_ u).item) n + p.item := by
    intro p q e
    have := sum_but_one (f := fun u => (if u = t then p else s.at_ u).item) (g := fun u => (s.at_ u).item) lt (fun u ne => by simp [ne])
    simpa [e] using this
  have none : At.away.item = 0 ∧ At.checks.item = 0 ∧ At.begins.item = 1 := ⟨rfl, rfl, rfl⟩
  cases d <;> simp only [goes_at, goes_items, goes_file, goes_off, hears_at, hears_items, hears_file, hears_off, At.told_item]
  case begins i p e => have := but .begins p; omega
  case looks p => have : _ + 1 = _ + 1 := but (.looks s.through) p; omega
  case takes seen k p le => have : _ + 1 = _ + 0 := but .checks p; omega
  case noRoom seen k p le _ => have : _ + 1 = _ + 1 := but (.asksTheFile seen) p; omega
  case next seen k p le => have : _ + 1 = _ + 0 := but .checks p; omega
  case noNext seen p => have : _ + 1 = _ + 1 := but (.looksAgain seen) p; omega
  case none seen p z => have : _ + 1 = _ + 0 := but .away p; have := over seen p; omega
  case some seen p _ => have : _ + 1 = _ + 1 := but (.says seen) p; omega
  case says seen p _ => have : _ + 1 = _ + 1 := but (.wants seen) p; omega
  case has seen p _ => have : _ + 1 = _ + 1 := but (.has seen) p; omega
  case goesOn seen p _ => have : _ + 1 = _ + 1 := but .goesOn p; omega
  case lies seen p _ => have : _ + 1 = _ + 1 := but (.lies seen) p; omega
  case sleeps seen p => have : _ + 1 = _ + 1 := but (.sleeps seen) p; omega
  case stirs seen p => have : _ + 1 = _ + 1 := but (.wants seen) p; omega
  case again p => have : _ + 1 = _ + 1 := but .begins p; omega
  case done p _ => have := but .away p; omega
  case putsOff p _ => have := but .begins p; omega
  all_goals exact h

theorem sum_zero (n : Nat) : sum (fun _ => 0) n = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [sum, ih]

theorem right {n d : Nat} {s : All} (r : Reaches n d s) : Right n s := by
  induction r with
  | start =>
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp [At.sawBefore, At.lacks]
  | step _ lt d ih =>
    exact ⟨before_kept ih lt d, looked_kept ih lt d, waits_kept ih d, told_kept ih lt d, over_kept ih d, silent_kept ih d, items_kept ih lt d⟩

/-- **When all items are done, nothing is left of the file, and nothing is put off any more.** -/
theorem all_is_checked {n d : Nat} {s : All} (r : Reaches n d s) (none : s.items = 0) (all : ∀ t, t < n → s.at_ t = .away) :
    s.file = 0 ∧ s.off = 0 := by
  have h := (right r).items
  have zero : sum (fun t => (s.at_ t).item) n = 0 := by
    rw [sum_same (g := fun _ => 0) fun t lt => by simp [all t lt, At.item]]
    exact sum_zero n
  omega

/-- **Nobody sleeps for good: as long as one does, another one is there whose next step waits for nobody.** -/
theorem somebody_goes_on {n d : Nat} {s : All} (r : Reaches n d s) {t k : Nat} (lt : t < n) (h : s.at_ t = .sleeps k) :
    ∃ u s', u < n ∧ (s.at_ u ≠ .away ∨ s.tell u ≠ .silent) ∧ (∀ k, s.at_ u ≠ .sleeps k) ∧ Does n s u s' := by
  have right := right r
  have waiting : (s.at_ t).waits := by simp [h, At.waits]
  -- whoever has something to tell doesn't sleep
  have awake : ∀ v, v < n → s.tell v ≠ .silent → ∀ k, s.at_ v ≠ .sleeps k := by
    intro v lv c k p
    exact c (right.silent v lv (by simp [p, At.waits]))
  -- whoever has the lock goes on, and so does whoever wants it where nobody has it
  have turn : (∃ v, v < n ∧ (s.at_ v).hasTurn) → ∃ u s', u < n ∧ (s.at_ u ≠ .away ∨ s.tell u ≠ .silent) ∧ (∀ k, s.at_ u ≠ .sleeps k) ∧ Does n s u s' := by
    rintro ⟨v, lv, c⟩
    cases p : s.at_ v <;> simp [p, At.hasTurn] at c
    case has k =>
      by_cases e : k = s.through
      · exact ⟨v, _, lv, .inl (by simp [p]), by simp [p], .lies p e⟩
      · exact ⟨v, _, lv, .inl (by simp [p]), by simp [p], .goesOn p e⟩
    case lies k => exact ⟨v, _, lv, .inl (by simp [p]), by simp [p], .sleeps p⟩
  -- and so does whoever has begun to tell
  have telling : ∀ v, v < n → (s.tell v).comes ∨ s.tell v = .tells →
      ∃ u s', u < n ∧ (s.at_ u ≠ .away ∨ s.tell u ≠ .silent) ∧ (∀ k, s.at_ u ≠ .sleeps k) ∧ Does n s u s' := by
    intro v lv c
    cases p : s.tell v <;> simp [p, Tell.comes] at c
    case asks => exact ⟨v, _, lv, .inr (by simp [p]), awake v lv (by simp [p]), .somebody p ⟨t, lt, waiting⟩⟩
    case knocks =>
      by_cases held : ∃ v, v < n ∧ (s.at_ v).hasTurn
      · exact turn held
      · exact ⟨v, _, lv, .inr (by simp [p]), awake v lv (by simp [p]), .knocks p fun u lu c => held ⟨u, lu, c⟩⟩
    case tells => exact ⟨v, _, lv, .inr (by simp [p]), awake v lv (by simp [p]), .tells p⟩
  rcases right.told t lt k (.inr h) with e | ⟨v, lv, c⟩ | ⟨_, v, lv, c⟩
  · -- nobody was through since it looked: so somebody is busy
    obtain ⟨v, lv, b⟩ := right.waits t lt (by simp [h, At.lacks, e])
    cases q : s.tell v
    case silent =>
      have p : s.at_ v = .checks := by simpa [All.isBusy, q] using b
      exact ⟨v, _, lv, .inl (by simp [p]), by simp [p], .done p q⟩
    case isOver =>
      have no := awake v lv (by simp [q])
      have there : s.at_ v ≠ .away ∨ s.tell v ≠ .silent := .inr (by simp [q])
      have quiet := right.silent v lv
      cases p : s.at_ v
      case away => exact ⟨v, _, lv, there, no, .raises q (by simp [p, At.mayTell])⟩
      case checks => exact ⟨v, _, lv, there, no, .raises q (by simp [p, At.mayTell])⟩
      case says => exact ⟨v, _, lv, there, no, .raises q (by simp [p, At.mayTell])⟩
      case begins => exact ⟨v, _, lv, there, no, .looks p⟩
      case looks => exact ⟨v, _, lv, there, no, .noRoom p (Nat.zero_le _) (.inl rfl)⟩
      case asksTheFile => exact ⟨v, _, lv, there, no, .noNext p⟩
      case looksAgain =>
        by_cases z : s.off = 0
        · exact ⟨v, _, lv, there, no, .none p z⟩
        · exact ⟨v, _, lv, there, no, .some p z⟩
      all_goals simp [p, q, At.waits] at quiet
    case asks => exact telling v lv (.inl (by simp [q, Tell.comes]))
    case knocks => exact telling v lv (.inl (by simp [q, Tell.comes]))
    case tells => exact telling v lv (.inr q)
  · exact telling v lv (.inl c)
  · exact telling v lv (.inr c)

/-- As in `Does`, but whoever is through goes on without a look whether somebody waits. -/
inductive Silent (n : Nat) : All → Nat → All → Prop
  | does {s t s'} : Does n s t s' → Silent n s t s'
  | goesOn {s t} : s.tell t = .isOver → Silent n s t ({ s with through := s.through + 1 }.hears t .silent)

inductive ReachesSilently (n d : Nat) : All → Prop
  | start : ReachesSilently n d ⟨d, d, 0, 0, fun _ => .away, fun _ => .silent⟩
  | step {s s'} (t : Nat) : ReachesSilently n d s → t < n → Silent n s t s' → ReachesSilently n d s'

/-- **Control.** Of two threads one can sleep then, with a declaration that's put off, where the other one is gone and no item is left. -/
theorem who_says_nothing : ∃ s, ReachesSilently 2 2 s ∧ s.at_ 0 = .sleeps 1 ∧ s.at_ 1 = .away ∧ s.tell 1 = .silent ∧ s.items = 0 ∧ s.off = 1 := by
  have r := ReachesSilently.start (n := 2) (d := 2)
  -- both take one of the file
  have r := r.step 0 (by omega) (.does (.begins (i := 1) rfl rfl))
  have r := r.step 0 (by omega) (.does (.looks rfl))
  have r := r.step 0 (by omega) (.does (.noRoom (k := 0) rfl (Nat.le_refl _) (.inl rfl)))
  have r := r.step 0 (by omega) (.does (.next (k := 1) rfl (by decide)))
  have r := r.step 1 (by omega) (.does (.begins (i := 0) rfl rfl))
  have r := r.step 1 (by omega) (.does (.looks rfl))
  have r := r.step 1 (by omega) (.does (.noRoom (k := 0) rfl (Nat.le_refl _) (.inl rfl)))
  have r := r.step 1 (by omega) (.does (.next (k := 0) rfl (by decide)))
  -- the first one puts its own off, and waits for the other one
  have r := r.step 0 (by omega) (.does (.putsOff rfl rfl))
  have r := r.step 0 (by omega) (.goesOn rfl)
  have r := r.step 0 (by omega) (.does (.looks rfl))
  have r := r.step 0 (by omega) (.does (.noRoom (k := 1) rfl (Nat.le_refl _) (.inr ⟨1, by omega, rfl⟩)))
  have r := r.step 0 (by omega) (.does (.noNext rfl))
  have r := r.step 0 (by omega) (.does (.some rfl (by decide)))
  have r := r.step 0 (by omega) (.does (.says rfl rfl))
  have r := r.step 0 (by omega) (.does (.has rfl fun u lt => by
    rcases u with _ | _ | u
    · exact id
    · exact id
    · omega))
  have r := r.step 0 (by omega) (.does (.lies rfl rfl))
  have r := r.step 0 (by omega) (.does (.sleeps rfl))
  -- who is through, and says nothing
  have r := r.step 1 (by omega) (.does (.done rfl rfl))
  have r := r.step 1 (by omega) (.goesOn rfl)
  exact ⟨_, r, rfl, rfl, rfl, rfl, rfl⟩

#print axioms as_with_one_lock
#print axioms all_is_checked
#print axioms somebody_goes_on
#print axioms who_says_nothing

end LooksBeforeItTakes
