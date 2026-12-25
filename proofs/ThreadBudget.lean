/-!
# The process's budget of threads, and a list worked on by several (`engines/slean-base/src/concurrency.rs`, spec 010 FR58)

Two small things that much else stands on, for any number of threads and steps:

1. `taken` is always the helpers lent and the places held less the threads that wait, so it's 0 when nobody has anything;
   and a lend leaves at most the budget's threads at work (`taken_is_what_is_out`, `a_lend_stays_within`).
2. `run_map` works out each index once, and what it puts together is `f`'s value at each (`each_index_once`): its
   `expect("each index taken once")` never fails.

## What a step is

`taken` is one atomic number, and each step below is one operation on it, so their order is all there is to them; no other
memory is told by it (its orderings are relaxed for that reason). `acquire` reads the number again until its exchange finds
what it read: the step is that exchange. `set_budget` is a step as well, but not one between `acquire`'s look at the cap and
its exchange: programs set the budget before they spread any work.

In `run_map` an index is taken by one atomic addition. A worker keeps what it has worked out to itself and puts it with the
others' once it finds no index left: `got` is all of it, the workers' own lists too, since only what's there when all have
returned counts.

| code | step |
|---|---|
| `Budget::acquire`, `acquire_for_work`, `acquire_worker` | `lend` |
| `Permits` dropped | `back` |
| `Budget::yielding`, `Budget::resting`: before `f`; after it, or as it panics | `waits`; `goesOn` |
| `Budget::occupying`: before `f`; after it, or as it panics | `comes`; `leaves` |
| `set_budget` | `setCap` |
| `run_map`: `next.fetch_add` below `n`; not below it | `take`; `past` |
| `run_map`: `f`'s value | `put` |

Not here: how many helpers join and when (`run_spread`, `wave_gained`), and the memory that they have room for
(`WorkersMemory`), which decide how fast work goes and not what comes of it.
-/

namespace ThreadBudget

structure Budget where
  /-- Its threads, the one asking included. -/
  cap : Nat
  taken : Int := 0
  /-- Helpers lent, by all `Permits` that there are. -/
  lent : Nat := 0
  /-- Threads in `occupying`. -/
  held : Nat := 0
  /-- Threads in `yielding`. -/
  waiting : Nat := 0

/-- How many helpers `acquire` lends of the `want` that it would. -/
def share (b : Budget) (want : Nat) : Nat := min want ((b.cap : Int) - 1 - b.taken).toNat

inductive Step : Budget → Budget → Prop where
  | lend (want : Nat) {b} : Step b { b with taken := b.taken + share b want, lent := b.lent + share b want }
  | back (n : Nat) {b} (h : n ≤ b.lent) : Step b { b with taken := b.taken - n, lent := b.lent - n }
  | waits {b} : Step b { b with taken := b.taken - 1, waiting := b.waiting + 1 }
  | goesOn {b} (h : 0 < b.waiting) : Step b { b with taken := b.taken + 1, waiting := b.waiting - 1 }
  | comes {b} : Step b { b with taken := b.taken + 1, held := b.held + 1 }
  | leaves {b} (h : 0 < b.held) : Step b { b with taken := b.taken - 1, held := b.held - 1 }
  | setCap (n : Nat) {b} (h : 1 ≤ n) : Step b { b with cap := n }

inductive Reachable : Budget → Prop where
  | init (n : Nat) (h : 1 ≤ n) : Reachable { cap := n }
  | step {b b'} (h : Reachable b) (st : Step b b') : Reachable b'

/-- **Theorem 1.** The number is what is out: helpers lent and places held, less the threads that wait. -/
theorem taken_is_what_is_out {b : Budget} (h : Reachable b) :
    b.taken = b.lent + b.held - b.waiting ∧ (b.lent = 0 → b.held = 0 → b.waiting = 0 → b.taken = 0) := by
  have : b.taken = b.lent + b.held - b.waiting := by
    induction h with
    | init => simp
    | step _ st ih => cases st <;> simp only [] at * <;> omega
  exact ⟨this, fun _ _ _ => by omega⟩

/-- **Theorem 2.** Where `acquire` lends any helper, those at work then, the thread that asked included, are at most the
budget's threads: helpers, and holders of places, less those that wait. (A thread that comes back from a wait, or comes to
hold a place, never waits for one, so there may be more at other times; then nothing is lent.) -/
theorem a_lend_stays_within {b : Budget} (h : Reachable b) (want : Nat) (hs : 0 < share b want) :
    b.lent + share b want + b.held + 1 ≤ b.cap + b.waiting := by
  have := (taken_is_what_is_out h).1
  unfold share at *; omega

/-! ## `run_map` -/

structure Work (R : Type) where
  /-- The next index that nobody has taken. -/
  next : Nat := 0
  /-- The index at which a worker is. -/
  busy : Nat → Option Nat := fun _ => none
  got : List (Nat × R) := []

inductive Does {R : Type} (n : Nat) (f : Nat → R) : Work R → Work R → Prop where
  | take (w : Nat) {s} (h : s.busy w = none) (hn : s.next < n) :
      Does n f s { s with next := s.next + 1, busy := fun v => if v = w then some s.next else s.busy v }
  | past {s} (hn : n ≤ s.next) : Does n f s { s with next := s.next + 1 }
  | put (w i : Nat) {s} (h : s.busy w = some i) :
      Does n f s { s with busy := fun v => if v = w then none else s.busy v, got := (i, f i) :: s.got }

inductive Done {R : Type} (n : Nat) (f : Nat → R) : Work R → Prop where
  | init : Done n f {}
  | step {s s'} (h : Done n f s) (st : Does n f s s') : Done n f s'

structure Inv {R : Type} (n : Nat) (f : Nat → R) (s : Work R) : Prop where
  busy : ∀ w i, s.busy w = some i → i < s.next ∧ i < n ∧ ∀ r, (i, r) ∉ s.got
  one : ∀ v w i, s.busy v = some i → s.busy w = some i → v = w
  got : ∀ i r, (i, r) ∈ s.got → i < s.next ∧ i < n ∧ r = f i
  nodup : (s.got.map (·.1)).Nodup
  all : ∀ i, i < s.next → i < n → (∃ w, s.busy w = some i) ∨ (i, f i) ∈ s.got

theorem inv {R : Type} {n : Nat} {f : Nat → R} {s : Work R} (h : Done n f s) : Inv n f s := by
  induction h with
  | init => constructor <;> simp
  | step _ st I =>
    obtain ⟨h1, h2, h3, h4, h5⟩ := I
    cases st with
    | take w h hn => constructor <;> grind
    | past hn => constructor <;> grind
    | put w i h =>
      constructor
      case nodup =>
        refine List.nodup_cons.mpr ⟨fun hm => ?_, h4⟩
        obtain ⟨⟨j, r⟩, hj, hji⟩ := List.mem_map.mp hm
        have hji : j = i := hji
        subst hji; exact (h1 w j h).2.2 r hj
      all_goals grind

/-- **Theorem 3.** When every worker has returned (each found no index left: `next` is past them), every index below `n` was
worked out once, there is nothing else, and each has `f`'s value. -/
theorem each_index_once {R : Type} {n : Nat} {f : Nat → R} {s : Work R} (h : Done n f s) (hn : n ≤ s.next)
    (hb : ∀ w, s.busy w = none) :
    (∀ i r, (i, r) ∈ s.got ↔ i < n ∧ r = f i) ∧ (s.got.map (·.1)).Nodup := by
  have I := inv h
  refine ⟨fun i r => ⟨fun hm => (I.got i r hm).2, fun ⟨hi, hr⟩ => ?_⟩, I.nodup⟩
  subst hr
  rcases I.all i (by omega) hi with ⟨w, hw⟩ | hm
  · rw [hb w] at hw; cases hw
  · exact hm

/-! ## A control -/

/-- What theorem 2 can't say: helpers lent while a thread waits are too many once it goes on. The budget has two threads;
three are at work: the helper, the one that asked for it and the one that's back. And then nothing more is lent. -/
theorem more_than_the_budget_for_a_while :
    ∃ b, Reachable b ∧ b.cap = 2 ∧ b.lent + 1 + 1 > b.cap ∧ ∀ want, share b want = 0 := by
  have h := Reachable.init 2 (by decide)
  have h := h.step .waits
  have h := h.step (.lend 2)
  have h := h.step (.goesOn (by decide))
  exact ⟨_, h, rfl, by decide, fun want => by simp [share]⟩

#print axioms taken_is_what_is_out
#print axioms a_lend_stays_within
#print axioms each_index_once
#print axioms more_than_the_budget_for_a_while

end ThreadBudget
