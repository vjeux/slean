/-!
# Two numbers in one word (`Word`, `Free`, `low`, `whole` in `engines/slean-rt-core/src/task_queue.rs`, spec 010 FR100)

While the queue's word is closed one addition of 64 bits draws the places for what's queued and says who begins. From the lowest bit on it has: whether it's open; how many more tasks there are than may run
(`Counts.over`), 2^25 more than it is, in 26 bits; and the next place, in 37 bits.

* `adds_is`: an addition changes the two numbers as it should, also below 0 and where the places come round, as long as the first one stays between -2^25 and 2^25.
* It stays there. `Adds.fits`: it isn't above that, though many threads add to it before the first one that sees how high it is has opened it. And it isn't below: never less than how many workers there may be, below 0
  (`Right.closed`), and with more than `MANY` of them it's never closed.
* `whole_is`: a task and its slot know a place by its 37 bits alone, and whoever looks where that one stands makes the whole place of it by `head`. That's right if it's less than 2^36 away from there. So no task may lie claimed and
  without a thread while 2^36 others begin. (That one gets a thread is `proofs/TaskWakeups.lean`'s.)

* `free_adds`: the same for the other word, `Free`, which has how many may begin and how many workers are idle.

The functions and numbers that this is about, as they were when it was last read against them (spec 003 FR35):

| here | in the code | as read |
|---|---|---|
| `new` | `engines/slean-rt-core/src/task_queue.rs` `Word::new` | `397528b2` |
| `adds` | `engines/slean-rt-core/src/task_queue.rs` `Word::adds` | `12c9a70b` |
| `isOpen` | `engines/slean-rt-core/src/task_queue.rs` `Word::is_open` | `f9fb8002` |
| `over` | `engines/slean-rt-core/src/task_queue.rs` `Word::over` | `47001c08` |
| `next` | `engines/slean-rt-core/src/task_queue.rs` `Word::next` | `b76fcade` |
| `low` | `engines/slean-rt-core/src/task_queue.rs` `low` | `6789d61b` |
| `whole` | `engines/slean-rt-core/src/task_queue.rs` `whole` | `f7dec9e9` |
| 1 | `engines/slean-rt-core/src/task_queue.rs` `OPEN` | `ac8f0793` |
| 2 | `engines/slean-rt-core/src/task_queue.rs` `ONE` | `7cb0360c` |
| 2^27 | `engines/slean-rt-core/src/task_queue.rs` `PLACE` | `7fcb7f0c` |
| 2^25 | `engines/slean-rt-core/src/task_queue.rs` `MIDDLE` | `021d5339` |
| `many` | `engines/slean-rt-core/src/task_queue.rs` `MANY` | `8a46268f` |
| 4 | `engines/slean-rt-core/src/task_queue.rs` `MANY_AT_ONCE` | `df8d8dd8` |
| `free` | `engines/slean-rt-core/src/task_queue.rs` `Free::new` | `53955057` |
| `isOpen` | `engines/slean-rt-core/src/task_queue.rs` `Free::is_open` | `f9fb8002` |
| `places` | `engines/slean-rt-core/src/task_queue.rs` `Free::places` | `2826b49d` |
| `idle` | `engines/slean-rt-core/src/task_queue.rs` `Free::idle` | `03f4c861` |
| 2 | `engines/slean-rt-core/src/task_queue.rs` `IDLE` | `aa5a2707` |
| 2^32 | `engines/slean-rt-core/src/task_queue.rs` `MAY` | `e857d40f` |
-/

namespace Tasks.Word

/-- `x as u64`. -/
def u64 (x : Int) : Nat := (x % 2 ^ 64).toNat

def new (tail : Nat) (over : Int) : Nat := tail * 2 ^ 27 % 2 ^ 64 ||| u64 (over + 2 ^ 25) * 2 % 2 ^ 64
def adds (n : Nat) (over : Int) : Nat := (n * 2 ^ 27 % 2 ^ 64 + u64 over * 2 % 2 ^ 64) % 2 ^ 64
def isOpen (w : Nat) : Bool := w % 2 = 1
def over (w : Nat) : Int := (w / 2 % 2 ^ 26 : Nat) - 2 ^ 25
def next (w : Nat) : Nat := w / 2 ^ 27

def low (place : Nat) : Nat := place % 2 ^ 37
/-- `as i64`. -/
def i64 (x : Nat) : Int := if x < 2 ^ 63 then x else x - 2 ^ 64
def whole (low head : Nat) : Nat := (head + u64 (i64 (u64 (low - head) * 2 ^ 27 % 2 ^ 64) / 2 ^ 27)) % 2 ^ 64

/-- What `Queue::closes` puts there. (The highest 27 bits of `tail` have no room.) -/
theorem new_is {t : Nat} {o : Int} (h : -2 ^ 25 ≤ o ∧ o < 2 ^ 25) : isOpen (new t o) = false ∧ over (new t o) = o ∧ next (new t o) = low t ∧ new t o < 2 ^ 64 := by
  have e : u64 (o + 2 ^ 25) = (o + 2 ^ 25).toNat := by unfold u64; omega
  have s : (o + 2 ^ 25).toNat * 2 % 2 ^ 64 < 2 ^ 27 := by omega
  have up : t * 2 ^ 27 % 2 ^ 64 = 2 ^ 27 * (t % 2 ^ 37) := by omega
  unfold new
  rw [e, up, ← Nat.two_pow_add_eq_or_of_lt s]
  unfold isOpen over next low
  refine ⟨decide_eq_false ?_, ?_, ?_, ?_⟩ <;> omega

/-- **One addition draws `n` places and changes the number by `x`,** also below 0; -/
theorem adds_is {w n : Nat} {x : Int} (hx : -2 ^ 25 ≤ over w + x ∧ over w + x < 2 ^ 25) :
    over ((w + adds n x) % 2 ^ 64) = over w + x ∧ next ((w + adds n x) % 2 ^ 64) = low (next w + n) := by
  unfold over next low adds u64 at *
  refine ⟨?_, ?_⟩ <;> omega
/-- and an open word stays open, whatever is added to it, as a closed one stays closed. -/
theorem adds_open (w n : Nat) (x : Int) : isOpen ((w + adds n x) % 2 ^ 64) = isOpen w := by
  unfold isOpen adds u64
  exact decide_eq_decide.mpr (by omega)

/-- `MANY`. -/
def many : Int := 2 ^ 24 - 8
/-- What the number is after some additions to a closed word, and how many threads are `late`: whoever finds that `many` were there before he added his has the word opened next, and adds nothing until then. -/
inductive Adds : Int → Nat → Prop where
  | closes {o : Int} (h : o < many) : Adds o 0
  | adds {o x : Int} {late : Nat} (a : Adds o late) (h : o < many) (hx : x ≤ 4) : Adds (o + x) late
  | late {o x : Int} {late : Nat} (a : Adds o late) (h : many ≤ o) (hx : x ≤ 4) : Adds (o + x) (late + 1)

/-- **It isn't too high for its 26 bits,** with as many threads as Linux ever has at once (2^22). -/
theorem Adds.fits {o : Int} {late : Nat} (a : Adds o late) (h : late ≤ 2 ^ 22) : o < 2 ^ 25 := by
  have up : ∀ {o : Int} {late : Nat}, Adds o late → o < many + 4 * (late + 1) := fun a => by
    unfold many
    induction a with
    | closes h => unfold many at h; omega
    | adds _ h hx => unfold many at h; omega
    | late _ _ hx ih => omega
  have := up a; unfold many at this; omega

/-- **A place that's less than 2^36 away from `head` is known by its 37 bits.** -/
theorem whole_is {p h : Nat} (hp : p < 2 ^ 64) (d : -2 ^ 36 ≤ (p : Int) - h ∧ (p : Int) - h < 2 ^ 36) : whole (low p) h = p := by
  unfold whole low i64 u64
  split <;> omega

/-! ### The other word (`Free`)

Whether it's open; from the second bit on, how many workers are idle, in 31 bits; and how many tasks may begin, in 32. As few are idle as may begin, or fewer (`Counts.Free`), and that's never more than there may be workers (`Right.free`), of which there are no more than
`MANY` where it's closed. So neither ever has too few bits. -/

def free (places idle : Nat) : Nat := places * 2 ^ 32 % 2 ^ 64 ||| idle * 2 % 2 ^ 64
def places (w : Nat) : Nat := w / 2 ^ 32
def idle (w : Nat) : Nat := w % 2 ^ 32 / 2

/-- What `Queue::closes` puts there, or `Queue::begins_at_once`. -/
theorem free_is {p i : Nat} (hp : p < 2 ^ 32) (hi : i < 2 ^ 31) : isOpen (free p i) = false ∧ places (free p i) = p ∧ idle (free p i) = i ∧ free p i < 2 ^ 64 := by
  have up : p * 2 ^ 32 % 2 ^ 64 = 2 ^ 32 * p := by omega
  have s : i * 2 % 2 ^ 64 < 2 ^ 32 := by omega
  unfold free
  rw [up, ← Nat.two_pow_add_eq_or_of_lt s]
  unfold isOpen places idle
  refine ⟨decide_eq_false ?_, ?_, ?_, ?_⟩ <;> omega
/-- **One addition for an end after which nothing is queued:** one more may begin, and one more is idle. -/
theorem free_adds {w : Nat} (hp : places w + 1 < 2 ^ 32) (hi : idle w + 1 < 2 ^ 31) : places ((w + (2 ^ 32 + 2)) % 2 ^ 64) = places w + 1 ∧ idle ((w + (2 ^ 32 + 2)) % 2 ^ 64) = idle w + 1 := by
  unfold places idle at *
  refine ⟨?_, ?_⟩ <;> omega
/-- An open one stays open by it, as a closed one stays closed. -/
theorem free_open (w : Nat) : isOpen ((w + (2 ^ 32 + 2)) % 2 ^ 64) = isOpen w := by
  unfold isOpen
  exact decide_eq_decide.mpr (by omega)

end Tasks.Word

#print axioms Tasks.Word.new_is
#print axioms Tasks.Word.adds_is
#print axioms Tasks.Word.adds_open
#print axioms Tasks.Word.Adds.fits
#print axioms Tasks.Word.whole_is
#print axioms Tasks.Word.free_is
#print axioms Tasks.Word.free_adds
#print axioms Tasks.Word.free_open
