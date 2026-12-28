import Search
open Fences

/-!
# The desks, where a processor lets a thread read an old value (`engines/slean-base/src/desks.rs`, spec 010 FR116)

`proofs/NobodySleepsBesideWork.lean` proves for any number of threads that nobody sleeps beside work, and takes each step as seen by all at once. A processor may let a thread read what was there before
(ARM more than x86). So here the same steps are gone through with memory orders as the code has them, for a few threads: `Search/Weak.lean` says what a thread may read by Rust's rules, and
`Search/Fences.lean` what the desks do.

It found one before the desks landed: with `-j 1` a run could hang, since whoever gave a run's room back and whoever put something down for it could each look before the other one's write was there. That
was wrong by Rust's rules, and an ARM processor without atomic operations of one instruction (ARMv8.0) can show it; x86, Macs and newer ARM servers can't. The two fences that keep it in order
(`Queue::puts`, `Run::has_more_room`) are in the code since, and are two of the five below.

**What's asked below**, each as a `#guard`: Lean runs it as this file is built, and an answer that isn't so is an error.

1. What `Search/Weak.lean` lets threads read is right for 15 small programs whose answers are known.
2. In nine programs of the desks with the code's fences, all that's handed in is begun, whatever anybody reads: no state can be come to from which nobody goes on.
3. With one fence left out one of them hangs, for each of the five that are needed. The other two may go, by themselves and together: whoever takes one out needn't be afraid of that.

**What a yes means** is proved, and not what the search does: `Search.never` says yes only of a set of states that has the start, has whatever comes next from each, and no wrong one (`never_right`); and
`Search.sometimes` only of a way there (`sometimes_right`). That these functions give what Lean's compiler makes of them isn't proved, as with every `#guard`.

**Not here:** a thread that leaves there what it has found, since it's another run's than what it still keeps something of: it goes on as after `I.found` (`I.arrives`, `I.looksForOne`), and then
looks again (`I.look`); more threads than each program has; which piece it is; what comes of the work. A run without a number of its own always has room, and whoever gives a place of its back looks no
further (`Run::has_more_room`): the programs with room for 1,000 are such runs, and in none of them is room given back. And that a thread reads what's written only because of what it does afterwards ("load buffering"), which the
rules allow with `Relaxed`: four such reads were gone through by hand (`Run::has_room`, `is_over`, a desk's `count`, `HIGHEST`), and each is a hint that's asked again behind a lock or a change.

| here | in the code | as read |
|---|---|---|
| `I.lockQ` to `I.unlockQ`, `I.counts` | `engines/slean-base/src/desks.rs` `Queue::puts` | `4987e8ad` |
| `I.takes`: the count goes down | `engines/slean-base/src/desks.rs` `Queue::takes` | `16f53383` |
| `I.roomThere`, `I.sets`: `HIGHEST` anew | `engines/slean-base/src/desks.rs` `in_queue` | `164b361a` |
| `I.needed`, `I.firstNeeded`, `I.first` | `engines/slean-base/src/desks.rs` `from_the_queue` | `34171a3e` |
| their order: what needs a thread, the desks, and the queue once more | `engines/slean-base/src/desks.rs` `next` | `87cb27b8` |
| `I.takes`: the room | `engines/slean-base/src/desks.rs` `takes_one` | `d0f975a5` |
| `I.puts`, `I.counted` | `engines/slean-base/src/desks.rs` `Lies::there` | `5faa3f54` |
| `I.wakes`, `I.pop`, `I.back`, `I.again` | `engines/slean-base/src/desks.rs` `wakes` | `3bbc3ed1` |
| `I.comes`, `I.oneComes` | `engines/slean-base/src/desks.rs` `one_comes` | `6933deb4` |
| `I.gives`, `I.looksQueued` | `engines/slean-base/src/desks.rs` `Run::has_more_room` | `34984311` |
| the same, for a job's own room | `engines/slean-base/src/desks.rs` `Job::is_left` | `47f6f12b` |
| `I.looksForOne` | `engines/slean-base/src/desks.rs` `looks_for_one` | `fda2b434` |
| `I.hasPlace`, `I.lastPlace` | `engines/slean-base/src/desks.rs` `has_a_place` | `d49b6e3a` |
| `I.looksHigh`, `I.looksDesk`, `I.lastHigh`, `I.lastDesk` | `engines/slean-base/src/desks.rs` `is_anything` | `f98a6a78` |
| `I.look`, `I.cut` | `engines/slean-base/src/desks.rs` `looks_at_the_desks` | `5281d97a` |
| `I.found` | `engines/slean-base/src/desks.rs` `Items::next` | `99ef5885` |
| `I.arrives` | `engines/slean-base/src/desks.rs` `arrives` | `7b95eceb` |
| `I.list`, `I.place`, `I.getsUp` | `engines/slean-base/src/desks.rs` `Sleeper::lies_down` | `cd943677` |
| `I.sleep` | `engines/slean-base/src/desks.rs` `Sleeper::sleeps` | `c9171694` |
| `Mem.with_ DL`: what the desk's own thread changes there | `engines/slean-base/src/desks.rs` `Desk::has_its_own` | `7d3694b9` |
| `PLACES`: a place counts 100 here, and whoever comes 1 | `engines/slean-base/src/desks.rs` `A_PLACE` | `657401a2` |
| the same | `engines/slean-base/src/desks.rs` `ONE_COMES` | `77c20c60` |
-/

/-- `f` of each at the same time. -/
def each {α β : Type} (these : List α) (f : α → β) : List β := (these.map fun a => Task.spawn (prio := .dedicated) fun _ => f a).map (·.get)

def neverHangs (f : Form) (p : Prog) : Bool := Search.never (nexts f p) p.start (hangs f p)
def canHang (f : Form) (p : Prog) : Bool := Search.sometimes (nexts f p) p.start (hangs f p)

/-- What's known of a form of the desks: whether each program goes on to its end, whatever anybody reads; or that one of them doesn't. -/
def isSo : Bool × Form → Bool
  | (true, f) => (each programs (canHang f)).any id
  | (false, f) => (each programs (neverHangs f)).all id

#guard Weak.known.all Weak.isRight
#guard isSo (false, {})
#guard (each (without.map fun (_, isNeeded, f) => (isNeeded, f)) isSo).all id

/-- What 2. says of a program. -/
theorem goes_on {f : Form} {p : Prog} (h : neverHangs f p = true) : ∀ s, Search.Reachable (nexts f p) p.start s → hangs f p s = false := Search.never_right h

/-- What 3. says of a form that lacks a fence. -/
theorem hangs_somewhere {f : Form} {p : Prog} (h : canHang f p = true) : ∃ s, Search.Reachable (nexts f p) p.start s ∧ hangs f p s = true := Search.sometimes_right h

#print axioms goes_on
#print axioms hangs_somewhere
