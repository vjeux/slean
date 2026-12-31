/-!
# When the files that an import takes were there (`engines/slean-olean-abi/src/reader.rs`, `ports/slean-lean/src/env/fs_view.rs`, spec 044 FR22)

Stock Lean's import reads its modules' files one after the other, each where its walk comes to the module. A build puts a module in its place after those that it imports. So whoever has read a
new module, and then what that imports, has that new, too.

Ours takes a file as another import of the process has asked for it since this one began: many of a build's imports ask for the same thousands of files. That one may have asked before a build put a new
one there, and the module that imports it, which this import has read by then, may be a new one. So each version of a file that the process reads gets a number once it's read, from a clock that counts
on. Whoever asks for a file notes what the clock said before. And what was asked before the latest number of the files that an import has taken is asked again. So it is with a directory, which says that a
module has no file of its own: then its package may have it.

What has to hold: **the files that an import takes are what somebody finds who begins when it does, and reads them one after the other, in the same order** (`one_after_the_other`), each of them before
the import has it. So where stock Lean's walk can't have a new module over an old one that this imports, ours can't either (`never_a_new_one_over_an_old_one`). A control has what it's like without the
rule (`Controls.a_new_one_over_an_old_one`).

And an environment that an earlier import has made is given to a later one once each of its files has been asked since that one began, and is still the same. Then it's what somebody finds who begins when
the later one does (`given_again`), whoever asked, and in whichever order. So one import asks for all that had begun before it did (`began ≤ a.found`), and one that begins later asks again.

| here | in the code | as read |
|---|---|---|
| `Answer.seen`, `Answer.numbered` | `engines/slean-olean-abi/src/reader.rs` `saw_a_file` | `72c3404b` |
| `Took.takes` | `engines/slean-olean-abi/src/reader.rs` `takes` | `065dbd26` |
| `Took.isTooEarly` | `engines/slean-olean-abi/src/reader.rs` `is_too_early` | `40a57165` |
| `Takes`, of a module's own files; `Answer`: asked again, and the same | `engines/slean-olean-abi/src/reader.rs` `shared_read` | `fdd23512` |
| `Answer`: read now, and nobody has this version, or nobody has it any more (on Windows, spec 003 FR17) | `engines/slean-olean-abi/src/reader.rs` `shared_note` | `95ca8f55` |
| `since ≤ asked`, and `Took.isTooEarly` of a region | `engines/slean-olean-abi/src/reader.rs` `SharedRegion::found_the_same` | `49ca9b61` |
| `Answer.clocked`: what the clock said before the question | `engines/slean-olean-abi/src/reader.rs` `same_identity` | `22cc104f` |
| the same, where the bytes are compared | `engines/slean-olean-abi/src/reader.rs` `same_digest` | `2335bad2` |
| `Took` of an import's walk, and of the one that follows it: `⟨0, 0⟩`; between the two, of each file whose bytes are compared for the second, what the first had taken before it | `engines/slean-olean-abi/src/reader.rs` `reading_for` | `783b80fe` |
| all of these, of packs | `ports/slean-lean/src/env/fs_view.rs` `pack` | `3fb701b3` |
| the same, of which file is at a path | `ports/slean-lean/src/env/fs_view.rs` `asked` | `c73cfcfe` |
| the same, of a directory, by which something isn't there | `ports/slean-lean/src/env/fs_view.rs` `has` | `d5c5157a` |
| `Answer` of a directory: listed now, or asked again and the same | `ports/slean-lean/src/env/fs_view.rs` `listed` | `ad212894` |
| the same: no directory had the module when the import asked, and one has it now | `ports/slean-lean/src/env/pack_read.rs` `find_at` | `b385e47e` |
| one version of a package's pack | `ports/slean-lean/src/env/import_walk.rs` `Walk::in_pack` | `f80984aa` |
| `Answer`: modules' own files, asked for ahead of the walk | `ports/slean-lean/src/env/import_walk.rs` `read_ahead` | `b980d734` |
| `given_again`: each file asked again | `engines/slean-olean-abi/src/reader.rs` `first_changed` | `53cc26e1` |
| the same: of an environment that a process keeps | `ports/slean-lean/src/elab/import.rs` `stale_file` | `f05e97d1` |
| `given_again`: which imports an answer is for: `began ≤ a.found` | `ports/slean-lean/src/env/session_base.rs` `base_of` | `edb03243` |
| `since`, which the clock hadn't come to before | `ports/slean-lean/src/env/fs_view.rs` `begin_import_in` | `1891d19e` |
| the same: of a program that goes through the imports itself | `ports/slean-lean/src/env/module_data.rs` `import_modules_core` | `e8051caf` |

What's taken for granted (`Files.stays`): a path that has led to another version meanwhile doesn't lead back to the one before; and a file is the same version if its identity is, where the
kernel has said that this tells of every change (`Told::All`), and else if its bytes were compared (spec 011 FR32), of a pack those that `slean_pack::install::open` compares. Of a directory that had been left alone for three seconds before it was listed, its identity tells which names
it has; any other one is asked for each name that its listing lacks.

Not here: an old module over a new one that it imports. Who reads one after the other finds that, too, if a build comes in between, and what the two prove together may be false, as in stock Lean. But where both
lie in one pack ours hasn't got that: an import that comes to another version of a package's pack than it has modules of already is walked once more (`Walk::in_pack`). And
that a name is there is no answer that anything goes by, since whoever reads the file asks it itself. In which directory of the search path a package lies is asked once an import
(proofs/PackageOnce.lean); stock Lean 4.36 asks it once a process. (Whoever reads files for an import ahead of its walk, on other threads, `read_ahead`, asks for them as another import would that began
when this one did: each of his answers is an `Answer` with its own `clocked`. What other threads take there doesn't count for the walk, whose thread has a `Took` of its own; where that thread reads some of them, too, the
walk has taken those before it begins, and asks the more often. It asks for each file itself, and is given such an answer only where `isTooEarly` says no.) And a walk whose files others read ahead of it says itself, once it's over, that each is still there.
-/

namespace MomentsOfAnImport

variable {Path Version : Type}

/-- What's at each path, at each moment. -/
structure Files (Path Version : Type) where
  there : Nat → Path → Version
  stays : ∀ {p t t' t''}, t ≤ t' → t' ≤ t'' → there t p = there t'' p → there t' p = there t p

/-- What the process knows of a file as an import takes it, at the moment `taken`: it read `version` at the moment `first`, which it didn't have then, and gave it the number `seen` after that. And at
the moment `found` somebody found that it's still that, who had looked before what the clock said: `asked`. -/
structure Answer (fs : Files Path Version) (clock : Nat → Nat) where
  path : Path
  version : Version
  first : Nat
  seen : Nat
  found : Nat
  asked : Nat
  taken : Nat
  was_there : fs.there first path = version
  still_there : fs.there found path = version
  since_first : first ≤ found
  before : found ≤ taken
  /-- The clock comes to the number once it was read, not before. -/
  numbered : ∀ t, seen ≤ clock t → first ≤ t
  clocked : ∃ t, t ≤ found ∧ clock t = asked

section

variable {fs : Files Path Version} {clock : Nat → Nat}

/-- `TOOK`: of what an import has taken, the latest number, and the latest of the others. -/
structure Took where
  latest : Nat
  next : Nat

/-- `takes` -/
def Took.takes (s : Took) (seen : Nat) : Took := if seen > s.latest then ⟨seen, s.latest⟩ else if seen = s.latest then s else ⟨s.latest, max s.next seen⟩

/-- `is_too_early` -/
def Took.isTooEarly (s : Took) (asked seen : Nat) : Bool := asked < if seen = s.latest then s.next else s.latest

/-- An import that began when the clock came to `since` takes these, one after the other; nothing was taken after the moment `t` yet. -/
def Takes (since : Nat) : Nat → Took → List (Answer fs clock) → Prop
  | _, _, [] => True
  | t, s, a :: rest => t ≤ a.taken ∧ since ≤ a.asked ∧ s.isTooEarly a.asked a.seen = false ∧ Takes since a.taken (s.takes a.seen) rest

/-- Who reads these files one after the other, from the moment `m` on, finds what the import takes, and has read each before that takes it. -/
def Reads : Nat → List (Answer fs clock) → Prop
  | _, [] => True
  | m, a :: rest => ∃ m', m ≤ m' ∧ m' ≤ a.taken ∧ fs.there m' a.path = a.version ∧ Reads m' rest

/-- A number is one version's of one file, which was read when it got that. -/
def OneEach (answers : List (Answer fs clock)) : Prop := ∀ a ∈ answers, ∀ b ∈ answers, a.seen = b.seen → a.first = b.first

/-- `s` has the latest of these numbers, and the latest of the others. -/
def Took.IsOf (s : Took) (numbers : List Nat) : Prop := ∀ n ∈ numbers, n ≤ s.latest ∧ (n ≠ s.latest → n ≤ s.next)

theorem Took.IsOf.takes {s : Took} {numbers : List Nat} (h : s.IsOf numbers) (seen : Nat) : (s.takes seen).IsOf (seen :: numbers) := by
  intro n hn
  unfold Took.takes
  rcases List.mem_cons.1 hn with rfl | hn
  · split <;> (try split) <;> (try dsimp only) <;> omega
  · have := h n hn
    split <;> (try split) <;> (try dsimp only) <;> omega

/-- An answer that isn't too early was asked for after each of the others that the import has taken was seen. -/
theorem Took.IsOf.others {s : Took} {numbers : List Nat} (h : s.IsOf numbers) {asked seen : Nat} (fresh : s.isTooEarly asked seen = false) {n : Nat} (hn : n ∈ numbers) (other : n ≠ seen) :
    n ≤ asked := by
  have := h n hn
  simp only [Took.isTooEarly, decide_eq_false_iff_not, Nat.not_lt] at fresh
  split at fresh <;> omega

/-- `before` is what the import has taken, and `m` where the one is who reads one after the other: when the last of these was seen first, or where the import began, if that's later. -/
theorem reads_on {since began : Nat} (begins : ∀ t, since ≤ clock t → began ≤ t) (answers before : List (Answer fs clock)) (one : OneEach (before ++ answers)) {s : Took} (of : s.IsOf (before.map (·.seen)))
    {m t : Nat} (at_ : ∀ u, began ≤ u → (∀ b ∈ before, b.first ≤ u) → m ≤ u) (takes : Takes since t s answers) : Reads m answers := by
  induction answers generalizing s m t before with
  | nil => trivial
  | cons a rest ih =>
    obtain ⟨_, asked_since, fresh, takes⟩ := takes
    obtain ⟨u, u_found, asked⟩ := a.clocked
    have m_found : m ≤ a.found := at_ _ (Nat.le_trans (begins u (asked ▸ asked_since)) u_found) fun b hb => by
      by_cases e : b.seen = a.seen
      · rw [one b (by simp [hb]) a (by simp) e]
        exact a.since_first
      · exact Nat.le_trans (b.numbered u (asked ▸ of.others fresh (List.mem_map_of_mem hb) e)) u_found
    have m'_found : max m a.first ≤ a.found := Nat.max_le.2 ⟨m_found, a.since_first⟩
    refine ⟨max m a.first, Nat.le_max_left .., Nat.le_trans m'_found a.before, ?_, ih (a :: before) ?_ (by simpa using of.takes a.seen) (fun u b h => ?_) takes⟩
    · rw [fs.stays (Nat.le_max_right ..) m'_found (a.was_there.trans a.still_there.symm), a.was_there]
    · have there {x : Answer fs clock} (h : x ∈ a :: before ++ rest) : x ∈ before ++ a :: rest := by
        rcases List.mem_append.1 h with h | h
        · rcases List.mem_cons.1 h with rfl | h
          · simp
          · simp [h]
        · simp [h]
      exact fun x hx y hy => one x (there hx) y (there hy)
    · exact Nat.max_le.2 ⟨at_ u b fun c hc => h c (List.mem_cons_of_mem _ hc), h a (List.mem_cons_self ..)⟩

/-- **The files that an import takes are what somebody finds who begins when it does, and reads them one after the other, in the same order.** -/
theorem one_after_the_other {since began : Nat} (answers : List (Answer fs clock)) (one : OneEach answers) (begins : ∀ t, since ≤ clock t → began ≤ t) (takes : Takes since began ⟨0, 0⟩ answers) :
    Reads began answers :=
  reads_on begins answers [] one (fun _ h => absurd h (by simp)) (fun _ b _ => b) takes

/-- **An environment that's given again:** an earlier import has read its files one after the other. Each was asked again since a later import began, and is still the same. Then they are what somebody finds
who begins when the later one does: the answers `later` are of the same files, in the same order, each `taken` at the moment `now`. -/
theorem given_again {m began now : Nat} {answers later : List (Answer fs clock)} (read : Reads m answers) (began_now : began ≤ now) (made : ∀ a ∈ answers, a.taken ≤ now)
    (same : answers.map (fun a => (a.path, a.version)) = later.map fun a => (a.path, a.version)) (asked : ∀ a ∈ later, began ≤ a.found ∧ a.taken = now) : Reads began later := by
  suffices Reads (max m began) later by
    cases later with
    | nil => trivial
    | cons a rest => obtain ⟨m', l, r⟩ := this; exact ⟨m', Nat.le_trans (Nat.le_max_right ..) l, r⟩
  induction answers generalizing m later with
  | nil => cases later with
    | nil => trivial
    | cons _ _ => simp at same
  | cons a rest ih => cases later with
    | nil => simp at same
    | cons b others =>
      simp only [List.map_cons, List.cons.injEq, Prod.mk.injEq] at same
      obtain ⟨m', l, u, e, r⟩ := read
      obtain ⟨b_found, b_taken⟩ := asked b (List.mem_cons_self ..)
      have old := made a (List.mem_cons_self ..)
      refine ⟨max m' began, by omega, by omega, ?_, ih r (fun x h => made x (List.mem_cons_of_mem _ h)) same.2 fun x h => asked x (List.mem_cons_of_mem _ h)⟩
      rw [← same.1.1, ← same.1.2]
      by_cases c : began ≤ m'
      · rwa [Nat.max_eq_left c]
      · have there : fs.there b.found a.path = a.version := by rw [same.1.1, same.1.2, b.still_there]
        rw [Nat.max_eq_right (by omega), fs.stays (by omega : m' ≤ began) b_found (e.trans there.symm), e]

theorem Reads.after {answers : List (Answer fs clock)} {m : Nat} (r : Reads m answers) {a : Answer fs clock} (h : a ∈ answers) : ∃ m', m ≤ m' ∧ m' ≤ a.taken ∧ fs.there m' a.path = a.version := by
  induction answers generalizing m with
  | nil => cases h
  | cons b rest ih =>
    obtain ⟨m', l, u, e, r⟩ := r
    rcases List.mem_cons.1 h with rfl | h
    · exact ⟨m', l, u, e⟩
    · obtain ⟨n, l', u', e'⟩ := ih r h
      exact ⟨n, Nat.le_trans l l', u', e'⟩

/-- **So it never has a new module over an old one that this imports:** a build puts the new `y` there at the moment `built`, and only then `x`; whoever takes `x`, and then `y`, has the new one. -/
theorem never_a_new_one_over_an_old_one {since began : Nat} (x y : Answer fs clock) (rest before : List (Answer fs clock)) (one : OneEach (before ++ x :: rest))
    (begins : ∀ t, since ≤ clock t → began ≤ t) (takes : Takes since began ⟨0, 0⟩ (before ++ x :: rest)) (h : y ∈ rest)
    (built : Nat) (x_after : ∀ t, fs.there t x.path = x.version → built ≤ t) (old : Version) (gone : ∀ t, built ≤ t → fs.there t y.path ≠ old) : y.version ≠ old := by
  have r := one_after_the_other _ one begins takes
  have from_x : ∀ (before : List (Answer fs clock)) {m : Nat}, Reads m (before ++ x :: rest) → ∃ m', fs.there m' x.path = x.version ∧ Reads m' rest := by
    intro before
    induction before with
    | nil => intro m r; obtain ⟨m', _, _, e, r⟩ := r; exact ⟨m', e, r⟩
    | cons b bs ih => intro m r; obtain ⟨m', _, _, _, r⟩ := r; exact ih r
  obtain ⟨m, e, r⟩ := from_x before r
  obtain ⟨m', l, _, e'⟩ := r.after h
  exact fun o => gone m' (Nat.le_trans (x_after m e) l) (e'.trans o)

end

/-! ## Controls -/

namespace Controls

/-- `0` is `Y`, `1` is `X`, which imports it. A build puts the new versions there: that of `Y` at the moment `3`, that of `X` at `5`. -/
def built : Files Nat Nat where
  there t p := if p = 0 then (if t < 3 then 1 else 2) else if t < 5 then 1 else 2
  stays {p t t' t''} a b := by
    show (_ : Nat) = _ → (_ : Nat) = _
    by_cases h : p = 0 <;> simp only [h, ite_true, ite_false] <;> intro e <;> split at e <;> split at e <;> split <;> omega

/-- The clock is `1` as an import begins. Another one has read the old `Y` at the moment `2`, which got the number `2`; this one reads the new `X` at `6`, which gets the number `3`. -/
def ticks (t : Nat) : Nat := if t = 0 then 0 else if t < 2 then 1 else if t < 6 then 2 else 3

def newX : Answer built ticks where
  path := 1
  version := 2
  first := 6
  seen := 3
  found := 6
  asked := 2
  taken := 7
  was_there := rfl
  still_there := rfl
  since_first := by omega
  before := by omega
  numbered t := by unfold ticks; split <;> (try split) <;> (try split) <;> omega
  clocked := ⟨5, by omega, rfl⟩

def oldY : Answer built ticks where
  path := 0
  version := 1
  first := 2
  seen := 2
  found := 2
  asked := 1
  taken := 8
  was_there := rfl
  still_there := rfl
  since_first := by omega
  before := by omega
  numbered t := by unfold ticks; split <;> (try split) <;> (try split) <;> omega
  clocked := ⟨1, by omega, rfl⟩

/-- Both were asked for since the import began, which was all that it went by until Dec 28, 2026. With `x := 1` in the old `Y` and `theorem t : x = 2` in the new `X`, that's a proof of `1 = 2`. (The kernel
took one of `994 = 996`.) By the rule the answer for `Y` is too early: `X` was seen after it. And nobody who reads one after the other finds both. -/
theorem a_new_one_over_an_old_one :
    (1 ≤ newX.asked ∧ 1 ≤ oldY.asked) ∧ (Took.takes ⟨0, 0⟩ newX.seen).isTooEarly oldY.asked oldY.seen = true ∧ ¬Reads 1 [newX, oldY] := by
  refine ⟨⟨by decide, by decide⟩, by decide, fun ⟨m, _, _, x, n, l, _, y, _⟩ => ?_⟩
  have x : (if m < 5 then 1 else 2) = 2 := x
  have y : (if n < 3 then 1 else 2) = 1 := y
  split at x <;> split at y <;> omega

end Controls

end MomentsOfAnImport

#print axioms MomentsOfAnImport.one_after_the_other
#print axioms MomentsOfAnImport.never_a_new_one_over_an_old_one
#print axioms MomentsOfAnImport.given_again
#print axioms MomentsOfAnImport.Controls.a_new_one_over_an_old_one
