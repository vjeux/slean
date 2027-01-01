/-!
# What the kernel knows of objects by their identity (`ports/slean-kernel-lean/src/known.rs`, spec 014 FR108)

The kernel keeps a value for each environment that it took something into, and for each import, and finds it by the address of the map that lies in
Lean's environment. A build asks for each declaration of each session, on every processor. So the table lies in parts, each with a lock of its own,
and any thread tidies: it lets go of what nobody but the table has any more.

This file has the table as the code has it, for any objects and addresses, any number of parts, threads and steps, and any choice of the part that an
address belongs to, and proves that

1. whoever has an object is told what was noted of it last, or that nothing was: whatever anybody tidied, released or put at an address that was free
   again (`answer_right`);
2. so the number of parts changes no answer, nor does who tidies, what and when (`parts_say_the_same`): with one part it is the table as it was;
3. whoever walks through the parts one after the other finds every object that somebody has all the while, with what was noted of it last, and of no
   object something else than that (`a_walk_finds_it`, `a_walk_finds_nothing_else`).

## What a step is

What a thread does with a part's lock held is one step: a look, a change, or taking out one of those that nobody else has. That one tidying takes out
many is many such steps; that it goes from part to part, letting go of the lock in between, means only that others' steps lie between its own. What
was taken out is released later, without a lock, by a step of its own, or forgotten (where a region was freed since): until then it's in `out`.

Taken as given: Lean's reference counts say how many have an object (`SessionRefcount.lean`); nothing new gets an address where something lies; and
who holds a reference besides the table is counted in `others` (of an object that isn't counted, as those of a module's file are, nobody knows it: the
code takes none of these out, `is_left`, so `tidy` never is one's step). An import's maps are on a list as well until they're made (`lean_obj::later`), and that list gives nobody a map either:
so its reference isn't counted in `others`, as the table's own isn't. `is_left` knows of it by what the list itself says of the map, `is_listed`: it says so before it lets go, and `is_left` reads
the count before it reads that. So where the count is two and the map is said to be listed, one of the two was the list's when the count was read. The table gives nobody the object itself, only what was noted of it. So once
`others` is 0 it stays 0, though the thread that sees it holds only one part's lock.

| code | step |
|---|---|
| `lean_alloc_object`; `lean_inc_ref`; `lean_dec_ref` | `make`; `again`; `drop`, `last` (it's freed), `left` (the table has it still) |
| `Known::note` with `If::Any`, or where nothing was; else none | `note` |
| `Table::tidy`, for each that it takes out: `Noted::is_left` | `tidy` |
| `Noted::release` | `release`; `forget` |
| `Known::of` | `answer` |
| `Known::each` | a look at each part, in some state each: `s.table p` |

`If::New` where something is there already changes nothing, and the code releases what it was given: no step.

| here | in the code | as read |
|---|---|---|
| `part` | `ports/slean-kernel-lean/src/known.rs` `Known::part` | `48966249` |
| `answer` | `ports/slean-kernel-lean/src/known.rs` `Known::of` | `e9d1adac` |
| `Step.note` | `ports/slean-kernel-lean/src/known.rs` `Known::note` | `52491ef8` |
| `Step.note`, `Step.tidy` | `ports/slean-kernel-lean/src/known.rs` `Table::note` | `6b5f3371` |
| `Step.tidy` | `ports/slean-kernel-lean/src/known.rs` `Table::tidy` | `56d4f1ca` |
| `Step.tidy`: when | `ports/slean-kernel-lean/src/known.rs` `Known::let_go` | `a76c8b13` |
| `s.others o = 0` | `ports/slean-kernel-lean/src/known.rs` `Noted::is_left` | `db95d52e` |
| `Step.release`, `Step.forget` | `ports/slean-kernel-lean/src/known.rs` `Noted::release` | `ef892505` |
| `s.table p` | `ports/slean-kernel-lean/src/known.rs` `Known::each` | `74b6fcd6` |
| who asks: an environment's constants | `ports/slean-kernel-lean/src/records.rs` `of` | `a6545ab7` |
| who notes: an environment's constants | `ports/slean-kernel-lean/src/records.rs` `note` | `bf60197f` |
| who notes: an import | `ports/slean-kernel-lean/src/records.rs` `note_import` | `c42881d6` |
| who asks: an import | `ports/slean-kernel-lean/src/records.rs` `import` | `036451b4` |
| the same: by its map | `ports/slean-kernel-lean/src/records.rs` `given_by` | `9d452f30` |
| who walks: the environments of one import | `ports/slean-kernel-lean/src/records.rs` `over` | `4dccb563` |
| who walks: the imports whose constants are read once for all, which stay | `ports/slean-kernel-lean/src/records.rs` `reads_for_all` | `0b17da77` |
| who walks: whether there are any of another one | `ports/slean-kernel-lean/src/records.rs` `are_others` | `b43d3d80` |
-/

namespace KnownInParts

variable {Addr Obj Rec : Type}

/-- The process at one moment. -/
structure State (Addr Obj Rec : Type) where
  /-- The object that lies at an address. -/
  lies : Addr → Option Obj
  /-- How many references there are to an object besides the table's. -/
  others : Obj → Nat
  /-- It was taken out of the table and isn't released yet. -/
  out : Obj → Bool
  /-- The table: of each part, what it has at an address. -/
  table : Nat → Addr → Option (Obj × Rec)
  /-- What was noted last of an object, ever. (The code has no such thing: it's what the answers are held against.) -/
  noted : Obj → Option Rec
  /-- Whether the object was ever made. Each is made once: the next one at its address is another. -/
  made : Obj → Bool

def empty : State Addr Obj Rec where
  lies _ := none
  others _ := 0
  out _ := false
  table _ _ := none
  noted _ := none
  made _ := false

/-- `f`, but `v` at `k`. -/
def upd {α β : Type} [DecidableEq α] (f : α → β) (k : α) (v : β) : α → β := fun x => if x = k then v else f x

theorem upd_same {α β : Type} [DecidableEq α] (f : α → β) (k : α) (v : β) : upd f k v k = v := by simp [upd]
theorem upd_other {α β : Type} [DecidableEq α] (f : α → β) {k x : α} (v : β) (h : x ≠ k) : upd f k v x = f x := by simp [upd, h]

/-- What programs do, on any thread. -/
inductive Event (Obj Rec : Type) where
  | make (o : Obj)
  | again (o : Obj)
  | drop (o : Obj)
  | note (o : Obj) (r : Rec)

-- `part` says which part has an address, in any way whatever, and `addr` where an object lies as long as it does.
variable (part : Addr → Nat) (addr : Obj → Addr)

/-- The table with `e` at the address `a`, in the part that this belongs to. -/
def put [DecidableEq Addr] (t : Nat → Addr → Option (Obj × Rec)) (a : Addr) (e : Option (Obj × Rec)) : Nat → Addr → Option (Obj × Rec) :=
  fun p b => if p = part a ∧ b = a then e else t p b

theorem put_same [DecidableEq Addr] (t : Nat → Addr → Option (Obj × Rec)) (a : Addr) (e) : put part t a e (part a) a = e := by simp [put]
theorem put_other [DecidableEq Addr] (t : Nat → Addr → Option (Obj × Rec)) {a b : Addr} (e) (h : b ≠ a) : put part t a e (part b) b = t (part b) b := by
  simp [put, h]

/-- One step of any thread. -/
inductive Step [DecidableEq Addr] [DecidableEq Obj] : State Addr Obj Rec → Option (Event Obj Rec) → State Addr Obj Rec → Prop where
  /-- A new object, where nothing lies. -/
  | make (s) (o) (free : s.lies (addr o) = none) (new : s.made o = false) :
    Step s (some (.make o)) { s with lies := upd s.lies (addr o) (some o), others := upd s.others o 1, made := upd s.made o true }
  /-- Who has it hands it on, or keeps it a second time. -/
  | again (s) (o) (has : 0 < s.others o) : Step s (some (.again o)) { s with others := upd s.others o (s.others o + 1) }
  /-- One of several references goes. -/
  | drop (s) (o) (has : 1 < s.others o) : Step s (some (.drop o)) { s with others := upd s.others o (s.others o - 1) }
  /-- The last one goes, and the table hasn't the object: it's freed. -/
  | last (s) (o) (has : s.others o = 1) (alone : ∀ r, s.table (part (addr o)) (addr o) ≠ some (o, r)) :
    Step s (some (.drop o)) { s with others := upd s.others o 0, lies := upd s.lies (addr o) none }
  /-- The last one goes, and the table has it. -/
  | left (s) (o) (r) (has : s.others o = 1) (kept : s.table (part (addr o)) (addr o) = some (o, r)) :
    Step s (some (.drop o)) { s with others := upd s.others o 0 }
  /-- Who has the object says what is known of it from now on. -/
  | note (s) (o) (r) (has : 0 < s.others o) :
    Step s (some (.note o r)) { s with table := put part s.table (addr o) (some (o, r)), noted := upd s.noted o (some r) }
  /-- Somebody finds one in a part that nobody else has, and takes it out. -/
  | tidy (s) (a) (o) (r) (kept : s.table (part a) a = some (o, r)) (left : s.others o = 0) :
    Step s none { s with table := put part s.table a none, out := upd s.out o true }
  /-- What was taken out is released: nobody had it, so it's freed. -/
  | release (s) (o) (isOut : s.out o = true) : Step s none { s with out := upd s.out o false, lies := upd s.lies (addr o) none }
  /-- Or forgotten: it lies there for good. -/
  | forget (s) (o) (isOut : s.out o = true) : Step s none { s with out := upd s.out o false }

/-- The steps from the start of the process to `s`, and what programs did in them, the last first. -/
inductive Run [DecidableEq Addr] [DecidableEq Obj] : List (Event Obj Rec) → State Addr Obj Rec → Prop where
  | start : Run [] empty
  | step {es s e s'} (run : Run es s) (next : Step part addr s e s') : Run (e.toList ++ es) s'

/-- What `Known::of` says of an object. -/
def answer (s : State Addr Obj Rec) (o : Obj) : Option Rec := (s.table (part (addr o)) (addr o)).map (·.2)

/-- What holds at every moment. -/
structure Good (s : State Addr Obj Rec) : Prop where
  /-- An object that somebody has lies where it lies. -/
  lies : ∀ o, 0 < s.others o → s.lies (addr o) = some o
  /-- What was noted last of one that somebody has is in the table. -/
  there : ∀ o r, 0 < s.others o → s.noted o = some r → s.table (part (addr o)) (addr o) = some (o, r)
  /-- Each entry is of the object that lies at its address, in the address's part, and what was noted of it last. -/
  entry : ∀ p a o r, s.table p a = some (o, r) → p = part a ∧ a = addr o ∧ s.lies a = some o ∧ s.noted o = some r
  /-- What was taken out lies there still, nobody has it, and it's in no part. -/
  out : ∀ o, s.out o = true → s.lies (addr o) = some o ∧ s.others o = 0 ∧ ∀ p a r, s.table p a ≠ some (o, r)
  /-- Nothing is known of an object that was never made. -/
  new : ∀ o, s.made o = false → s.others o = 0 ∧ s.noted o = none ∧ ∀ a, s.lies a ≠ some o

theorem good_empty : Good part addr (empty : State Addr Obj Rec) where
  lies _ h := absurd h (Nat.lt_irrefl 0)
  there _ _ h := absurd h (Nat.lt_irrefl 0)
  entry _ _ _ _ h := nomatch h
  out _ h := nomatch h
  new _ _ := ⟨rfl, rfl, fun _ h => nomatch h⟩

variable [DecidableEq Addr] [DecidableEq Obj]

theorem good_step {s s' : State Addr Obj Rec} {e} (g : Good part addr s) (h : Step part addr s e s') : Good part addr s' := by
  cases h with
  | make o free new =>
    have ⟨n1, n2, n3⟩ := g.new o new
    have pos : ∀ x, 0 < upd s.others o 1 x → x = o ∨ x ≠ o ∧ 0 < s.others x := fun x hx => by
      by_cases e : x = o
      · exact .inl e
      · rw [upd_other _ _ e] at hx; exact .inr ⟨e, hx⟩
    have away : ∀ a x, s.lies a = some x → upd s.lies (addr o) (some o) a = some x := fun a x h => by
      rw [upd_other _ _ (fun h' => by rw [h', free] at h; cases h)]; exact h
    refine ⟨fun x hx => ?_, fun x r hx hn => ?_, fun p a x r ht => ?_, fun x hx => ?_, fun x hx => ?_⟩
    · cases pos x hx with
      | inl e => subst e; exact upd_same ..
      | inr h => exact away _ _ (g.lies x h.2)
    · cases pos x hx with
      | inl e => subst e; exact nomatch n2.symm.trans hn
      | inr h => exact g.there x r h.2 hn
    · have ⟨a1, a2, a3, a4⟩ := g.entry p a x r ht
      exact ⟨a1, a2, away _ _ a3, a4⟩
    · have ⟨a1, a2, a3⟩ := g.out x hx
      have e : x ≠ o := fun h => by subst h; exact n3 _ a1
      exact ⟨away _ _ a1, (upd_other _ _ e).trans a2, a3⟩
    · have e : x ≠ o := fun h => by subst h; exact nomatch (upd_same s.made x true).symm.trans hx
      have ⟨a1, a2, a3⟩ := g.new x ((upd_other s.made true e).symm.trans hx)
      refine ⟨(upd_other _ _ e).trans a1, a2, fun a ha => ?_⟩
      by_cases ea : a = addr o
      · subst ea; exact e (Option.some.inj ((upd_same s.lies (addr o) (some o)).symm.trans ha)).symm
      · exact a3 a ((upd_other s.lies (some o) ea).symm.trans ha)
  | again o has =>
    have pos : ∀ x, 0 < upd s.others o (s.others o + 1) x → 0 < s.others x := fun x hx => by
      by_cases e : x = o
      · subst e; exact has
      · rwa [show upd s.others o (s.others o + 1) x = s.others x from upd_other _ _ e] at hx
    refine ⟨fun x hx => g.lies x (pos x hx), fun x r hx => g.there x r (pos x hx), g.entry, fun x hx => ?_, fun x hx => ?_⟩
    · have ⟨a1, a2, a3⟩ := g.out x hx
      have e : x ≠ o := fun h => by subst h; omega
      exact ⟨a1, (upd_other _ _ e).trans a2, a3⟩
    · have ⟨a1, a2, a3⟩ := g.new x hx
      have e : x ≠ o := fun h => by subst h; omega
      exact ⟨(upd_other _ _ e).trans a1, a2, a3⟩
  | drop o has =>
    have pos : ∀ x, 0 < upd s.others o (s.others o - 1) x → 0 < s.others x := fun x hx => by
      by_cases e : x = o
      · subst e; omega
      · rwa [show upd s.others o (s.others o - 1) x = s.others x from upd_other _ _ e] at hx
    refine ⟨fun x hx => g.lies x (pos x hx), fun x r hx => g.there x r (pos x hx), g.entry, fun x hx => ?_, fun x hx => ?_⟩
    · have ⟨a1, a2, a3⟩ := g.out x hx
      have e : x ≠ o := fun h => by subst h; omega
      exact ⟨a1, (upd_other _ _ e).trans a2, a3⟩
    · have ⟨a1, a2, a3⟩ := g.new x hx
      have e : x ≠ o := fun h => by subst h; omega
      exact ⟨(upd_other _ _ e).trans a1, a2, a3⟩
  | last o has alone =>
    have lo := g.lies o (by omega)
    have pos : ∀ x, 0 < upd s.others o 0 x → x ≠ o ∧ 0 < s.others x := fun x hx => by
      by_cases e : x = o
      · subst e; rw [show upd s.others x 0 x = 0 from upd_same ..] at hx; exact absurd hx (Nat.lt_irrefl 0)
      · rw [show upd s.others o 0 x = s.others x from upd_other _ _ e] at hx; exact ⟨e, hx⟩
    have away : ∀ a x, s.lies a = some x → x ≠ o → upd s.lies (addr o) none a = some x := fun a x h e => by
      rw [show upd s.lies (addr o) none a = s.lies a from upd_other _ _ (fun h' => by rw [h', lo] at h; exact e (Option.some.inj h).symm)]
      exact h
    refine ⟨fun x hx => away _ _ (g.lies x (pos x hx).2) (pos x hx).1, fun x r hx => g.there x r (pos x hx).2, fun p a x r ht => ?_,
      fun x hx => ?_, fun x hx => ?_⟩
    · have ⟨a1, a2, a3, a4⟩ := g.entry p a x r ht
      refine ⟨a1, a2, away _ _ a3 (fun h => ?_), a4⟩
      subst h; subst a1; subst a2; exact alone r ht
    · have ⟨a1, a2, a3⟩ := g.out x hx
      have e : x ≠ o := fun h => by subst h; omega
      exact ⟨away _ _ a1 e, (upd_other _ _ e).trans a2, a3⟩
    · have ⟨a1, a2, a3⟩ := g.new x hx
      have e : x ≠ o := fun h => by subst h; omega
      refine ⟨(upd_other _ _ e).trans a1, a2, fun a ha => ?_⟩
      by_cases ea : a = addr o
      · subst ea; exact nomatch (upd_same s.lies (addr o) none).symm.trans ha
      · exact a3 a ((upd_other s.lies none ea).symm.trans ha)
  | left o r has kept =>
    have pos : ∀ x, 0 < upd s.others o 0 x → 0 < s.others x := fun x hx => by
      by_cases e : x = o
      · subst e; omega
      · rwa [show upd s.others o 0 x = s.others x from upd_other _ _ e] at hx
    refine ⟨fun x hx => g.lies x (pos x hx), fun x r hx => g.there x r (pos x hx), g.entry, fun x hx => ?_, fun x hx => ?_⟩
    · have ⟨a1, a2, a3⟩ := g.out x hx
      have e : x ≠ o := fun h => by subst h; omega
      exact ⟨a1, (upd_other _ _ e).trans a2, a3⟩
    · have ⟨a1, a2, a3⟩ := g.new x hx
      have e : x ≠ o := fun h => by subst h; omega
      exact ⟨(upd_other _ _ e).trans a1, a2, a3⟩
  | note o r has =>
    have lo := g.lies o has
    have others : ∀ p a x q, put part s.table (addr o) (some (o, r)) p a = some (x, q) → x ≠ o → s.table p a = some (x, q) := fun p a x q h e => by
      unfold put at h
      split at h
      · cases h; exact absurd rfl e
      · exact h
    refine ⟨g.lies, fun x q hx hn => ?_, fun p a x q ht => ?_, fun x hx => ?_, fun x hx => ?_⟩
    · by_cases e : x = o
      · subst e
        cases (upd_same s.noted x (some r)).symm.trans hn
        exact put_same ..
      · replace hn := (upd_other s.noted (some r) e).symm.trans hn
        have ha : addr x ≠ addr o := fun h => by
          have l := g.lies x hx; rw [h, lo] at l; exact e (Option.some.inj l).symm
        exact (put_other _ _ _ ha).trans (g.there x q hx hn)
    · by_cases e : x = o
      · subst e
        change (if p = part (addr x) ∧ a = addr x then some (x, r) else s.table p a) = some (x, q) at ht
        split at ht
        · next h => cases ht; exact ⟨h.2 ▸ h.1, h.2, h.2 ▸ lo, upd_same ..⟩
        · next h =>
          have ⟨a1, a2, _⟩ := g.entry p a x q ht
          exact absurd ⟨a2 ▸ a1, a2⟩ h
      · have ⟨a1, a2, a3, a4⟩ := g.entry p a x q (others p a x q ht e)
        exact ⟨a1, a2, a3, (upd_other _ _ e).trans a4⟩
    · have ⟨a1, a2, a3⟩ := g.out x hx
      have e : x ≠ o := fun h => by subst h; omega
      exact ⟨a1, a2, fun p a q h => a3 p a q (others p a x q h e)⟩
    · have ⟨a1, a2, a3⟩ := g.new x hx
      have e : x ≠ o := fun h => by subst h; omega
      exact ⟨a1, (upd_other _ _ e).trans a2, a3⟩
  | tidy a o r kept left =>
    have ⟨_, ea, lo, _⟩ := g.entry _ _ _ _ kept
    have less : ∀ p b x q, put part s.table a none p b = some (x, q) → ¬(p = part a ∧ b = a) ∧ s.table p b = some (x, q) := fun p b x q h => by
      unfold put at h
      split at h
      · cases h
      · next n => exact ⟨n, h⟩
    refine ⟨g.lies, fun x q hx hn => ?_, fun p b x q ht => g.entry p b x q (less p b x q ht).2, fun x hx => ?_, g.new⟩
    · have t := g.there x q hx hn
      have ha : addr x ≠ a := fun h => by
        rw [h, kept] at t; cases t
        exact absurd (left ▸ hx : 0 < 0) (Nat.lt_irrefl 0)
      exact (put_other _ _ _ ha).trans t
    · by_cases e : x = o
      · subst e
        refine ⟨ea ▸ lo, left, fun p b q h => ?_⟩
        have ⟨n, t⟩ := less p b x q h
        have ⟨b1, b2, _⟩ := g.entry p b x q t
        exact n ⟨by rw [b1, b2, ea], by rw [b2, ea]⟩
      · replace hx := (upd_other s.out true e).symm.trans hx
        have ⟨a1, a2, a3⟩ := g.out x hx
        exact ⟨a1, a2, fun p b q h => a3 p b q (less p b x q h).2⟩
  | release o isOut =>
    have ⟨lo, no, nt⟩ := g.out o isOut
    have away : ∀ a x, s.lies a = some x → x ≠ o → upd s.lies (addr o) none a = some x := fun a x h e => by
      rw [show upd s.lies (addr o) none a = s.lies a from upd_other _ _ (fun h' => by rw [h', lo] at h; exact e (Option.some.inj h).symm)]
      exact h
    refine ⟨fun x hx => away _ _ (g.lies x hx) (fun h => ?_), g.there, fun p a x r ht => ?_, fun x hx => ?_, fun x hx => ?_⟩
    · subst h; exact absurd hx (by simp only [no]; exact Nat.lt_irrefl 0)
    · have ⟨a1, a2, a3, a4⟩ := g.entry p a x r ht
      exact ⟨a1, a2, away _ _ a3 (fun h => by subst h; exact nt p a r ht), a4⟩
    · by_cases e : x = o
      · subst e; exact nomatch (upd_same s.out x false).symm.trans hx
      · replace hx := (upd_other s.out false e).symm.trans hx
        have ⟨a1, a2, a3⟩ := g.out x hx
        exact ⟨away _ _ a1 e, a2, a3⟩
    · have ⟨a1, a2, a3⟩ := g.new x hx
      refine ⟨a1, a2, fun a ha => ?_⟩
      by_cases ea : a = addr o
      · subst ea; exact nomatch (upd_same s.lies (addr o) none).symm.trans ha
      · exact a3 a ((upd_other s.lies none ea).symm.trans ha)
  | forget o isOut =>
    refine ⟨g.lies, g.there, g.entry, fun x hx => ?_, g.new⟩
    by_cases e : x = o
    · subst e; exact nomatch (upd_same s.out x false).symm.trans hx
    · exact g.out x ((upd_other s.out false e).symm.trans hx)

theorem good_run {es} {s : State Addr Obj Rec} (h : Run part addr es s) : Good part addr s := by
  induction h with
  | start => exact good_empty part addr
  | step _ next ih => exact good_step part addr ih next

/-- **Whoever has an object is told what was noted of it last**, or that nothing was: whatever anybody tidied. -/
theorem answer_right {es} {s : State Addr Obj Rec} (h : Run part addr es s) {o} (has : 0 < s.others o) : answer part addr s o = s.noted o := by
  have g := good_run part addr h
  cases n : s.noted o with
  | some r => rw [answer, g.there o r has n]; rfl
  | none =>
    cases t : s.table (part (addr o)) (addr o) with
    | none => rw [answer, t]; rfl
    | some e =>
      have ⟨_, _, l, m⟩ := g.entry _ _ e.1 e.2 t
      rw [g.lies o has] at l
      rw [← Option.some.inj l, n] at m; cases m

/-- **A walk finds what somebody has:** whenever the part that its address belongs to is looked at, it's there, with what was noted of it last. -/
theorem a_walk_finds_it {es} {s : State Addr Obj Rec} (h : Run part addr es s) {o r} (has : 0 < s.others o) (n : s.noted o = some r) :
    s.table (part (addr o)) (addr o) = some (o, r) :=
  (good_run part addr h).there o r has n

/-- **And nothing else:** whatever a part has is what was noted last of an object. -/
theorem a_walk_finds_nothing_else {es} {s : State Addr Obj Rec} (h : Run part addr es s) {p a o r} (t : s.table p a = some (o, r)) :
    s.noted o = some r :=
  ((good_run part addr h).entry p a o r t).2.2.2

/-- What programs did says what was noted of each object, and who has it. -/
def saidOf : List (Event Obj Rec) → Obj → Option Rec
  | [], _ => none
  | .note o r :: es, x => if x = o then some r else saidOf es x
  | _ :: es, x => saidOf es x

def hasOf : List (Event Obj Rec) → Obj → Nat
  | [], _ => 0
  | .make o :: es, x => if x = o then 1 else hasOf es x
  | .again o :: es, x => if x = o then hasOf es o + 1 else hasOf es x
  | .drop o :: es, x => if x = o then hasOf es o - 1 else hasOf es x
  | _ :: es, x => hasOf es x

theorem by_events {es} {s : State Addr Obj Rec} (h : Run part addr es s) : s.noted = saidOf es ∧ s.others = hasOf es := by
  induction h with
  | start => exact ⟨rfl, rfl⟩
  | step _ next ih =>
    obtain ⟨i1, i2⟩ := ih
    cases next with
    | make | again => exact ⟨i1, funext fun x => by simp [hasOf, upd, i2]⟩
    | drop => exact ⟨i1, funext fun x => by simp [hasOf, upd, i2]⟩
    | last o has | left o _ has => exact ⟨i1, funext fun x => by simp only [Option.toList, List.cons_append, List.nil_append, hasOf, upd, ← i2, has]⟩
    | note => exact ⟨funext fun x => by simp [saidOf, upd, i1], i2⟩
    | tidy | release | forget => exact ⟨i1, i2⟩

/-- **The number of parts changes no answer**, nor who tidies, what and when. -/
theorem parts_say_the_same (part' : Addr → Nat) {es} {s s' : State Addr Obj Rec} (h : Run part addr es s) (h' : Run part' addr es s') {o}
    (has : 0 < s.others o) : answer part addr s o = answer part' addr s' o := by
  have ⟨n, m⟩ := by_events part addr h
  have ⟨n', m'⟩ := by_events part' addr h'
  rw [answer_right part addr h has, answer_right part' addr h' (by rw [m', ← m]; exact has), n, n']

#print axioms answer_right
#print axioms parts_say_the_same
#print axioms a_walk_finds_it
#print axioms a_walk_finds_nothing_else

end KnownInParts
