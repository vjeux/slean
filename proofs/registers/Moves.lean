import Registers
/-!
# Moves that change nothing, checked

The register allocator puts moves between a function's instructions. The code generator leaves some of them out: those that give a place
the value that it has already, and those that store what nobody reads; and what a move loads from the frame, it takes from a register that
has the same value (slean-ir's `jit/moves.rs`, spec 015 FR112). This file says when that's right, by a check of the result beside what the
allocator made, and proves that whatever the function does on the machine with these moves, it does with the allocator's
(`Moves.same_as_before`), and so what it meant, if the allocator's places are right (`Moves.runs_as_meant`).

`check` is told what is so where each block begins. Who finds that out isn't trusted: it accepts only what is so.
-/

namespace Moves
open Registers

/-- What becomes of a step. A move goes, or takes its value from the register `r`; anything else stays. -/
inductive Fate where
  | stays
  | goes
  | takes (r : Nat)
  deriving DecidableEq, Repr

/-- What is left of a step. -/
def left : Step × Fate → Option Step
  | (.move _ _, .goes) => none
  | (.move _ b, .takes r) => some (.move (.reg r) b)
  | (s, _) => some s

/-- The block with what became of its steps. -/
def leftOf (b : Block) (fs : List Fate) : Block := { b with steps := (b.steps.zip fs).filterMap left }

/-- The function with what became of its steps, block by block. -/
def leftIn (f : Func) (fates : List (List Fate)) : Func := { f with blocks := List.zipWith leftOf f.blocks fates }

/-! ## The check

The places that it looks at have numbers: registers for whole numbers, `regs` of them, and behind these slots of the frame, `places` in
all. -/

structure Frame where
  regs : Nat
  places : Nat
  deriving Repr

def Frame.number (g : Frame) : Place → Option Nat
  | .reg n => if n < g.regs then some n else none
  | .slot n size => if size = 1 ∧ g.regs + n < g.places then some (g.regs + n) else none

def Frame.place (g : Frame) (p : Nat) : Place := if p < g.regs then .reg p else .slot (p - g.regs) 1

/-- For each place, by its number, the registers that have its value too, as far as that's known. -/
abbrev Has := List (List Nat)

def Has.of (h : Has) (p : Nat) : List Nat := (h[p]?).getD []

/-- What is known of a place that got a value which nobody knows: a register has its own. -/
def Frame.alone (g : Frame) (p : Nat) : List Nat := if p < g.regs then [p] else []

/-- Where nothing is known. -/
def Frame.nothing (g : Frame) : Has := (List.range g.places).map g.alone

/-- Whether the places `a` and `b` have the same value: one of them is a register that is known to have the other's. -/
def Frame.same (g : Frame) (h : Has) (a b : Nat) : Bool :=
  if b < g.regs then (h.of a).contains b else a < g.regs && (h.of b).contains a

/-- Whether something was written to the place of this number when `ps` were written. -/
def Frame.hit (g : Frame) (ps : List Place) (p : Nat) : Bool := ps.any (·.meets (g.place p))

/-- After `ps` got other values. -/
def Frame.written (g : Frame) (h : Has) (ps : List Place) : Has :=
  h.mapIdx fun p like => if g.hit ps p then g.alone p else like.filter (!g.hit ps ·)

/-- After a move from `a` to `b`. -/
def Frame.moved (g : Frame) (h : Has) (a b : Nat) : Has :=
  if b < g.regs then
    let like := (h.of a).filter (· != b)
    h.mapIdx fun p l =>
      let others := l.filter (· != b)
      if p = b then b :: like else if p = a ∨ others.any like.contains then b :: others else others
  else h.mapIdx fun p l => if p = b then h.of a else l

/-- What is so behind a step, with the allocator's move. -/
def Frame.after (g : Frame) (h : Has) : Step → Has
  | .inst i => g.written h (i.defs.map (·.place) ++ i.spoiled)
  | .move a b =>
    match g.number a, g.number b with
    | some a, some b => g.moved h a b
    | _, _ => g.written h [b]

/-- The places that are read, once this has become of a step. -/
def reads : Step × Fate → List Place
  | (.inst i, _) => i.uses.map (·.place)
  | (.move a _, .stays) => [a]
  | (.move _ _, .takes r) => [.reg r]
  | (.move _ _, .goes) => []

/-- Whether `p` is a slot that nothing in the function reads. -/
def unread (f : Func) (fates : List (List Fate)) (p : Place) : Bool :=
  !p.isReg && (f.blocks.zip fates).all fun (b, fs) => (b.steps.zip fs).all fun x => (reads x).all (!·.meets p)

/-- Whether what became of a step is right where `h` is so. -/
def right (f : Func) (fates : List (List Fate)) (g : Frame) (h : Has) : Step × Fate → Bool
  | (.move a b, .goes) => unread f fates b ||
    match g.number a, g.number b with
    | some a, some b => g.same h a b
    | _, _ => false
  | (.move a b, .takes r) => r < g.regs && f.forms (.move (.reg r) b) &&
    match g.number a with
    | some a => g.same h a r
    | none => false
  | (_, .stays) => true
  | (.inst _, _) => false

/-- What is so behind the steps, if what became of each is right. -/
def through (f : Func) (fates : List (List Fate)) (g : Frame) (h : Has) : List (Step × Fate) → Option Has
  | [] => some h
  | x :: xs => if right f fates g h x then through f fates g (g.after h x.1) xs else none

/-- Whether all that `less` says is so by `h`. -/
def Has.says (h less : Has) : Bool := (List.range less.length).all fun p => (less.of p).all (h.of p).contains

/-- Whether `f` does with what became of its moves what it does with the allocator's, `begins` being what is so where each block begins. -/
def check (f : Func) (fates : List (List Fate)) (g : Frame) (begins : List Has) : Bool :=
  g.nothing.says ((begins[0]?).getD []) && f.blocks.length == fates.length && f.blocks.length == begins.length &&
  (f.blocks.zip (fates.zip begins)).all fun (b, fs, h) =>
    b.steps.length == fs.length &&
    match through f fates g h (b.steps.zip fs) with
    | none => false
    | some h' => b.next.all fun e => h'.says ((begins[e.to]?).getD [])

/-! ## The proof -/

variable {Val World : Type}

/-- What `h` says is so. -/
def Holds (g : Frame) (h : Has) (m : Place → Val) : Prop := ∀ p r, r ∈ h.of p → r < g.regs ∧ m (g.place p) = m (g.place r)

/-- The two memories differ in slots alone that nothing reads. -/
def Agree (f : Func) (fates : List (List Fate)) (m m' : Place → Val) : Prop := ∀ q, unread f fates q = false → m q = m' q

theorem place_reg {g : Frame} {r : Nat} (h : r < g.regs) : g.place r = .reg r := by simp [Frame.place, h]

theorem number_place {g : Frame} {p : Place} {n : Nat} (h : g.number p = some n) : g.place n = p := by
  cases p with
  | reg k =>
    simp only [Frame.number] at h
    split at h
    · next hk => cases h; exact place_reg hk
    · cases h
  | slot k size =>
    simp only [Frame.number] at h
    split at h
    · next hk => cases h; obtain ⟨rfl, _⟩ := hk; simp [Frame.place]
    · cases h

/-- Two places of other numbers have nothing in common. -/
theorem apart {g : Frame} {p q : Nat} (h : p ≠ q) : (g.place p).meets (g.place q) = false := by
  unfold Frame.place
  split <;> split <;> simp [Place.meets] <;> omega

theorem of_mapIdx {h : Has} {k : Nat → List Nat → List Nat} {p : Nat} (hr : r ∈ Has.of (h.mapIdx k) p) :
    ∃ l, h[p]? = some l ∧ r ∈ k p l := by
  simp only [Has.of, List.getElem?_mapIdx] at hr
  cases e : h[p]? with
  | none => simp [e] at hr
  | some l => exact ⟨l, rfl, by simpa [e] using hr⟩

theorem of_some {h : Has} {p : Nat} {l : List Nat} (e : h[p]? = some l) : h.of p = l := by simp [Has.of, e]

theorem holds_nothing {g : Frame} {m : Place → Val} : Holds g g.nothing m := by
  intro p r hr
  simp only [Has.of, Frame.nothing, List.getElem?_map] at hr
  by_cases hp : p < g.places
  · rw [List.getElem?_range hp] at hr
    simp only [Option.map_some, Option.getD_some, Frame.alone] at hr
    split at hr
    · next hg => simp only [List.mem_singleton] at hr; subst hr; exact ⟨hg, rfl⟩
    · cases hr
  · rw [List.getElem?_eq_none (by simpa using hp)] at hr
    simp at hr

theorem holds_less {g : Frame} {h less : Has} {m : Place → Val} (hs : h.says less = true) (hh : Holds g h m) : Holds g less m := by
  intro p r hr
  simp only [Has.says, List.all_eq_true, List.mem_range, List.contains_iff_mem] at hs
  by_cases hp : p < less.length
  · exact hh p r (hs p hp r hr)
  · simp [Has.of, List.getElem?_eq_none (by simpa using hp)] at hr

theorem holds_written {g : Frame} {h : Has} {ps : List Place} {m m' : Place → Val} (hs : Spoiled ps m m') (hh : Holds g h m) :
    Holds g (g.written h ps) m' := by
  intro p r hr
  obtain ⟨l, hl, hr⟩ := of_mapIdx hr
  have hkeep : ∀ q, g.hit ps q = false → m' (g.place q) = m (g.place q) := fun q hq =>
    hs _ fun p hp => by simpa using (List.any_eq_false.mp hq) p hp
  split at hr
  · simp only [Frame.alone] at hr
    split at hr
    · next hg => simp only [List.mem_singleton] at hr; subst hr; exact ⟨hg, rfl⟩
    · cases hr
  · next hp =>
    simp only [List.mem_filter, Bool.not_eq_true'] at hr
    obtain ⟨h1, h2⟩ := hh p r (by rw [of_some hl]; exact hr.1)
    exact ⟨h1, by rw [hkeep p (by simpa using hp), hkeep r hr.2, h2]⟩

theorem holds_moved {g : Frame} {h : Has} {a b : Nat} {m m' : Place → Val} (hb : m' (g.place b) = m (g.place a))
    (hs : Spoiled [g.place b] m m') (hh : Holds g h m) : Holds g (g.moved h a b) m' := by
  have hkeep : ∀ q, q ≠ b → m' (g.place q) = m (g.place q) := fun q hq => hs _ (by simpa using apart (Ne.symm hq))
  intro p r hr
  unfold Frame.moved at hr
  split at hr
  · next hreg =>
    obtain ⟨l, hl, hr⟩ := of_mapIdx hr
    -- what is known of `p` but for `b`, and what of `a`
    have hp : ∀ r ∈ l.filter (· != b), r < g.regs ∧ p ≠ b → r < g.regs ∧ m' (g.place p) = m' (g.place r) := fun r hr h' => by
      simp only [List.mem_filter, bne_iff_ne, ne_eq] at hr
      obtain ⟨h1, h2⟩ := hh p r (by rw [of_some hl]; exact hr.1)
      exact ⟨h1, by rw [hkeep p h'.2, hkeep r hr.2, h2]⟩
    have hreg' : ∀ r ∈ l.filter (· != b), r < g.regs := fun r hr => by
      simp only [List.mem_filter] at hr
      exact (hh p r (by rw [of_some hl]; exact hr.1)).1
    dsimp only at hr
    split at hr
    · next e =>
      subst e
      simp only [List.mem_cons, List.mem_filter, bne_iff_ne, ne_eq] at hr
      rcases hr with rfl | ⟨hr, hne⟩
      · exact ⟨hreg, rfl⟩
      · obtain ⟨h1, h2⟩ := hh a r hr
        exact ⟨h1, by rw [hb, hkeep r hne, h2]⟩
    · next hne =>
      split at hr
      · next hc =>
        simp only [List.mem_cons] at hr
        rcases hr with rfl | hr
        · refine ⟨hreg, ?_⟩
          rw [hkeep p hne, hb]
          rcases hc with rfl | hc
          · rfl
          · simp only [List.any_eq_true, List.contains_iff_mem, List.mem_filter, bne_iff_ne, ne_eq] at hc
            obtain ⟨s, ⟨hs1, _⟩, hs2, _⟩ := hc
            rw [(hh p s (by rw [of_some hl]; exact hs1)).2, (hh a s hs2).2]
        · exact hp r hr ⟨hreg' r hr, hne⟩
      · exact hp r hr ⟨hreg' r hr, hne⟩
  · next hreg =>
    obtain ⟨l, hl, hr'⟩ := of_mapIdx hr
    clear hr
    split at hr'
    · next e =>
      obtain ⟨h1, h2⟩ := hh a r hr'
      exact ⟨h1, by rw [e, hb, hkeep r (by omega), h2]⟩
    · next hne =>
      obtain ⟨h1, h2⟩ := hh p r (by rw [of_some hl]; exact hr')
      exact ⟨h1, by rw [hkeep p hne, hkeep r (by omega), h2]⟩

theorem holds_after_move {g : Frame} {h : Has} {a b : Place} {m m' : Place → Val} (hb : m' b = m a) (hs : Spoiled [b] m m')
    (hh : Holds g h m) : Holds g (g.after h (.move a b)) m' := by
  simp only [Frame.after]
  split
  · next x y hx hy =>
    exact holds_moved (by rw [number_place hx, number_place hy]; exact hb) (by rw [number_place hy]; exact hs) hh
  · exact holds_written hs hh

theorem same_right {g : Frame} {h : Has} {a b : Nat} {m : Place → Val} (hh : Holds g h m) (hs : g.same h a b = true) :
    m (g.place a) = m (g.place b) := by
  unfold Frame.same at hs
  split at hs
  · exact (hh a b (by simpa using hs)).2
  · simp only [Bool.and_eq_true, List.contains_iff_mem] at hs
    exact (hh b a hs.2).2.symm

/-! Of what the machine does with the new moves in the memory `m'`, the same can be done in the memory `m` with the allocator's. `mixed`:
what's in the places then: as before where nothing was written, else as on the machine. -/

noncomputable def mixed (ps : List Place) (m m' : Place → Val) : Place → Val :=
  open Classical in fun q => if ∀ p ∈ ps, p.meets q = false then m q else m' q

theorem spoiled_mixed {ps : List Place} {m m' : Place → Val} : Spoiled ps m (mixed ps m m') := fun q hq => by
  simp only [mixed]
  split
  · rfl
  · next h => exact absurd hq h

theorem mixed_hit {ps : List Place} {m m' : Place → Val} (hp : p ∈ ps) : mixed ps m m' p = m' p := by
  simp only [mixed]
  split
  · next h => exact absurd (h p hp) (by simp [Place.meets_self])
  · rfl

theorem mixed_agree {ps : List Place} {m m1 m' : Place → Val} (h : m q = m1 q) (hs : Spoiled ps m1 m') : mixed ps m m' q = m' q := by
  simp only [mixed]
  split
  · next hq => rw [h, hs q hq]
  · rfl

theorem agree_mixed {f : Func} {fates : List (List Fate)} {ps : List Place} {m m1 m' : Place → Val} (h : Agree f fates m m1)
    (hs : Spoiled ps m1 m') : Agree f fates (mixed ps m m') m' := fun q hq => mixed_agree (h q hq) hs

theorem reads_mixed {i : Inst} {m m' : Place → Val} {xs : List Val} (h : ∀ u ∈ i.uses, m u.place = m' u.place) (hr : Reads i m' xs) :
    Reads i m xs := by
  refine ⟨hr.1, fun k u x hu hx => ?_⟩
  obtain ⟨m1, hs, hx⟩ := hr.2 k u x hu hx
  exact ⟨mixed (i.before u) m m1, spoiled_mixed, by rw [hx, mixed_agree (h u (List.mem_of_getElem? hu)) hs]⟩

theorem writes_mixed {i : Inst} {m m1 m' : Place → Val} {ys : Nat → Val} (hw : Writes i m1 ys m') :
    Writes i m ys (mixed (i.defs.map (·.place) ++ i.spoiled) m m') :=
  ⟨spoiled_mixed, fun k d hd h1 h2 => by
    rw [mixed_hit (List.mem_append_left _ (List.mem_map.mpr ⟨d, List.mem_of_getElem? hd, rfl⟩))]
    exact hw.2 k d hd h1 h2⟩

/-- What the check says of the steps `xs` of a block with the ways `next`, before which `h` is so. -/
structure Right (f : Func) (fates : List (List Fate)) (g : Frame) (begins : List Has) (h : Has) (xs : List (Step × Fate)) (next : List Edge) :
    Prop where
  through : ∃ h', through f fates g h xs = some h' ∧ ∀ e ∈ next, h'.says ((begins[e.to]?).getD []) = true
  reads : ∀ x ∈ xs, ∀ p ∈ reads x, unread f fates p = false

theorem right_cons {f : Func} {fates : List (List Fate)} {g : Frame} {begins : List Has} {h : Has} {x : Step × Fate} {xs next}
    (hr : Right f fates g begins h (x :: xs) next) :
    right f fates g h x = true ∧ Right f fates g begins (g.after h x.1) xs next ∧ ∀ p ∈ Moves.reads x, unread f fates p = false := by
  obtain ⟨⟨h', ht, hn⟩, hu⟩ := hr
  simp only [Moves.through] at ht
  split at ht
  · next hx => exact ⟨hx, ⟨⟨h', ht, hn⟩, fun y hy => hu y (by simp [hy])⟩, hu x (by simp)⟩
  · cases ht

/-- What the check says of a block. -/
def BlockRight (f : Func) (fates : List (List Fate)) (g : Frame) (begins : List Has) (j : Nat) : Prop :=
  ∀ b fs, f.blocks[j]? = some b → fates[j]? = some fs →
    b.steps.length = fs.length ∧ Right f fates g begins ((begins[j]?).getD []) (b.steps.zip fs) b.next

theorem unread_not {f : Func} {fates : List (List Fate)} {b : Block} {fs : List Fate} {j : Nat} (hb : f.blocks[j]? = some b)
    (hf : fates[j]? = some fs) {x : Step × Fate} (hx : x ∈ b.steps.zip fs) (hp : p ∈ reads x) : unread f fates p = false := by
  rw [Bool.eq_false_iff]
  intro h
  simp only [unread, Bool.and_eq_true, List.all_eq_true, Bool.not_eq_true'] at h
  have hz : (b, fs) ∈ f.blocks.zip fates := List.mem_of_getElem? (i := j) (by rw [List.getElem?_zip_eq_some]; exact ⟨hb, hf⟩)
  have := h.2 _ hz _ hx _ hp
  rw [Place.meets_self] at this
  cases this

theorem check_blocks {f : Func} {fates : List (List Fate)} {g : Frame} {begins : List Has} (h : check f fates g begins = true) :
    g.nothing.says ((begins[0]?).getD []) = true ∧ ∀ j, BlockRight f fates g begins j := by
  simp only [check, Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at h
  obtain ⟨⟨⟨h0, _⟩, hl⟩, h⟩ := h
  refine ⟨h0, fun j b fs hb hf => ?_⟩
  have hlt : j < f.blocks.length := (List.getElem?_eq_some_iff.mp hb).1
  have hk : begins[j]? = some begins[j] := List.getElem?_eq_getElem (by omega)
  have hz : (f.blocks.zip (fates.zip begins))[j]? = some (b, fs, begins[j]) := by
    rw [List.getElem?_zip_eq_some, List.getElem?_zip_eq_some]; exact ⟨hb, hf, hk⟩
  obtain ⟨h1, h2⟩ := h _ (List.mem_of_getElem? hz)
  refine ⟨h1, ⟨?_, fun x hx p hp => unread_not hb hf hx hp⟩⟩
  rw [hk]
  simp only [Option.getD_some]
  split at h2
  · cases h2
  · next h' ht => exact ⟨h', ht, by simpa using h2⟩

/-- A step of the new code is one of the old code's. -/
theorem runs_step {f : Func} {fates : List (List Fate)} {act : Act Val World} {g : Frame} {begins : List Has}
    (hf : ∀ j, BlockRight f fates g begins j) :
    ∀ {n : Nat} {xs : List (Step × Fate)} {next : List Edge} {h : Has} {m m' : Place → Val} {w w' : World} {k : Nat} {t : Trace Val},
      Runs (leftIn f fates) act n (xs.filterMap left) next m' w k t w' → Right f fates g begins h xs next → Holds g h m →
      Agree f fates m m' → ∃ n', n ≤ n' ∧ Runs f act n' (xs.map (·.1)) next m w k t w' := by
  intro n
  induction n with
  | zero =>
    intro xs next h m m' w w' k t hr _ _ _
    generalize xs.filterMap left = ss at hr
    cases hr with
    | stop => exact ⟨0, Nat.le_refl _, .stop⟩
    | end_ => exact ⟨0, Nat.le_refl _, .stop⟩
  | succ n ih =>
    intro xs
    induction xs with
    | nil =>
      intro next h m m' w w' k t hr hc hh ha
      cases hr with
      | end_ he => exact ⟨n + 1, Nat.le_refl _, .end_ he⟩
      | @goes _ _ e b' _ _ _ _ _ he hb hr =>
        -- the block of the old function that is meant
        obtain ⟨b, fs, h1, h2, rfl⟩ : ∃ b fs, f.blocks[e.to]? = some b ∧ fates[e.to]? = some fs ∧ b' = leftOf b fs := by
          simp only [leftIn, List.getElem?_zipWith] at hb
          split at hb
          · next b fs h1 h2 => exact ⟨b, fs, h1, h2, by simpa using hb.symm⟩
          · cases hb
        obtain ⟨hlen, hright⟩ := hf e.to b fs h1 h2
        obtain ⟨h', ht, hn⟩ := hc.through
        simp only [Moves.through, Option.some.injEq] at ht
        subst ht
        obtain ⟨n', hle, hr'⟩ := ih (xs := b.steps.zip fs) hr hright (holds_less (hn e (List.mem_of_getElem? he)) hh) ha
        have hs : (b.steps.zip fs).map (·.1) = b.steps := List.map_fst_zip (by omega)
        rw [hs] at hr'
        exact ⟨n' + 1, by omega, .goes he h1 hr'⟩
    | cons x xs ihx =>
      intro next h m m' w w' k t hr hc hh ha
      obtain ⟨hx, hc', hu⟩ := right_cons hc
      obtain ⟨s, fate⟩ := x
      cases s with
      | inst i =>
        cases fate with
        | stays =>
          simp only [List.filterMap_cons, left] at hr
          cases hr with
          | inst hreads hwrites hr =>
            have hsame : ∀ u ∈ i.uses, m u.place = m' u.place := fun u hm => ha _ (hu _ (List.mem_map.mpr ⟨u, hm, rfl⟩))
            obtain ⟨n', hle, hr'⟩ := ih hr hc' (holds_written spoiled_mixed hh) (agree_mixed ha hwrites.1)
            exact ⟨n' + 1, by omega, .inst (reads_mixed hsame hreads) (writes_mixed hwrites) hr'⟩
        | goes => simp [right] at hx
        | takes r => simp [right] at hx
      | move a b =>
        cases fate with
        | stays =>
          simp only [List.filterMap_cons, left] at hr
          cases hr with
          | move hb hs hr =>
            have hab : mixed [b] m _ b = m a := (mixed_hit (by simp)).trans (hb.trans (ha a (hu a (by simp [reads]))).symm)
            obtain ⟨n', hle, hr'⟩ := ih hr hc' (holds_after_move hab spoiled_mixed hh) (agree_mixed ha hs)
            exact ⟨n' + 1, by omega, .move hab spoiled_mixed hr'⟩
        | goes =>
          simp only [List.filterMap_cons, left] at hr
          simp only [right, Bool.or_eq_true] at hx
          rcases hx with hx | hx
          · -- what nothing reads is written there
            have hne : ∀ q, unread f fates q = false → q ≠ b := fun q hq e => by rw [e, hx] at hq; cases hq
            have hb : (fun q => if q = b then m a else m q) b = m a := by simp
            have hs : Spoiled [b] m (fun q => if q = b then m a else m q) := fun q hq => by
              have : q ≠ b := fun e => by simpa [e, Place.meets_self] using hq b (by simp)
              simp [this]
            obtain ⟨n', hle, hr'⟩ := ihx hr hc' (holds_after_move hb hs hh) fun q hq => by simp [hne q hq, ha q hq]
            exact ⟨n' + 1, by omega, .move hb hs hr'⟩
          · -- it's there already
            split at hx
            · next x y hx1 hy1 =>
              have hb : m b = m a := by rw [← number_place hx1, ← number_place hy1]; exact (same_right hh hx).symm
              have hs : Spoiled [b] m m := fun _ _ => rfl
              obtain ⟨n', hle, hr'⟩ := ihx hr hc' (holds_after_move hb hs hh) ha
              exact ⟨n' + 1, by omega, .move hb hs hr'⟩
            · cases hx
        | takes r =>
          simp only [List.filterMap_cons, left] at hr
          simp only [right, Bool.and_eq_true, decide_eq_true_eq] at hx
          obtain ⟨⟨hreg, _⟩, hx⟩ := hx
          split at hx
          · next x hx1 =>
            cases hr with
            | move hb hs hr =>
              have har : m a = m (.reg r) := by rw [← number_place hx1, ← place_reg hreg]; exact same_right hh hx
              have hab : mixed [b] m _ b = m a :=
                (mixed_hit (by simp)).trans (hb.trans ((ha _ (hu _ (by simp [reads]))).symm.trans har.symm))
              obtain ⟨n', hle, hr'⟩ := ih hr hc' (holds_after_move hab spoiled_mixed hh) (agree_mixed ha hs)
              exact ⟨n' + 1, by omega, .move hab spoiled_mixed hr'⟩
          · cases hx

/-- **Whatever the function does with these moves, it does with the allocator's**: from its beginning, whatever is in the registers and in
the frame, each instruction reads the same values, in the same order and in the same world, and what comes of it is the same. With the
allocator's it takes no fewer steps, so with these it doesn't go on where it ended. -/
theorem same_as_before {f : Func} {fates : List (List Fate)} {g : Frame} {begins : List Has} (h : check f fates g begins = true)
    (hb : f.blocks[0]? = some b) (hb' : (leftIn f fates).blocks[0]? = some b') {act : Act Val World} {n m w t w'}
    (hr : Runs (leftIn f fates) act n b'.steps b'.next m w 0 t w') : ∃ n', n ≤ n' ∧ Runs f act n' b.steps b.next m w 0 t w' := by
  obtain ⟨h0, hf⟩ := check_blocks h
  obtain ⟨fs, h2, rfl⟩ : ∃ fs, fates[0]? = some fs ∧ b' = leftOf b fs := by
    simp only [leftIn, List.getElem?_zipWith, hb] at hb'
    split at hb'
    · next h1 h2 => cases h1; exact ⟨_, h2, by simpa using hb'.symm⟩
    · cases hb'
  obtain ⟨hlen, hright⟩ := hf 0 b fs hb h2
  obtain ⟨n', hle, hr'⟩ := runs_step hf (xs := b.steps.zip fs) hr hright (holds_less h0 holds_nothing) fun _ _ => rfl
  rw [List.map_fst_zip (by omega)] at hr'
  exact ⟨n', hle, hr'⟩

/-- **So it does what it meant,** where the allocator's places are right. -/
theorem runs_as_meant {f : Func} {known : List Facts} {fates : List (List Fate)} {g : Frame} {begins : List Has}
    (hk : Registers.check f known = true) (h : check f fates g begins = true) (hb : f.blocks[0]? = some b)
    (hb' : (leftIn f fates).blocks[0]? = some b') {act : Act Val World} {n m w t w'}
    (hr : Runs (leftIn f fates) act n b'.steps b'.next m w 0 t w') (vs : Nat → Val) :
    ∃ n', n ≤ n' ∧ Means f act n' b.steps b.next vs w 0 t w' :=
  have ⟨n', hle, hr'⟩ := same_as_before h hb hb' hr
  ⟨n', hle, Registers.runs_as_meant hk hb hr' vs⟩

/-- **And the machine has every step of it,** where it has the allocator's. -/
theorem all_have_forms {f : Func} {fates : List (List Fate)} {g : Frame} {begins : List Has} (h : check f fates g begins = true)
    (hf : ∀ b ∈ f.blocks, ∀ s ∈ b.steps, f.forms s = true) (hb : b' ∈ (leftIn f fates).blocks) (hs : s ∈ b'.steps) : f.forms s = true := by
  obtain ⟨j, hj⟩ := List.mem_iff_getElem?.mp hb
  obtain ⟨b, fs, h1, h2, rfl⟩ : ∃ b fs, f.blocks[j]? = some b ∧ fates[j]? = some fs ∧ b' = leftOf b fs := by
    simp only [leftIn, List.getElem?_zipWith] at hj
    split at hj
    · next b fs h1 h2 => exact ⟨b, fs, h1, h2, by simpa using hj.symm⟩
    · cases hj
  obtain ⟨-, hr⟩ := (check_blocks h).2 j b fs h1 h2
  obtain ⟨⟨h', ht, -⟩, -⟩ := hr
  simp only [leftOf, List.mem_filterMap] at hs
  obtain ⟨x, hx, hs⟩ := hs
  have hold : f.forms x.1 = true := hf b (List.mem_of_getElem? h1) _ (List.of_mem_zip (a := x.1) (b := x.2) hx).1
  -- each step is right where it stands
  have : ∀ (xs : List (Step × Fate)) (h h' : Has), through f fates g h xs = some h' → ∀ x ∈ xs, ∃ h, right f fates g h x = true := by
    intro xs
    induction xs with
    | nil => intro _ _ _ x hx; cases hx
    | cons y ys ih =>
      intro h h' ht x hx
      simp only [through] at ht
      split at ht
      · next hy =>
        rcases List.mem_cons.mp hx with rfl | hx
        · exact ⟨_, hy⟩
        · exact ih _ _ ht x hx
      · cases ht
  obtain ⟨h1, hx1⟩ := this _ _ _ ht x hx
  obtain ⟨st, fate⟩ := x
  cases st with
  | inst i => simp only [left, Option.some.injEq] at hs; rw [← hs]; exact hold
  | move a b =>
    cases fate with
    | stays => simp only [left, Option.some.injEq] at hs; rw [← hs]; exact hold
    | goes => simp [left] at hs
    | takes r =>
      simp only [left, Option.some.injEq] at hs
      simp only [right, Bool.and_eq_true] at hx1
      rw [← hs]; exact hx1.1.2

end Moves

#print axioms Moves.same_as_before
#print axioms Moves.runs_as_meant
#print axioms Moves.all_have_forms
