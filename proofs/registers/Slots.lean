import Registers
import Moves
/-!
# Slots that are never needed at the same time, checked

The register allocator gives a function more slots of the stack frame than it has values there at any time. The code generator puts these
values into other slots, several of them into one where no two are needed at once, and the frame gets smaller (slean-ir's `jit/slots.rs`,
spec 015 FR125). This file says when that's right, by a check of the new function beside the old one, and proves that whatever the new one does
on the machine, the old one does (`Slots.same_as_before`), and so what the function meant, if the allocator's places are right
(`Slots.runs_as_meant`), also where moves were left out before (`Slots.runs_as_meant_with_fewer_moves`).

`check` is told what is needed where each block begins, and in which slot the new function has it. Who finds that out isn't trusted: it
accepts only what is so.
-/

namespace Slots
open Registers

deriving instance DecidableEq for Edge

/-- Where the new function has what the old one has in a slot: `(p, q)` says that what's at `p` there is at `q` here. -/
abbrev At := List (Place × Place)

/-- Whether two places are one register, or slots of one size. -/
def like : Place → Place → Bool
  | .reg a, .reg b => a == b
  | .slot _ m, .slot _ n => m == n
  | _, _ => false

/-- Whether two instructions are the same but for the slots that they name. -/
def likeInst (i j : Inst) : Bool :=
  i.id == j.id && i.spoiled == j.spoiled && i.uses.length == j.uses.length && i.defs.length == j.defs.length &&
  (i.uses.zip j.uses).all (fun x => like x.1.place x.2.place && { x.2 with place := x.1.place } == x.1) &&
  (i.defs.zip j.defs).all (fun x => like x.1.place x.2.place && { x.2 with place := x.1.place } == x.1)

/-- All that an instruction writes. -/
def writes (i : Inst) : List Place := i.defs.map (·.place) ++ i.spoiled

/-- Where `i` writes what it does, and where `j` does. -/
def written (i j : Inst) : At := (i.defs.map (·.place)).zip (j.defs.map (·.place))

/-- Whether `j` reads what it should and leaves what it writes, as `i` does: it writes over neither, unless `i` does. -/
def fits (i j : Inst) : Bool :=
  (i.uses.zip j.uses).all (fun x => !spares (i.before x.1) x.1.place || spares (j.before x.2) x.2.place) &&
  (written i j).all fun x =>
    (!spares i.spoiled x.1 || spares j.spoiled x.2) && (written i j).all fun y => y.1.meets x.1 || !y.2.meets x.2

/-- Whether what is needed behind a step is where `need` says, once the old one has written to `ps` and the new one to `ps'`, the same values
where `w` says: what the old one leaves alone the new one does, and what it writes is where the new one writes it. -/
def right (need w : At) (ps ps' : List Place) : Bool :=
  need.all fun x => if spares ps x.1 then spares ps' x.2 else w.lookup x.1 == some x.2

/-- What is needed before a step of the old function and one of the new, `need` being what is behind them. `none`: the new one does something
else, or writes over what's needed. -/
def before (need : At) : Step → Step → Option At
  | .move a b, .move a' b' =>
    if like a a' && like b b' && right need [(b, b')] [b] [b'] then some ((a, a') :: need.filter (spares [b] ·.1)) else none
  | .inst i, .inst j =>
    if likeInst i j && fits i j && right need (written i j) (writes i) (writes j) then
      some ((i.uses.map (·.place)).zip (j.uses.map (·.place)) ++ need.filter (spares (writes i) ·.1))
    else none
  | _, _ => none

/-- The same for the steps of a block. -/
def beforeAll (need : At) : List Step → List Step → Option At
  | [], [] => some need
  | s :: ss, s' :: ss' => (beforeAll need ss ss').bind (before · s s')
  | _, _ => none

/-- What is needed at the end of a block with the ways `next`. -/
def ends (begins : List At) (next : List Edge) : At := next.flatMap fun e => (begins[e.to]?).getD []

/-- Whether `f'` is `f` with values in other slots, `begins` being what is needed where each block begins; the first one needs nothing. -/
def check (f f' : Func) (begins : List At) : Bool :=
  (begins[0]?).getD [] == [] && f.blocks.length == f'.blocks.length && f.blocks.length == begins.length &&
  (f.blocks.zip (f'.blocks.zip begins)).all fun (b, b', at_) =>
    b.next == b'.next && b'.steps.all f'.forms && at_.all (fun x => like x.1 x.2) &&
    match beforeAll (ends begins b.next) b.steps b'.steps with
    | none => false
    | some need => need.all fun x => x.1.isReg || at_.contains x

/-! ## The proof -/

variable {Val World : Type}

/-- What's in the registers, and what's needed in slots, is where the new function has it. -/
def Agree (need : At) (m m' : Place → Val) : Prop := (∀ r, m (.reg r) = m' (.reg r)) ∧ ∀ x ∈ need, m x.1 = m' x.2

theorem like_reg {p q : Place} (h : like p q = true) (hp : p.isReg = true) : q = p := by
  cases p <;> cases q <;> simp_all [like, Place.isReg]

theorem like_slot {p q : Place} (h : like p q = true) (hp : p.isReg = false) : q.isReg = false := by
  cases p <;> cases q <;> simp_all [like, Place.isReg]

theorem isReg_iff {p : Place} : p.isReg = true ↔ ∃ r, p = .reg r := by cases p <;> simp [Place.isReg]

theorem agree_at {need : At} {m m' : Place → Val} (h : Agree need m m') (hl : like p q = true) (hx : p.isReg = false → (p, q) ∈ need) :
    m p = m' q := by
  cases hp : p.isReg with
  | true =>
    obtain ⟨r, rfl⟩ := isReg_iff.mp hp
    rw [like_reg hl hp]
    exact h.1 r
  | false => exact h.2 _ (hx hp)

theorem not_spared (hp : p ∈ ps) : spares ps p = false := by
  rw [Bool.eq_false_iff]
  exact fun h => by simpa [Place.meets_self] using spares_iff.mp h p hp

/-- Registers meet nothing but themselves. -/
theorem meets_reg {p : Place} {r : Nat} (h : p.meets (.reg r) = true) : p = .reg r := by
  cases p <;> simp_all [Place.meets]

theorem of_lookup : ∀ {w : At} {p q : Place}, w.lookup p = some q → (p, q) ∈ w
  | [], _, _, h => by simp at h
  | (a, b) :: w, p, q, h => by
    simp only [List.lookup_cons] at h
    split at h
    · next e => simp_all
    · exact List.mem_cons_of_mem _ (of_lookup h)

/-- `w`'s places on the one side and on the other are alike. -/
def Like (w : At) : Prop := ∀ x ∈ w, like x.1 x.2 = true

theorem mem_left {w : At} (h : x ∈ w) : x.1 ∈ w.map (·.1) := List.mem_map.mpr ⟨x, h, rfl⟩

/-- Of two writings alike, and `ps` spoiled in both, the new one spares a register that the old one does. -/
theorem spares_reg {w : At} {ps : List Place} (hw : Like w) (h : spares (w.map (·.1) ++ ps) (.reg r) = true) :
    spares (w.map (·.2) ++ ps) (.reg r) = true := by
  refine spares_iff.mpr fun p hp => ?_
  rw [Bool.eq_false_iff]
  intro hm
  have hreg := meets_reg hm
  subst hreg
  have : Place.reg r ∈ w.map (·.1) ++ ps := by
    rcases List.mem_append.mp hp with hp | hp
    · obtain ⟨x, hx, he⟩ := List.mem_map.mp hp
      have hl := hw x hx
      rw [he] at hl
      have : x.1 = .reg r := by cases h1 : x.1 <;> simp_all [like]
      exact List.mem_append_left _ (List.mem_map.mpr ⟨x, hx, this⟩)
    · exact List.mem_append_right _ hp
  simpa [Place.meets_self] using spares_iff.mp h _ this

/-- The memory of the old function once `ps` were written, `m'` being that of the new one: what the old one wrote has what the new one wrote,
where `w` says, and anything else what it had. -/
def after (w : At) (ps : List Place) (m m' : Place → Val) : Place → Val := fun p =>
  if spares ps p then m p else if p.isReg then m' p else match w.lookup p with
    | some q => m' q
    | none => m p

theorem spoiled_after {w : At} {ps : List Place} {m m' : Place → Val} : Spoiled ps m (after w ps m m') := fun q hq => by
  simp [after, spares_iff.mpr hq]

/-- What is so before a writing is so behind it, where `right` says so. -/
theorem agree_after {w need rest : At} {ps : List Place} {m m1 m' : Place → Val} (hw : Like w)
    (h : Agree (rest ++ need.filter (spares (w.map (·.1) ++ ps) ·.1)) m m1)
    (hr : right need w (w.map (·.1) ++ ps) (w.map (·.2) ++ ps) = true) (hs : Spoiled (w.map (·.2) ++ ps) m1 m') :
    Agree need (after w (w.map (·.1) ++ ps) m m') m' := by
  simp only [right, List.all_eq_true] at hr
  constructor
  · intro r
    unfold after
    split
    · next hq => rw [h.1 r, hs _ (spares_iff.mp (spares_reg hw hq))]
    · simp [Place.isReg]
  · intro x hx
    have hx' := hr x hx
    unfold after
    split at hx'
    · next hq =>
      rw [ite_eq_left hq, h.2 x (List.mem_append_right _ (List.mem_filter.mpr ⟨hx, hq⟩)), hs _ (spares_iff.mp hx')]
    · next hq =>
      rw [ite_eq_right hq]
      simp only [beq_iff_eq] at hx'
      split
      · next hp =>
        -- (its register, in both)
        have := hw _ (of_lookup hx')
        rw [like_reg this hp]
      · rw [hx']

structure Alike (i j : Inst) : Prop where
  id : i.id = j.id
  spoiled : i.spoiled = j.spoiled
  uses : i.uses.length = j.uses.length
  defs : i.defs.length = j.defs.length
  use : ∀ x ∈ i.uses.zip j.uses, like x.1.place x.2.place = true ∧ { x.2 with place := x.1.place } = x.1
  deff : ∀ x ∈ i.defs.zip j.defs, like x.1.place x.2.place = true ∧ { x.2 with place := x.1.place } = x.1

theorem alike {i j : Inst} (h : likeInst i j = true) : Alike i j := by
  simp only [likeInst, Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at h
  exact ⟨h.1.1.1.1.1, h.1.1.1.1.2, h.1.1.1.2, h.1.1.2, h.1.2, h.2⟩

theorem written_map {i j : Inst} : written i j = (i.defs.zip j.defs).map fun x => (x.1.place, x.2.place) := by
  simp only [written, List.zip_map]
  rfl

theorem written_like {i j : Inst} (h : Alike i j) : Like (written i j) := by
  intro x hx
  rw [written_map] at hx
  obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
  exact (h.deff y hy).1

theorem written_left {i j : Inst} (h : Alike i j) : (written i j).map (·.1) = i.defs.map (·.place) := by
  simp only [written]
  exact List.map_fst_zip (by simp [h.defs])

theorem written_right {i j : Inst} (h : Alike i j) : (written i j).map (·.2) = j.defs.map (·.place) := by
  simp only [written]
  exact List.map_snd_zip (by simp [h.defs])

theorem zip_at {l : List α} {l' : List β} {k : Nat} (h : l[k]? = some a) (h' : l'[k]? = some b) : (a, b) ∈ l.zip l' :=
  List.mem_of_getElem? (i := k) (by rw [List.getElem?_zip_eq_some]; exact ⟨h, h'⟩)

theorem other {l : List α} {l' : List β} {k : Nat} (h : l.length = l'.length) (hk : l[k]? = some a) : ∃ b, l'[k]? = some b := by
  have : k < l.length := (List.getElem?_eq_some_iff.mp hk).1
  exact ⟨l'[k], List.getElem?_eq_getElem (by omega)⟩

theorem reads_old {i j : Inst} {need : At} {m m' : Place → Val} {xs : List Val} (hl : Alike i j) (hf : fits i j = true)
    (h : Agree need m m') (hn : ∀ x ∈ (i.uses.map (·.place)).zip (j.uses.map (·.place)), x.1.isReg = false → x ∈ need)
    (hr : Reads j m' xs) : Reads i m xs := by
  simp only [fits, Bool.and_eq_true, List.all_eq_true] at hf
  refine ⟨by rw [hr.1, hl.uses], fun k u x hu hx => ?_⟩
  obtain ⟨v, hv⟩ := other hl.uses hu
  obtain ⟨m0, hs, rfl⟩ := hr.2 k v x hv hx
  have hz := zip_at hu hv
  have hu' := hf.1 _ hz
  simp only [Bool.or_eq_true, Bool.not_eq_true'] at hu'
  rcases hu' with hu' | hu'
  · -- it may read what was written before
    refine ⟨fun q => if q = u.place then m0 v.place else m q, fun q hq => ?_, by simp⟩
    have : q ≠ u.place := fun e => by
      subst e
      rw [spares_iff.mpr hq] at hu'
      cases hu'
    simp [this]
  · refine ⟨m, fun _ _ => rfl, ?_⟩
    rw [hs _ (spares_iff.mp hu')]
    refine (agree_at h (hl.use _ hz).1 (hn (u.place, v.place) ?_)).symm
    exact zip_at (k := k) (by simp [hu]) (by simp [hv])

/-- Where only the `k`th writes to its place, that's what is found there. -/
theorem lookup_at : ∀ {ps qs : List Place} {k : Nat} {p q : Place}, ps[k]? = some p → qs[k]? = some q →
    (∀ (l : Nat) (p' : Place), ps[l]? = some p' → l ≠ k → p' ≠ p) → (ps.zip qs).lookup p = some q
  | [], _, _, _, _, h, _, _ => by simp at h
  | _ :: _, [], _, _, _, _, h, _ => by simp at h
  | a :: ps, b :: qs, 0, p, q, h, h', _ => by
    simp only [List.getElem?_cons_zero, Option.some.injEq] at h h'
    simp [h, h']
  | a :: ps, b :: qs, k + 1, p, q, h, h', hne => by
    have ha : (p == a) = false := by
      have := hne 0 a (by simp) (by omega)
      simpa using fun e => this e.symm
    simp only [List.getElem?_cons_succ] at h h'
    simp only [List.zip_cons_cons, List.lookup_cons, ha]
    exact lookup_at h h' fun l p' hl hne' => hne (l + 1) p' (by simpa using hl) (by omega)

theorem writes_old {i j : Inst} {m m1 m' : Place → Val} {ys : Nat → Val} (hl : Alike i j) (hf : fits i j = true) (hw : Writes j m1 ys m') :
    Writes i m ys (after (written i j) (writes i) m m') := by
  simp only [fits, Bool.and_eq_true, List.all_eq_true] at hf
  refine ⟨spoiled_after, fun k d hd h1 h2 => ?_⟩
  obtain ⟨e, he⟩ := other hl.defs hd
  have hz := zip_at hd he
  have hx : (d.place, e.place) ∈ written i j := by rw [written_map]; exact List.mem_map.mpr ⟨_, hz, rfl⟩
  have hfx := hf.2 _ hx
  -- the new instruction leaves it where it writes it
  have hnew : m' e.place = ys k := by
    refine hw.2 k e he ?_ ?_
    · have := hfx.1
      simp only [spares_iff.mpr h1, Bool.not_true, Bool.false_or] at this
      exact spares_iff.mp this
    · intro l e' he' hne
      obtain ⟨d', hd'⟩ := other hl.defs.symm he'
      have hy : (d'.place, e'.place) ∈ written i j := by rw [written_map]; exact List.mem_map.mpr ⟨_, zip_at hd' he', rfl⟩
      have := hfx.2 _ hy
      simpa [h2 l d' hd' hne] using this
  have hit : spares (writes i) d.place = false :=
    not_spared (List.mem_append_left _ (List.mem_map.mpr ⟨d, List.mem_of_getElem? hd, rfl⟩))
  unfold after
  rw [ite_eq_right (by simp [hit])]
  split
  · next hp => rw [← hnew, like_reg (hl.deff _ hz).1 hp]
  · have : (written i j).lookup d.place = some e.place := by
      refine lookup_at (k := k) (by simp [hd]) (by simp [he]) fun l p hp hne => ?_
      simp only [List.getElem?_map, Option.map_eq_some_iff] at hp
      obtain ⟨d', hd', rfl⟩ := hp
      exact fun e => by simpa [e, Place.meets_self] using h2 l d' hd' hne
    rw [this]
    exact hnew

/-- What the check says of the steps `ss` and `ss'` of a block with the ways `next`, before which what `need` says is so. -/
def Right (begins : List At) (need : At) (ss ss' : List Step) (next : List Edge) : Prop :=
  ∃ its, beforeAll (ends begins next) ss ss' = some its ∧ ∀ x ∈ its, x.1.isReg = true ∨ x ∈ need

theorem agree_less {need its : At} {m m' : Place → Val} (h : Agree need m m') (hl : Like its) (hs : ∀ x ∈ its, x.1.isReg = true ∨ x ∈ need) :
    Agree its m m' :=
  ⟨h.1, fun x hx => agree_at h (hl x hx) fun hp => (hs x hx).resolve_left (by simp [hp])⟩

theorem zip_like {i j : Inst} (h : Alike i j) : Like ((i.uses.map (·.place)).zip (j.uses.map (·.place))) := by
  intro x hx
  simp only [List.zip_map, List.mem_map] at hx
  obtain ⟨y, hy, rfl⟩ := hx
  exact (h.use y hy).1

theorem beforeAll_like {need : At} : ∀ {ss ss' : List Step} {its : At}, Like need → beforeAll need ss ss' = some its → Like its
  | [], [], _, hn, h => by simp only [beforeAll, Option.some.injEq] at h; exact h ▸ hn
  | [], _ :: _, _, _, h => by simp [beforeAll] at h
  | _ :: _, [], _, _, h => by simp [beforeAll] at h
  | s :: ss, s' :: ss', its, hn, h => by
    simp only [beforeAll, Option.bind_eq_some_iff] at h
    obtain ⟨gs, hg, h⟩ := h
    have hl := beforeAll_like hn hg
    cases s <;> cases s' <;> simp only [before] at h
    · split at h
      · next hc =>
        simp only [Option.some.injEq] at h
        simp only [Bool.and_eq_true] at hc
        subst h
        intro x hx
        rcases List.mem_cons.mp hx with rfl | hx
        · exact hc.1.1
        · exact hl x (List.mem_filter.mp hx).1
      · cases h
    · cases h
    · cases h
    · split at h
      · next hc =>
        simp only [Option.some.injEq] at h
        simp only [Bool.and_eq_true] at hc
        subst h
        intro x hx
        rcases List.mem_append.mp hx with hx | hx
        · exact zip_like (alike hc.1.1) x hx
        · exact hl x (List.mem_filter.mp hx).1
      · cases h

/-- What the check says of two functions. -/
structure AllRight (f f' : Func) (begins : List At) : Prop where
  blocks : ∀ (j : Nat) (b' : Block), f'.blocks[j]? = some b' → ∃ b, f.blocks[j]? = some b ∧ b.next = b'.next ∧
    Right begins ((begins[j]?).getD []) b.steps b'.steps b.next
  like : ∀ (j : Nat), Like ((begins[j]?).getD [])
  first : (begins[0]?).getD [] = []
  forms : ∀ b' ∈ f'.blocks, ∀ s ∈ b'.steps, f'.forms s = true

theorem check_all {f f' : Func} {begins : List At} (h : check f f' begins = true) : AllRight f f' begins := by
  simp only [check, Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at h
  obtain ⟨⟨⟨h0, h1⟩, h2⟩, h⟩ := h
  have at_ : ∀ (j : Nat) (b' : Block), f'.blocks[j]? = some b' → ∃ b at_, f.blocks[j]? = some b ∧ begins[j]? = some at_ ∧
      (b, b', at_) ∈ f.blocks.zip (f'.blocks.zip begins) := by
    intro j b' hb'
    have hlt : j < f'.blocks.length := (List.getElem?_eq_some_iff.mp hb').1
    have hb : f.blocks[j]? = some f.blocks[j] := List.getElem?_eq_getElem (by omega)
    have hk : begins[j]? = some begins[j] := List.getElem?_eq_getElem (by omega)
    exact ⟨_, _, hb, hk, zip_at hb (by rw [List.getElem?_zip_eq_some]; exact ⟨hb', hk⟩)⟩
  refine ⟨fun j b' hb' => ?_, fun j => ?_, h0, fun b' hb' s hs => ?_⟩
  · obtain ⟨b, at_, hb, hk, hz⟩ := at_ j b' hb'
    obtain ⟨⟨⟨hn, _⟩, _⟩, h3⟩ := h _ hz
    refine ⟨b, hb, hn, ?_⟩
    rw [hk]
    simp only [Option.getD_some]
    cases ht : beforeAll (ends begins b.next) b.steps b'.steps with
    | none => simp [ht] at h3
    | some its => exact ⟨its, ht, by simpa [ht, List.contains_iff_mem] using h3⟩
  · cases hk : begins[j]? with
    | none => exact fun x hx => by simp at hx
    | some at_' =>
      have hlt : j < begins.length := (List.getElem?_eq_some_iff.mp hk).1
      obtain ⟨b, at_, _, hk', hz⟩ := at_ j f'.blocks[j] (List.getElem?_eq_getElem (by omega))
      rw [hk] at hk'
      simp only [Option.some.injEq] at hk'
      subst hk'
      exact (h _ hz).1.2
  · obtain ⟨j, hj⟩ := List.mem_iff_getElem?.mp hb'
    obtain ⟨b, at_, _, _, hz⟩ := at_ j b' hj
    exact (h _ hz).1.1.2 s hs

theorem ends_like {begins : List At} (h : ∀ (j : Nat), Like ((begins[j]?).getD [])) (next : List Edge) : Like (ends begins next) := by
  intro x hx
  obtain ⟨e, _, hx⟩ := List.mem_flatMap.mp hx
  exact h e.to x hx

/-- A run of the new function is one of the old one, from a memory in which what is needed is where the new one has it. -/
theorem runs_old {f f' : Func} {begins : List At} {act : Act Val World} (hf : AllRight f f' begins) {ss' : List Step}
    (hr : Runs f' act k ss' next m' w j t w') :
    ∀ {ss : List Step} {need : At} {m : Place → Val}, Right begins need ss ss' next → Agree need m m' → Runs f act k ss next m w j t w' := by
  induction hr with
  | stop => exact fun _ _ => .stop
  | end_ he =>
    intro ss _ _ ⟨its, hn, _⟩ _
    cases ss with
    | nil => exact .end_ he
    | cons s ss => simp [beforeAll] at hn
  | move hb hs _ ih =>
    intro ss need m ⟨its, hn, hsub⟩ ha
    have ha := agree_less ha (beforeAll_like (ends_like hf.like _) hn) hsub
    cases ss with
    | nil => simp [beforeAll] at hn
    | cons s ss =>
      simp only [beforeAll, Option.bind_eq_some_iff] at hn
      obtain ⟨gs, hg, hn⟩ := hn
      cases s with
      | inst i => simp [before] at hn
      | move a b =>
        simp only [before] at hn
        split at hn
        · next hc =>
          simp only [Bool.and_eq_true] at hc
          simp only [Option.some.injEq] at hn
          subst hn
          have hw : Like [(b, _)] := fun x hx => by rw [List.mem_singleton.mp hx]; exact hc.1.2
          have ha' := agree_after (rest := [(a, _)]) (ps := []) hw (by simpa using ha) (by simpa using hc.2) (by simpa using hs)
          refine .move (m' := after [(b, _)] [b] m _) ?_ spoiled_after (ih ⟨gs, hg, fun x hx => .inr hx⟩ (by simpa using ha'))
          -- what's written there
          have hit : spares [b] b = false := not_spared (by simp)
          unfold after
          rw [ite_eq_right (by simp [hit])]
          have hab := agree_at ha hc.1.1 fun _ => by simp
          split
          · next hp => rw [← like_reg hc.1.2 hp, hb]; exact hab.symm
          · simp only [List.lookup_cons, beq_self_eq_true]
            rw [hb]
            exact hab.symm
        · cases hn
  | inst hreads hwrites _ ih =>
    intro ss need m ⟨its, hn, hsub⟩ ha
    have ha := agree_less ha (beforeAll_like (ends_like hf.like _) hn) hsub
    cases ss with
    | nil => simp [beforeAll] at hn
    | cons s ss =>
      simp only [beforeAll, Option.bind_eq_some_iff] at hn
      obtain ⟨gs, hg, hn⟩ := hn
      cases s with
      | move a b => simp [before] at hn
      | inst i =>
        simp only [before] at hn
        split at hn
        · next hc =>
          simp only [Bool.and_eq_true] at hc
          simp only [Option.some.injEq] at hn
          subst hn
          have hl := alike hc.1.1
          have ha' := agree_after (ps := i.spoiled) (written_like hl) (by rw [written_left hl]; exact ha)
            (by rw [written_left hl, written_right hl]; have := hc.2; simp only [writes] at this; rw [← hl.spoiled] at this; exact this)
            (by rw [written_right hl]; have := hwrites.1; rw [← hl.spoiled] at this; exact this)
          rw [written_left hl] at ha'
          rw [← hl.id]
          exact .inst (reads_old hl hc.1.2 ha (fun x hx _ => List.mem_append_left _ hx) hreads)
            (writes_old hl hc.1.2 (by rw [hl.id]; exact hwrites)) (by rw [hl.id]; exact ih ⟨gs, hg, fun x hx => .inr hx⟩ ha')
        · cases hn
  | goes he hb _ ih =>
    intro ss need m ⟨its, hn, hsub⟩ ha
    have ha := agree_less ha (beforeAll_like (ends_like hf.like _) hn) hsub
    cases ss with
    | cons s ss => simp [beforeAll] at hn
    | nil =>
      simp only [beforeAll, Option.some.injEq] at hn
      subst hn
      obtain ⟨b, hb', hnext, hr⟩ := hf.blocks _ _ hb
      refine .goes he hb' ?_
      rw [hnext]
      rw [hnext] at hr
      exact ih hr ⟨ha.1, fun x hx => ha.2 x (List.mem_flatMap.mpr ⟨_, List.mem_of_getElem? he, hx⟩)⟩

/-- **Whatever the new function does on the machine, the old one does**: from its beginning, whatever is in the registers and in the frame, in
as many steps, each instruction reads the same values, in the same order and in the same world, and what comes of it is the same. -/
theorem same_as_before {f f' : Func} {begins : List At} (h : check f f' begins = true) (hb : f.blocks[0]? = some b)
    (hb' : f'.blocks[0]? = some b') {act : Act Val World} {k m w t w'} (hr : Runs f' act k b'.steps b'.next m w 0 t w') :
    Runs f act k b.steps b.next m w 0 t w' := by
  have hf := check_all h
  obtain ⟨b1, h1, hnext, hright⟩ := hf.blocks 0 b' hb'
  rw [hb] at h1
  simp only [Option.some.injEq] at h1
  subst h1
  rw [hnext]
  rw [hnext] at hright
  exact runs_old hf hr hright ⟨fun _ => rfl, fun x hx => by simp [hf.first] at hx⟩

/-- **So it does what the function meant,** where the allocator's places are right. -/
theorem runs_as_meant {f f' : Func} {known : List Facts} {begins : List At} (hk : Registers.check f known = true)
    (h : check f f' begins = true) (hb : f.blocks[0]? = some b) (hb' : f'.blocks[0]? = some b') {act : Act Val World} {k m w t w'}
    (hr : Runs f' act k b'.steps b'.next m w 0 t w') (vs : Nat → Val) : Means f act k b.steps b.next vs w 0 t w' :=
  Registers.runs_as_meant hk hb (same_as_before h hb hb' hr) vs

/-- **And also where moves were left out first,** as `Moves.check` accepts them. -/
theorem runs_as_meant_with_fewer_moves {f f' : Func} {known : List Facts} {fates : List (List Moves.Fate)} {g : Moves.Frame}
    {has : List Moves.Has} {begins : List At} (hk : Registers.check f known = true) (hm : Moves.check f fates g has = true)
    (h : check (Moves.leftIn f fates) f' begins = true) (hb : f.blocks[0]? = some b) (hb' : f'.blocks[0]? = some b')
    {act : Act Val World} {k m w t w'} (hr : Runs f' act k b'.steps b'.next m w 0 t w') (vs : Nat → Val) :
    ∃ k', k ≤ k' ∧ Means f act k' b.steps b.next vs w 0 t w' := by
  obtain ⟨b1, h1, _⟩ := (check_all h).blocks 0 b' hb'
  exact Moves.runs_as_meant hk hm hb h1 (same_as_before h h1 hb' hr) vs

/-- **And the machine has every step of it.** -/
theorem all_have_forms {f f' : Func} {begins : List At} (h : check f f' begins = true) (hb : b' ∈ f'.blocks) (hs : s ∈ b'.steps) :
    f'.forms s = true := (check_all h).forms b' hb s hs

end Slots

#print axioms Slots.same_as_before
#print axioms Slots.runs_as_meant
#print axioms Slots.runs_as_meant_with_fewer_moves
#print axioms Slots.all_have_forms
