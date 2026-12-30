import RowsOfAFile.Columns
import RowsOfAFile.Runs

/-!
# Levels, constants, and the heads of official files

`Source::level`, `constant` and `part` of `write.rs`, `Form::level`, `constant` and `parts` of `read.rs`: what the numbers of their columns mean.
-/

namespace RowsOfAFile

open Out

/-- `u8::try_from(..)`, `u32::try_from(..)`. -/
def below (n v : Nat) : Out Nat := if v < n then ok v else no

theorem below_calm (n v : Nat) : Calm (below n v) := by unfold below; split <;> nofun

/-! ## Levels -/

/-- `LevelView`. -/
inductive Level where
  | zero
  | succ (a : Nat)
  | max (a b : Nat)
  | imax (a b : Nat)
  | param (n : Nat)
  | mvar (n : Nat)
deriving Repr, DecidableEq

/-- `Source::level`. -/
def levelNumbers (r : Nat) : Level → List Nat
  | .zero => [0, 0, 0]
  | .succ a => [1, r - a - 1, 0]
  | .max a b => [2, r - a - 1, r - b - 1]
  | .imax a b => [3, r - a - 1, r - b - 1]
  | .param n => [4, n, 0]
  | .mvar n => [5, n, 0]

/-- `id.checked_sub(v).and_then(|x| x.checked_sub(1))`. -/
def partBefore (id v : Nat) : Out Nat := if v + 1 ≤ id then ok (id - v - 1) else no

/-- `match (u8::try_from(word(0)), word(1), word(2))`. -/
def levelOf (id what a b : Nat) : Out Level :=
  match what, a, b with
  | 0, 0, 0 => ok .zero
  | 1, l, 0 => do ok (.succ (← partBefore id l))
  | 2, a, b => do ok (.max (← partBefore id a) (← partBefore id b))
  | 3, a, b => do ok (.imax (← partBefore id a) (← partBefore id b))
  | 4, n, 0 => ok (.param n)
  | 5, n, 0 => ok (.mvar n)
  | _, _, _ => no

/-- `Form::level`: the row `place` of its piece, which is the row `id`. (`LEVEL_COLUMNS` is 3.) -/
def levelAt (w : Words) (place id : Nat) : Out Level := do
  let what ← w.get (place * 3)
  let a ← w.get (place * 3 + 1)
  let b ← w.get (place * 3 + 2)
  let what ← below (2 ^ 8) what
  levelOf id what a b

/-- What the row `r` can be: its parts come before it. -/
def Level.Fits (r : Nat) : Level → Prop
  | zero => True
  | succ a => a < r
  | max a b | imax a b => a < r ∧ b < r
  | param n | mvar n => n < 2 ^ 32

theorem partBefore_is {r a : Nat} (h : a < r) : partBefore r (r - a - 1) = ok a := by
  unfold partBefore
  rw [ite_eq_left (by omega)]; congr 1; omega
theorem partBefore_ok {id v a : Nat} (h : partBefore id v = ok a) : a < id := by
  unfold partBefore at h
  split at h
  · cases h; omega
  · cases h
theorem partBefore_calm (id v : Nat) : Calm (partBefore id v) := by unfold partBefore; split <;> nofun

/-- **A level's numbers say the level.** -/
theorem levelOf_is {r : Nat} {l : Level} (h : l.Fits r) : ∃ what a b, levelNumbers r l = [what, a, b] ∧ what < 2 ^ 8 ∧ levelOf r what a b = ok l := by
  cases l with
  | zero => exact ⟨0, 0, 0, rfl, by decide, rfl⟩
  | succ a => exact ⟨1, _, 0, rfl, by decide, by simp only [levelOf]; rw [partBefore_is h]; rfl⟩
  | max a b => exact ⟨2, _, _, rfl, by decide, by simp only [levelOf]; rw [partBefore_is h.1, partBefore_is h.2]; rfl⟩
  | imax a b => exact ⟨3, _, _, rfl, by decide, by simp only [levelOf]; rw [partBefore_is h.1, partBefore_is h.2]; rfl⟩
  | param n => exact ⟨4, n, 0, rfl, by decide, rfl⟩
  | mvar n => exact ⟨5, n, 0, rfl, by decide, rfl⟩

/-- **Whatever the numbers are,** they say no level, or one whose parts come before it; and never a panic. -/
theorem levelOf_ok (id what a b : Nat) : Calm (levelOf id what a b) ∧ ∀ l, levelOf id what a b = ok l → ∀ p, (l = .succ p ∨ (∃ q, l = .max p q ∨ l = .max q p ∨ l = .imax p q ∨ l = .imax q p)) → p < id := by
  unfold levelOf
  split
  · exact ⟨nofun, fun l h p e => by cases h; rcases e with e | ⟨q, e | e | e | e⟩ <;> cases e⟩
  · refine ⟨calm_then (partBefore_calm _ _) fun _ _ => calm_ok _, fun l h p e => ?_⟩
    obtain ⟨x, h1, h⟩ := then_ok.mp h
    cases h
    rcases e with e | ⟨q, e | e | e | e⟩ <;> cases e
    exact partBefore_ok h1
  · refine ⟨calm_then (partBefore_calm _ _) fun _ _ => calm_then (partBefore_calm _ _) fun _ _ => calm_ok _, fun l h p e => ?_⟩
    obtain ⟨x, h1, h⟩ := then_ok.mp h
    obtain ⟨y, h2, h⟩ := then_ok.mp h
    cases h
    rcases e with e | ⟨q, e | e | e | e⟩ <;> cases e
    · exact partBefore_ok h1
    · exact partBefore_ok h2
  · refine ⟨calm_then (partBefore_calm _ _) fun _ _ => calm_then (partBefore_calm _ _) fun _ _ => calm_ok _, fun l h p e => ?_⟩
    obtain ⟨x, h1, h⟩ := then_ok.mp h
    obtain ⟨y, h2, h⟩ := then_ok.mp h
    cases h
    rcases e with e | ⟨q, e | e | e | e⟩ <;> cases e
    · exact partBefore_ok h1
    · exact partBefore_ok h2
  · exact ⟨nofun, fun l h p e => by cases h; rcases e with e | ⟨q, e | e | e | e⟩ <;> cases e⟩
  · exact ⟨nofun, fun l h p e => by cases h; rcases e with e | ⟨q, e | e | e | e⟩ <;> cases e⟩
  · exact ⟨nofun, nofun⟩

/-- **Levels: whoever reads what was written gets the same,** each of them. -/
theorem levels_are_read {from_ : Nat} {ls : List Level} {spare : Bytes} {to : Words} (hs : spare.length = SPARE) (fits : ∀ (i : Nat) (l : Level), ls[i]? = some l → l.Fits (from_ + i)) (top : from_ + ls.length ≤ 2 ^ 32) (hto : to.len = ls.length * 3) :
    ∃ w, columnsWork (putColumns 3 (ls.mapIdx fun i l => levelNumbers (from_ + i) l) ++ spare) 4 ls.length 3 to = ok w ∧ ∀ (i : Nat) (l : Level), ls[i]? = some l → levelAt w i (from_ + i) = ok l := by
  obtain ⟨w, e, k⟩ := columns_are_read (n := 3) (each := 4) (rows := ls.mapIdx fun i l => levelNumbers (from_ + i) l) (spare := spare) (to := to) hs (fun r hr v hv => by
    obtain ⟨i, hi, rfl⟩ := List.mem_mapIdx.mp hr
    have f := fits i ls[i] (List.getElem?_eq_getElem hi)
    have : v < 2 ^ 32 := by
      cases h : ls[i] <;> rw [h] at hv f <;> simp only [levelNumbers, List.mem_cons, List.not_mem_nil, or_false, Level.Fits] at hv f <;> omega
    exact ⟨by omega, fun _ => this⟩) (by simpa using hto)
  rw [List.length_mapIdx] at e
  refine ⟨w, e, fun i l hl => ?_⟩
  obtain ⟨what, a, b, h1, h2, h3⟩ := levelOf_is (fits i l hl)
  have get := fun j hj => k i (levelNumbers (from_ + i) l) j (by simp [hl]) hj
  rw [h1] at get
  have g0 := get 0 (by decide)
  have g1 := get 1 (by decide)
  have g2 := get 2 (by decide)
  rw [Nat.add_zero] at g0
  unfold levelAt
  rw [g0, g1, g2]
  simp only [ok_then, List.getD_cons_zero, List.getD_cons_succ]
  rw [below, ite_eq_left h2]
  exact h3

/-- A level of a piece that's whole is one, or none; and never a panic. -/
theorem levelAt_ok {w : Words} {rows place id : Nat} (h : w.len = rows * 3) (hp : place < rows) : Calm (levelAt w place id) ∧ ∀ l, levelAt w place id = ok l → ∀ p, (l = .succ p ∨ (∃ q, l = .max p q ∨ l = .max q p ∨ l = .imax p q ∨ l = .imax q p)) → p < id := by
  have get : ∀ j, j < 3 → w.get (place * 3 + j) = ok (w.at_ (place * 3 + j)) := fun j hj => by rw [Words.get, ite_eq_left (by omega)]
  have g0 := get 0 (by decide)
  rw [Nat.add_zero] at g0
  unfold levelAt
  rw [g0, get 1 (by decide), get 2 (by decide)]
  simp only [ok_then]
  refine ⟨calm_then (below_calm _ _) fun _ _ => (levelOf_ok _ _ _ _).1, fun l h => ?_⟩
  obtain ⟨what, _, h⟩ := then_ok.mp h
  exact (levelOf_ok _ _ _ _).2 l h

/-! ## Constants -/

/-- A constant's row (`ConstRow`), without its module and its level, which the module says. A value or an extra that there's none of is `NONE`, 2^32 - 1. -/
structure Const where
  name : Nat
  kind : Nat
  flags : Nat
  params : Nat
  type : Nat
  value : Nat
  extra : Nat
deriving Repr, DecidableEq

def NONE : Nat := 2 ^ 32 - 1

/-- `or_none` of `Source::constant`. -/
def oneMore (row : Nat) : Nat := if row = NONE then 0 else row + 1
/-- `or_none` of `Form::constant`: `v.checked_sub(1).unwrap_or(NONE)`. -/
def oneLess (v : Nat) : Nat := if v = 0 then NONE else v - 1

theorem oneLess_oneMore (r : Nat) : oneLess (oneMore r) = r := by
  unfold oneMore
  split
  · next h => rw [h]; rfl
  · unfold oneLess; rw [ite_eq_right (by omega)]; rfl

/-- `Source::constant`. -/
def constNumbers (c : Const) : List Nat := [c.name, c.kind ||| c.flags <<< 3, c.params, c.type, oneMore c.value, oneMore c.extra]

/-- `Form::constant`. -/
def constAt (w : Words) (place : Nat) : Out Const := do
  let what ← w.get (place * 6 + 1)
  let flags ← below (2 ^ 8) (what >>> 3)
  ok ⟨← w.get (place * 6), what % 2 ^ 8 &&& 7, flags, ← w.get (place * 6 + 2), ← w.get (place * 6 + 3), oneLess (← w.get (place * 6 + 4)), oneLess (← w.get (place * 6 + 5))⟩

/-- `Form::name_of_constant`. -/
def nameOfConstant (w : Words) (place : Nat) : Out Nat := w.get (place * 6)

theorem nameOfConstant_is {w : Words} {place : Nat} {c : Const} (h : constAt w place = ok c) : nameOfConstant w place = ok c.name := by
  unfold constAt at h
  obtain ⟨_, -, h⟩ := then_ok.mp h
  obtain ⟨_, -, h⟩ := then_ok.mp h
  obtain ⟨n, h1, h⟩ := then_ok.mp h
  obtain ⟨_, -, h⟩ := then_ok.mp h
  obtain ⟨_, -, h⟩ := then_ok.mp h
  obtain ⟨_, -, h⟩ := then_ok.mp h
  obtain ⟨_, -, h⟩ := then_ok.mp h
  cases h; exact h1

/-- What a constant can be: numbers of 32 bits, one of eight kinds, and a byte of flags. -/
structure Const.Fits (c : Const) : Prop where
  name : c.name < 2 ^ 32
  kind : c.kind < 8
  flags : c.flags < 2 ^ 8
  params : c.params < 2 ^ 32
  type : c.type < 2 ^ 32
  value : c.value < 2 ^ 32
  extra : c.extra < 2 ^ 32

theorem kind_flags {k f : Nat} (hk : k < 8) : k ||| f <<< 3 = k + 8 * f := by
  rw [or_shift (by simpa using hk)]; omega

/-- **Constants: whoever reads what was written gets the same,** each of them. -/
theorem constants_are_read {cs : List Const} {spare : Bytes} {to : Words} (hs : spare.length = SPARE) (fits : ∀ c ∈ cs, c.Fits) (hto : to.len = cs.length * 6) :
    ∃ w, columnsWork (putColumns 6 (cs.map constNumbers) ++ spare) 4 cs.length 6 to = ok w ∧ ∀ (i : Nat) (c : Const), cs[i]? = some c → constAt w i = ok c := by
  have one : ∀ v, v < 2 ^ 32 → oneMore v < 2 ^ 32 := fun v hv => by unfold oneMore; split <;> unfold NONE at * <;> omega
  obtain ⟨w, e, k⟩ := columns_are_read (n := 6) (each := 4) (rows := cs.map constNumbers) (spare := spare) (to := to) hs (fun r hr v hv => by
    obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hr
    have f := fits c hc
    have := one _ f.value
    have := one _ f.extra
    have := f.name; have := f.params; have := f.type; have := f.kind; have := f.flags
    have : v < 2 ^ 32 := by
      simp only [constNumbers, List.mem_cons, List.not_mem_nil, or_false] at hv
      rw [kind_flags f.kind] at hv
      omega
    exact ⟨by omega, fun _ => this⟩) (by simpa using hto)
  rw [List.length_map] at e
  refine ⟨w, e, fun i c hc => ?_⟩
  have f := fits c (List.mem_of_getElem? hc)
  have get := fun j hj => k i (constNumbers c) j (by simp [hc]) hj
  have g0 := get 0 (by decide)
  rw [Nat.add_zero] at g0
  unfold constAt
  rw [g0, get 1 (by decide), get 2 (by decide), get 3 (by decide), get 4 (by decide), get 5 (by decide)]
  simp only [ok_then, constNumbers, List.getD_cons_zero, List.getD_cons_succ, oneLess_oneMore]
  have hk := f.kind
  have hf := f.flags
  rw [kind_flags hk, Nat.shiftRight_eq_div_pow, below, ite_eq_left (by omega)]
  simp only [ok_then]
  rw [show (7 : Nat) = 2 ^ 3 - 1 from rfl, and_low, show (c.kind + 8 * c.flags) % 2 ^ 8 % 2 ^ 3 = c.kind by omega, show (c.kind + 8 * c.flags) / 2 ^ 3 = c.flags by omega]

/-- A constant of a piece that's whole is one, or none; and never a panic. -/
theorem constAt_calm {w : Words} {rows place : Nat} (h : w.len = rows * 6) (hp : place < rows) : Calm (constAt w place) := by
  have get : ∀ j, j < 6 → w.get (place * 6 + j) = ok (w.at_ (place * 6 + j)) := fun j hj => by rw [Words.get, ite_eq_left (by omega)]
  have g0 := get 0 (by decide)
  rw [Nat.add_zero] at g0
  unfold constAt
  rw [g0, get 1 (by decide), get 2 (by decide), get 3 (by decide), get 4 (by decide), get 5 (by decide)]
  simp only [ok_then]
  exact calm_then (below_calm _ _) fun _ _ => calm_ok _

/-! ## The heads of official files -/

/-- `a + b` in 32 bits. -/
def add32 (a b : Nat) : Out Nat := if a + b < 2 ^ 32 then ok (a + b) else panics

/-- `Form::module`, of a module's 16 numbers (`module::ROW`): the first constant of each of its three levels, and the one behind the last. (`module::CONSTS` is 3, `COUNTS` 4.) -/
def levelsOf (m : List Nat) : Out (List (Nat × Nat)) := do
  let a ← idx m 3
  let b ← add32 a (← idx m 4)
  let c ← add32 b (← idx m 5)
  let d ← add32 c (← idx m 6)
  ok [(a, b), (b, c), (c, d)]

/-- What a module's row says of its official file of the level `level`: which constants are its, and which value its entries. (`module::ENTRIES` is 8, `CODE` 11.) -/
def saysOf (m : List Nat) (level : Nat) : Out ((Nat × Nat) × Nat) := do
  let consts ← levelsOf m
  if level ≤ 2 then do ok (← idx consts level, ← idx m (8 + level))
  else if level ≤ 4 then do
    let last ← idx consts 2
    ok ((last.2, last.2), ← idx m (11 + (level - 3)))
  else no

/-- `PartInfo`: `maker` is the place of its version and its commit in the front's array. -/
structure Part where
  module : Nat
  level : Nat
  version : Nat
  flags : Nat
  isModule : Bool
  maker : Nat
  base : Nat
  imports : Nat
  entries : Nat
  extra : Nat
  first : Nat
  last : Nat
deriving Repr, DecidableEq

/-- `Source::part`: its constants and its entries the module's row says. -/
def partNumbers (p : Part) : List Nat := [p.module, p.level, p.version ||| p.flags <<< 8 ||| (if p.isModule then 1 else 0) <<< 16, p.maker, p.base, p.imports, p.extra]

/-- The closure `part` in `Form::parts`: there are so many makers, and `mods` are the modules. -/
def partAt (w : Words) (place makers : Nat) (mods : List (List Nat)) : Out Part := do
  let word := fun k => w.get (place * 7 + k) >>= below (2 ^ 32)
  let how ← word 2
  let maker ← word 3
  let _ ← when (maker < makers)
  let module ← word 0
  let level ← word 1
  let row ← of mods[module]?
  let says ← saysOf row level
  let base ← w.get (place * 7 + 4) >>= below (2 ^ 48)
  let imports ← word 5
  let extra ← word 6
  ok ⟨module, level, how % 2 ^ 8, (how >>> 8) % 2 ^ 8, how >>> 16 &&& 1 ≠ 0, maker, base, imports, says.2, extra, says.1.1, says.1.2⟩

/-- `Form::part_heads`: its module, its level, and whether it's of the module system. -/
def partHead (w : Words) (place : Nat) : Out (Nat × Nat × Bool) := do
  let module ← w.get (place * 7 + 0) >>= below (2 ^ 32)
  let level ← w.get (place * 7 + 1) >>= below (2 ^ 8)
  let how ← w.get (place * 7 + 2)
  ok (module, level, how >>> 16 &&& 1 ≠ 0)

/-- **It says of a row what the whole row says,** where that can be read. -/
theorem partHead_is {w : Words} {place makers : Nat} {mods : List (List Nat)} {p : Part} (h : partAt w place makers mods = ok p) (level : p.level < 2 ^ 8) : partHead w place = ok (p.module, p.level, p.isModule) := by
  unfold partAt at h
  simp only at h
  obtain ⟨how, h1, h⟩ := then_ok.mp h
  obtain ⟨maker, -, h⟩ := then_ok.mp h
  obtain ⟨_, -, h⟩ := then_ok.mp h
  obtain ⟨m, h2, h⟩ := then_ok.mp h
  obtain ⟨l, h3, h⟩ := then_ok.mp h
  obtain ⟨_, -, h⟩ := then_ok.mp h
  obtain ⟨_, -, h⟩ := then_ok.mp h
  obtain ⟨_, -, h⟩ := then_ok.mp h
  obtain ⟨_, -, h⟩ := then_ok.mp h
  obtain ⟨_, -, h⟩ := then_ok.mp h
  cases h
  have low {k n v : Nat} (e : (w.get k >>= below n) = ok v) : w.get k = ok v ∧ v < n := by
    obtain ⟨x, e1, e2⟩ := then_ok.mp e
    unfold below at e2
    split at e2
    · next lt => cases e2; exact ⟨e1, lt⟩
    · cases e2
  unfold partHead
  rw [h2, (low h3).1, (low h1).1]
  simp only [ok_then]
  rw [below, ite_eq_left level]; rfl

/-- What the head of an official file can be: its numbers have room, and its constants and its entries are those that its module's row says. -/
structure Part.Fits (p : Part) (makers : Nat) (mods : List (List Nat)) : Prop where
  module : p.module < 2 ^ 32
  level : p.level ≤ 4
  version : p.version < 2 ^ 8
  flags : p.flags < 2 ^ 8
  maker : p.maker < makers ∧ p.maker < 2 ^ 32
  base : p.base < 2 ^ 48
  imports : p.imports < 2 ^ 32
  extra : p.extra < 2 ^ 32
  says : ∃ m, mods[p.module]? = some m ∧ saysOf m p.level = ok ((p.first, p.last), p.entries)

/-- A module's row that `has_its_arrays` has let pass: its constants are numbers of 32 bits. -/
def ModuleRight (m : List Nat) : Prop := m.length = 16 ∧ ∀ a b c d, m[3]? = some a → m[4]? = some b → m[5]? = some c → m[6]? = some d → a + b + c + d < 2 ^ 32

theorem levelsOf_is {m : List Nat} (h : ModuleRight m) : ∃ a b c d, m[3]? = some a ∧ m[4]? = some b ∧ m[5]? = some c ∧ m[6]? = some d ∧ levelsOf m = ok [(a, a + b), (a + b, a + b + c), (a + b + c, a + b + c + d)] := by
  obtain ⟨len, small⟩ := h
  have at_ : ∀ i, i < 16 → ∃ v, m[i]? = some v := fun i hi => ⟨_, List.getElem?_eq_getElem (by omega)⟩
  obtain ⟨a, ha⟩ := at_ 3 (by decide)
  obtain ⟨b, hb⟩ := at_ 4 (by decide)
  obtain ⟨c, hc⟩ := at_ 5 (by decide)
  obtain ⟨d, hd⟩ := at_ 6 (by decide)
  have := small a b c d ha hb hc hd
  refine ⟨a, b, c, d, ha, hb, hc, hd, ?_⟩
  unfold levelsOf
  rw [idx_is ha, idx_is hb, idx_is hc, idx_is hd]
  simp only [ok_then, add32]
  rw [ite_eq_left (by omega)]
  simp only [ok_then]
  rw [ite_eq_left (by omega)]
  simp only [ok_then]
  rw [ite_eq_left (by omega)]; rfl

theorem saysOf_calm {m : List Nat} (h : ModuleRight m) (level : Nat) : Calm (saysOf m level) := by
  obtain ⟨a, b, c, d, -, -, -, -, e⟩ := levelsOf_is h
  have at_ : ∀ i, i < 16 → ∃ v, idx m i = ok v := fun i hi => ⟨_, idx_is (List.getElem?_eq_getElem (by have := h.1; omega))⟩
  unfold saysOf
  rw [e]
  simp only [ok_then]
  split
  · next l =>
    obtain ⟨v, hv⟩ := at_ (8 + level) (by omega)
    have : ∃ x, idx [(a, a + b), (a + b, a + b + c), (a + b + c, a + b + c + d)] level = ok x := ⟨_, idx_is (List.getElem?_eq_getElem (by simp; omega))⟩
    obtain ⟨x, hx⟩ := this
    rw [hx, hv]; nofun
  · split
    · next l =>
      obtain ⟨v, hv⟩ := at_ (11 + (level - 3)) (by omega)
      rw [idx_is (a := (a + b + c, a + b + c + d)) rfl, hv]; nofun
    · exact calm_no

theorem how_is {v f m : Nat} (hv : v < 2 ^ 8) (hf : f < 2 ^ 8) : v ||| f <<< 8 ||| m <<< 16 = v + 2 ^ 8 * f + 2 ^ 16 * m := by
  rw [or_shift hv, or_shift (by omega)]; omega

/-- **The heads of official files: whoever reads what was written gets the same,** each of them. -/
theorem parts_are_read {ps : List Part} {makers : Nat} {mods : List (List Nat)} {spare : Bytes} {to : Words} (hs : spare.length = SPARE) (fits : ∀ p ∈ ps, p.Fits makers mods) (hto : to.len = ps.length * 7) :
    ∃ w, columnsWork (putColumns 7 (ps.map partNumbers) ++ spare) 8 ps.length 7 to = ok w ∧ ∀ (i : Nat) (p : Part), ps[i]? = some p → partAt w i makers mods = ok p := by
  have bit : ∀ p : Part, (if p.isModule then 1 else 0) < 2 := fun p => by split <;> decide
  obtain ⟨w, e, k⟩ := columns_are_read (n := 7) (each := 8) (rows := ps.map partNumbers) (spare := spare) (to := to) hs (fun r hr v hv => by
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hr
    have f := fits p hp
    have := f.module; have := f.level; have := f.version; have := f.flags; have := f.maker; have := f.base; have := f.imports; have := f.extra
    have := bit p
    have : v < 2 ^ 64 := by
      simp only [partNumbers, List.mem_cons, List.not_mem_nil, or_false] at hv
      rw [how_is f.version f.flags] at hv
      omega
    exact ⟨this, nofun⟩) (by simpa using hto)
  rw [List.length_map] at e
  refine ⟨w, e, fun i p hp => ?_⟩
  have f := fits p (List.mem_of_getElem? hp)
  have := f.module; have := f.level; have := f.version; have := f.flags; have := f.maker; have := f.base; have := f.imports; have := f.extra
  obtain ⟨m, says1, says2⟩ := f.says
  have := bit p
  have get := fun j hj => k i (partNumbers p) j (by simp [hp]) hj
  have small : ∀ v n, v < n → below n v = ok v := fun v n h => by rw [below, ite_eq_left h]
  have hhow : p.version + 2 ^ 8 * p.flags + 2 ^ 16 * (if p.isModule then 1 else 0) < 2 ^ 32 := by omega
  unfold partAt
  simp only [get 0 (by decide), get 1 (by decide), get 2 (by decide), get 3 (by decide), get 4 (by decide), get 5 (by decide), get 6 (by decide), ok_then, partNumbers, List.getD_cons_zero, List.getD_cons_succ, how_is f.version f.flags]
  rw [small _ _ hhow, small _ _ (by omega : p.maker < 2 ^ 32), small _ _ (by omega : p.level < 2 ^ 32), small _ _ f.base, small _ _ f.imports, small _ _ f.extra, small _ _ f.module]
  simp only [ok_then]
  rw [show decide (p.maker < makers) = true by simp; omega]
  simp only [when_true, ok_then]
  rw [says1]
  simp only [of_some, ok_then]
  rw [says2]
  simp only [ok_then]
  have e1 : (p.version + 2 ^ 8 * p.flags + 2 ^ 16 * (if p.isModule then 1 else 0)) % 2 ^ 8 = p.version := by omega
  have e2 : (p.version + 2 ^ 8 * p.flags + 2 ^ 16 * (if p.isModule then 1 else 0)) >>> 8 % 2 ^ 8 = p.flags := by rw [Nat.shiftRight_eq_div_pow]; omega
  have e3 : (p.version + 2 ^ 8 * p.flags + 2 ^ 16 * (if p.isModule then 1 else 0)) >>> 16 &&& 1 = if p.isModule then 1 else 0 := by
    rw [Nat.shiftRight_eq_div_pow, Nat.and_one_is_mod]; omega
  rw [e1, e2, e3]
  cases p with
  | mk _ _ _ _ m => cases m <;> rfl

/-- A head of a piece that's whole is one whose constants and entries its module's row says, or none; and never a panic. -/
theorem partAt_ok {w : Words} {rows place makers : Nat} {mods : List (List Nat)} (h : w.len = rows * 7) (hp : place < rows) (hm : ∀ m ∈ mods, ModuleRight m) :
    Calm (partAt w place makers mods) ∧ ∀ p, partAt w place makers mods = ok p → ∃ m, mods[p.module]? = some m ∧ saysOf m p.level = ok ((p.first, p.last), p.entries) := by
  have get : ∀ j, j < 7 → w.get (place * 7 + j) = ok (w.at_ (place * 7 + j)) := fun j hj => by rw [Words.get, ite_eq_left (by omega)]
  unfold partAt
  simp only [get 0 (by decide), get 1 (by decide), get 2 (by decide), get 3 (by decide), get 4 (by decide), get 5 (by decide), get 6 (by decide), ok_then]
  constructor
  · refine calm_then (below_calm _ _) fun _ _ => calm_then (below_calm _ _) fun _ _ => calm_then (calm_when _) fun _ _ => calm_then (below_calm _ _) fun _ _ => calm_then (below_calm _ _) fun _ _ => ?_
    refine calm_then (calm_of _) fun row hr => ?_
    have right : ModuleRight row := by
      cases g : mods[(_ : Nat)]? with
      | none => rw [g] at hr; cases hr
      | some x => rw [g] at hr; cases hr; exact hm _ (List.mem_of_getElem? g)
    exact calm_then (saysOf_calm right _) fun _ _ => calm_then (below_calm _ _) fun _ _ => calm_then (below_calm _ _) fun _ _ => calm_then (below_calm _ _) fun _ _ => calm_ok _
  · intro p e
    obtain ⟨_, _, e⟩ := then_ok.mp e
    obtain ⟨_, _, e⟩ := then_ok.mp e
    obtain ⟨_, _, e⟩ := then_ok.mp e
    obtain ⟨module, _, e⟩ := then_ok.mp e
    obtain ⟨level, _, e⟩ := then_ok.mp e
    obtain ⟨row, h1, e⟩ := then_ok.mp e
    obtain ⟨says, h2, e⟩ := then_ok.mp e
    obtain ⟨_, _, e⟩ := then_ok.mp e
    obtain ⟨_, _, e⟩ := then_ok.mp e
    obtain ⟨_, _, e⟩ := then_ok.mp e
    cases e
    refine ⟨row, ?_, h2⟩
    cases g : mods[module]? with
    | none => rw [g] at h1; cases h1
    | some x => rw [g] at h1; cases h1; rfl

end RowsOfAFile
