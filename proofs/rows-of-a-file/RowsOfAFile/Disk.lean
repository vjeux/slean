import RowsOfAFile.Lz4Pack
import RowsOfAFile.Far
import RowsOfAFile.Runs

/-!
# A piece on the disk

`pieces` and `of_rows` of `write.rs`: how a piece's bytes get into the file. `Form::open`, `unpack` and `read_piece` of `read.rs`: how they come back.
-/

namespace RowsOfAFile

open Out

/-- `length.next_power_of_two()`, for more than one. -/
def nextPower (n : Nat) : Nat := 2 ^ (Nat.log2 (n - 1) + 1)

/-- `padded`. -/
def padded (length : Nat) : Nat := if length ≤ 0x400 then length else if length ≤ 0x4000 then nextPower length else (length + 0x3FFF) / 0x4000 * 0x4000

theorem padded_ge (n : Nat) : n ≤ padded n := by
  unfold padded
  split
  · exact Nat.le_refl _
  · split
    · have := Nat.lt_log2_self (n := n - 1)
      unfold nextPower; omega
    · omega

def zeros (n : Nat) : Bytes := List.replicate n 0

/-- `PieceRow`: how long a piece is in the file, how long unpacked, and the first 16 bytes of the hash of what's in the file, and zeros behind it. -/
structure PieceRow where
  length : Nat
  unpacked : Nat
  sum : Bytes

/-! ## As it's written -/

/-- The end of `pieces`: a piece's row, and what gets into the file. `hash` is BLAKE3; nothing here goes by what it is. -/
def packPiece (hash : Bytes → Bytes) (isLibrary : Bool) (b : Bytes) : Out (PieceRow × Bytes) := do
  let packed ← (if isLibrary then best b else quick b)
  let packed := if packed.length ≥ b.length then b else packed
  if max b.length packed.length < 2 ^ 32 then ok (⟨packed.length, b.length, (hash (packed ++ zeros (padded packed.length - packed.length))).take 16⟩, packed) else no

/-- What a piece's row says that was written. -/
structure Packed (hash : Bytes → Bytes) (b : Bytes) (p : PieceRow) (packed : Bytes) : Prop where
  length : p.length = packed.length
  unpacked : p.unpacked = b.length
  sum : p.sum = (hash (packed ++ zeros (padded packed.length - packed.length))).take 16
  short : packed.length ≤ b.length ∧ b.length < 2 ^ 32
  long : b.length / 255 ≤ packed.length
  plain : packed.length = b.length → packed = b
  back : packed.length < b.length → best b = ok packed ∨ quick b = ok packed

theorem packPiece_is {hash : Bytes → Bytes} {isLibrary : Bool} {b packed : Bytes} {p : PieceRow} (h : packPiece hash isLibrary b = ok (p, packed)) : Packed hash b p packed := by
  unfold packPiece at h
  obtain ⟨x, h1, h2⟩ := then_ok.mp h
  have way : best b = ok x ∨ quick b = ok x := by
    split at h1
    · exact .inl h1
    · exact .inr h1
  by_cases c : x.length ≥ b.length
  · simp only [c, ↓reduceIte] at h2
    split at h2
    · next small =>
      have e := Out.ok.inj h2
      simp only [Prod.mk.injEq] at e
      obtain ⟨e1, e2⟩ := e
      subst e2; subst e1
      exact ⟨rfl, rfl, rfl, ⟨Nat.le_refl _, by omega⟩, Nat.div_le_self _ _, fun _ => rfl, fun h => absurd h (Nat.lt_irrefl _)⟩
    · cases h2
  · simp only [c, ↓reduceIte] at h2
    split at h2
    · next small =>
      have e := Out.ok.inj h2
      simp only [Prod.mk.injEq] at e
      obtain ⟨e1, e2⟩ := e
      subst e2; subst e1
      have big : b.length < 2 ^ 32 := by omega
      exact ⟨rfl, rfl, rfl, ⟨by omega, big⟩, packed_is_long_enough big way, fun h => by omega, fun _ => way⟩
    · cases h2

/-- Every piece can be written that's shorter than 2^32 bytes. -/
theorem packPiece_ok {hash : Bytes → Bytes} {isLibrary : Bool} {b : Bytes} (big : b.length < 2 ^ 32) : ∃ p packed, packPiece hash isLibrary b = ok (p, packed) := by
  unfold packPiece
  have made : ∃ x, (if isLibrary then best b else quick b) = ok x := by
    split
    · obtain ⟨l, plain, e, -⟩ := best_is big; exact ⟨_, e⟩
    · obtain ⟨l, plain, e, -⟩ := quick_is b; exact ⟨_, e⟩
  obtain ⟨x, e⟩ := made
  rw [e]
  simp only [ok_then]
  rw [ite_eq_left (by split <;> omega)]
  exact ⟨_, _, rfl⟩

/-! ## As it's read -/

/-- `room_for`: where the bytes of the file go, and how much room there is in all. -/
def roomFor (p : PieceRow) : Nat × Nat :=
  let at_ := if p.length < p.unpacked then p.unpacked + margin p.length - p.length else 0
  (at_, max (at_ + padded p.length) (p.unpacked + 16))

/-- `Form::read_piece`: what's in the room `to` then, or `no` where that's not the piece. (A library's file is asked by its descriptor first, and where that gives something else once more by its path: `file` is the one of the two that gives
the piece, or the second one, and nothing of the first one is left in the room, all of which is written again.) -/
def readPiece (hash : Bytes → Bytes) (file : Bytes) (p : PieceRow) (from_ : Nat) (to : Bytes) : Out Bytes := do
  let at_ := (roomFor p).1
  -- (`its[length..].fill(0)`, `read_whole_at(&mut its[..length], from)`)
  let to ← set to (at_ + p.length) (zeros (padded p.length - p.length))
  let read ← get file from_ p.length
  let to ← set to at_ read
  let its ← cut to at_ (padded p.length)
  if (hash its).take 16 ≠ p.sum then no else
  if p.length = p.unpacked then ok to else do
  let room ← slice to 0 (at_ + p.length)
  let room ← unpacked room p.length p.unpacked
  ok (room ++ to.drop (at_ + p.length))

/-- What `unpack` gives to whoever asked: `Some(p.unpacked as usize + SPARE)`. -/
def pieceOf (hash : Bytes → Bytes) (file : Bytes) (p : PieceRow) (from_ : Nat) (to : Bytes) : Out Bytes := do
  let to ← readPiece hash file p from_ to
  ok (to.take (p.unpacked + 16))

theorem length_zeros (n : Nat) : (zeros n).length = n := by simp [zeros]

theorem roomFor_fits (p : PieceRow) : (roomFor p).1 + padded p.length ≤ (roomFor p).2 ∧ p.unpacked + 16 ≤ (roomFor p).2 ∧ p.length ≤ padded p.length := by
  have := padded_ge p.length
  unfold roomFor
  simp only; omega

/-- **Whatever is in the file, reading a piece never panics:** it's as long as the front says, or there's none. -/
theorem pieceOf_ok {hash : Bytes → Bytes} {file : Bytes} {p : PieceRow} {from_ : Nat} {to : Bytes} (ht : to.length = (roomFor p).2) : Calm (pieceOf hash file p from_ to) ∧ ∀ b, pieceOf hash file p from_ to = ok b → b.length = p.unpacked + 16 := by
  obtain ⟨r1, r2, r3⟩ := roomFor_fits p
  have key : Calm (readPiece hash file p from_ to) ∧ ∀ r, readPiece hash file p from_ to = ok r → r.length = to.length := by
    unfold readPiece
    simp only
    generalize (roomFor p).1 = at_ at *
    obtain ⟨t1, e1, l1, -⟩ := set_is (to := to) (p := at_ + p.length) (x := zeros (padded p.length - p.length)) (by rw [length_zeros]; omega)
    rw [e1]
    simp only [ok_then]
    cases g : get file from_ p.length with
    | no => exact ⟨nofun, nofun⟩
    | panics => exact absurd g (calm_get _ _ _)
    | ok read =>
      have lr := (get_ok g).2.2
      simp only [ok_then]
      obtain ⟨t2, e2, l2, -⟩ := set_is (to := t1) (p := at_) (x := read) (by omega)
      rw [e2]
      simp only [ok_then]
      rw [cut_of (by omega)]
      simp only [ok_then]
      split
      · exact ⟨nofun, nofun⟩
      · split
        · exact ⟨nofun, fun r h => by cases h; omega⟩
        · rw [slice, ite_eq_left ⟨Nat.zero_le _, by omega⟩]
          simp only [ok_then, List.drop_zero, Nat.sub_zero]
          obtain ⟨c, k⟩ := unpacked_ok (t2.take (at_ + p.length)) p.length p.unpacked
          refine ⟨calm_then c fun _ _ => calm_ok _, fun r h => ?_⟩
          obtain ⟨room, h1, h2⟩ := then_ok.mp h
          cases h2
          have := k room h1
          simp only [List.length_append, List.length_drop, this, List.length_take]; omega
  unfold pieceOf
  refine ⟨calm_then key.1 fun _ _ => calm_ok _, fun b h => ?_⟩
  obtain ⟨r, h1, h2⟩ := then_ok.mp h
  cases h2
  have := key.2 r h1
  simp only [List.length_take]; omega

/-- **A piece that was written is the one that's read,** with sixteen bytes behind it that nobody knows. -/
theorem pieceOf_is {hash : Bytes → Bytes} {file b packed : Bytes} {p : PieceRow} {from_ : Nat} {to : Bytes} (h : Packed hash b p packed) (st : Stands file from_ packed) (ht : to.length = (roomFor p).2) :
    ∃ behind, pieceOf hash file p from_ to = ok (b ++ behind) ∧ behind.length = 16 := by
  obtain ⟨r1, r2, r3⟩ := roomFor_fits p
  have hl := h.length
  have hu := h.unpacked
  have sh := h.short
  have key : ∃ r, readPiece hash file p from_ to = ok r ∧ r.length = to.length ∧ r.take b.length = b := by
    unfold readPiece
    simp only
    generalize ha : (roomFor p).1 = at_ at *
    obtain ⟨t1, e1, l1, s1, -⟩ := set_is (to := to) (p := at_ + p.length) (x := zeros (padded p.length - p.length)) (by rw [length_zeros]; omega)
    rw [e1]
    simp only [ok_then]
    have g : get file from_ p.length = ok packed := by rw [hl]; exact st.get
    rw [g]
    simp only [ok_then]
    obtain ⟨t2, e2, l2, s2, o2⟩ := set_is (to := t1) (p := at_) (x := packed) (by omega)
    rw [e2]
    simp only [ok_then]
    rw [cut_of (by omega)]
    simp only [ok_then]
    -- what's hashed is what was hashed
    have z2 := o2 _ _ (.inr (by rw [hl]; exact Nat.le_refl _)) s1
    have its : (t2.drop at_).take (padded p.length) = packed ++ zeros (padded p.length - p.length) := by
      have both : Stands t2 at_ (packed ++ zeros (padded p.length - p.length)) := by
        obtain ⟨a1, a2⟩ := stands_iff.mp s2
        obtain ⟨b1, b2⟩ := stands_iff.mp z2
        rw [length_zeros] at b1 b2
        refine stands_iff.mpr ⟨by rw [List.length_append, length_zeros]; omega, fun i hi => ?_⟩
        rw [List.length_append, length_zeros] at hi
        by_cases c : i < packed.length
        · rw [List.getElem?_append_left c, a2 i c]
        · rw [List.getElem?_append_right (by omega), ← b2 (i - packed.length) (by omega)]; congr 1; omega
      have := both.drop
      rwa [List.length_append, length_zeros, ← hl, show p.length + (padded p.length - p.length) = padded p.length by omega] at this
    rw [its, h.sum, ← hl, ite_eq_right (by simp)]
    by_cases c : p.length = p.unpacked
    · rw [ite_eq_left c]
      have e : packed = b := h.plain (by omega)
      have a0 : at_ = 0 := by rw [← ha]; unfold roomFor; simp only; rw [ite_eq_right (by omega)]
      subst a0
      refine ⟨t2, rfl, by omega, ?_⟩
      have := s2.drop
      rwa [List.drop_zero, e] at this
    · rw [ite_eq_right c]
      have lt : packed.length < b.length := by omega
      have a1 : at_ + p.length = p.unpacked + margin p.length := by rw [← ha]; unfold roomFor margin; simp only; rw [ite_eq_left (by omega)]; omega
      rw [slice, ite_eq_left ⟨Nat.zero_le _, by omega⟩]
      simp only [ok_then, List.drop_zero, Nat.sub_zero]
      -- the packed bytes are at the end of the room
      have room : t2.take (at_ + p.length) = t2.take at_ ++ packed := by
        rw [List.take_add, hl, s2.drop]
      rw [room, hl, hu]
      obtain ⟨r, e3, l3, t3⟩ := packed_comes_back (junk := t2.take at_) sh.2 (h.back lt) (by simp only [List.length_take]; rw [← hl, ← hu]; omega)
      rw [e3]
      simp only [ok_then]
      have lr : b.length ≤ r.length := by
        have := congrArg List.length t3
        simp only [List.length_take] at this; omega
      refine ⟨_, rfl, ?_, ?_⟩
      · simp only [List.length_append, List.length_drop, l3, List.length_take]; omega
      · rw [List.take_append_of_le_length lr, t3]
  obtain ⟨r, e, l, t⟩ := key
  refine ⟨(r.drop b.length).take 16, ?_, by simp only [List.length_take, List.length_drop]; omega⟩
  unfold pieceOf
  rw [e]
  simp only [ok_then]
  rw [hu, List.take_add, t]

/-! ## Where a piece begins -/

/-- The loop over the pieces in `Form::open`: where every 64th begins, and where they end. (`STEP` is 64, `MOST_FROM_ONE` 255.) -/
def beginsLoop : (i at_ : Nat) → List PieceRow → Out (List Nat × Nat)
  | _, at_, [] => ok ([], at_)
  | i, at_, p :: l =>
    if p.unpacked < p.length ∨ p.unpacked / 255 > p.length then no else do
    let (begins, end_) ← beginsLoop (i + 1) (at_ + p.length) l
    ok (if i % 64 = 0 then at_ :: begins else begins, end_)

/-- `from` in `Form::unpack`: `self.begins[known] + before.sum()`, where `known` is `piece / STEP`. -/
def beginOf (begins : List Nat) (rows : List PieceRow) (c : Nat) : Out Nat := do
  let from_ ← idx begins (c / 64)
  ok (from_ + (((rows.drop (c / 64 * 64)).take (c - c / 64 * 64)).map PieceRow.length).sum)

/-- How long all pieces before `c` are. -/
def lengthBefore (rows : List PieceRow) (c : Nat) : Nat := ((rows.take c).map PieceRow.length).sum

theorem beginsLoop_is {i at_ : Nat} {l : List PieceRow} (h : ∀ p ∈ l, p.length ≤ p.unpacked ∧ p.unpacked / 255 ≤ p.length) :
    ∃ begins, beginsLoop i at_ l = ok (begins, at_ + (l.map PieceRow.length).sum) ∧ ∀ c, c < l.length → (i + c) % 64 = 0 → begins[(i + c) / 64 - (i + 63) / 64]? = some (at_ + lengthBefore l c) := by
  induction l generalizing i at_ with
  | nil => exact ⟨[], rfl, fun c hc => absurd hc (Nat.not_lt_zero _)⟩
  | cons p l ih =>
    obtain ⟨h1, h2⟩ := List.forall_mem_cons.mp h
    obtain ⟨begins, e, k⟩ := ih (i := i + 1) (at_ := at_ + p.length) h2
    rw [beginsLoop, ite_eq_right (by omega), e]
    simp only [ok_then]
    refine ⟨_, by rw [List.map_cons, List.sum_cons, Nat.add_assoc], fun c hc hm => ?_⟩
    cases c with
    | zero =>
      rw [Nat.add_zero] at hm ⊢
      rw [ite_eq_left hm, show i / 64 - (i + 63) / 64 = 0 by omega]
      simp [lengthBefore]
    | succ c =>
      have := k c (by simpa using hc) (by omega)
      have e2 : lengthBefore (p :: l) (c + 1) = p.length + lengthBefore l c := by simp [lengthBefore]
      rw [e2, ← Nat.add_assoc at_]
      by_cases z : i % 64 = 0
      · rw [ite_eq_left z, show (i + (c + 1)) / 64 - (i + 63) / 64 = ((i + 1 + c) / 64 - (i + 1 + 63) / 64) + 1 by omega, List.getElem?_cons_succ]
        exact this
      · rw [ite_eq_right z, show (i + (c + 1)) / 64 - (i + 63) / 64 = (i + 1 + c) / 64 - (i + 1 + 63) / 64 by omega]
        exact this

/-- **Each piece begins where the ones before it end.** -/
theorem beginOf_is {start : Nat} {rows : List PieceRow} {begins : List Nat} {end_ : Nat} (h : ∀ p ∈ rows, p.length ≤ p.unpacked ∧ p.unpacked / 255 ≤ p.length) (e : beginsLoop 0 start rows = ok (begins, end_)) {c : Nat} (hc : c < rows.length) :
    beginOf begins rows c = ok (start + lengthBefore rows c) := by
  obtain ⟨begins', e', k⟩ := beginsLoop_is (i := 0) (at_ := start) h
  rw [e] at e'; cases e'
  have := k (c / 64 * 64) (by omega) (by omega)
  rw [show (0 + c / 64 * 64) / 64 - (0 + 63) / 64 = c / 64 by omega] at this
  unfold beginOf
  rw [idx_is this]
  simp only [ok_then]
  congr 1
  have t : rows.take c = rows.take (c / 64 * 64) ++ (rows.drop (c / 64 * 64)).take (c - c / 64 * 64) := by rw [← List.take_add]; congr 1; omega
  unfold lengthBefore
  rw [t, List.map_append, List.sum_append, Nat.add_assoc]

end RowsOfAFile
