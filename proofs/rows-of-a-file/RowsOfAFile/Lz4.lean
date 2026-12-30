import RowsOfAFile.Memory

/-!
# A piece is unpacked where it lies

`form/lz4.rs`: what a block of LZ4 says, and `unpack`, which writes it over the packed bytes as they're read. `put` of `form/lz4_pack.rs`, which writes one sequence.
-/

namespace RowsOfAFile

open Out

/-! ## A block -/

/-- `while n >= 255 { out.push(255); n -= 255; } out.push(n as u8)`. -/
def longBytes (n : Nat) : Bytes := if n ≥ 255 then UInt8.ofNat 255 :: longBytes (n - 255) else [UInt8.ofNat n]
termination_by n
decreasing_by omega

/-- `put_length`. -/
def putLength (n : Nat) : Bytes := if n ≥ 15 then longBytes (n - 15) else []

/-- `put`: `plain`, then the match that begins so far back and is so long. (`SHORTEST` is 4.) -/
def putSeq (plain : Bytes) (matched : Option (Nat × Nat)) : Bytes :=
  let length := match matched with
    | some m => m.2 - 4
    | none => 0
  UInt8.ofNat (min plain.length 15 <<< 4 ||| min length 15) :: (putLength plain.length ++ plain ++ match matched with
    | some m => bytes 2 m.1 ++ putLength length
    | none => [])

/-- A sequence with a match. -/
structure Seq where
  plain : Bytes
  back : Nat
  n : Nat

/-- A block: sequences, and the last one, which has no match. -/
def block (l : List Seq) (last : Bytes) : Bytes := (l.map fun s => putSeq s.plain (some (s.back, s.n))).flatten ++ putSeq last none

/-- The sequences say `b` from its byte `from_` on: each its plain bytes, and then bytes that are those so far back. -/
def Told (b : Bytes) : (from_ : Nat) → List Seq → (last : Bytes) → Prop
  | from_, [], last => from_ ≤ b.length ∧ last = b.drop from_
  | from_, s :: l, last => s.plain = (b.drop from_).take s.plain.length ∧ 1 ≤ s.back ∧ s.back ≤ 65535 ∧ s.back ≤ from_ + s.plain.length ∧ 4 ≤ s.n ∧ from_ + s.plain.length + s.n ≤ b.length ∧
      (∀ i, i < s.n → b[from_ + s.plain.length + i]? = b[from_ + s.plain.length - s.back + i]?) ∧ Told b (from_ + s.plain.length + s.n) l last

/-! ## `unpack` -/

/-- `margin`. -/
def margin (packed : Nat) : Nat := packed >>> 8 + 32

/-- `room.copy_within(from..from + n, to)`; and `step`, for 16 bytes: all are read before any is written. -/
def copyWithin (room : Bytes) (from_ n to : Nat) : Out Bytes := do
  let x ← cut room from_ n
  set room to x

/-- The loop in `length`. -/
def lengthLoop (room : Bytes) (at_ n : Nat) : Out (Nat × Nat) :=
  match _h : room[at_]? with
  | none => no
  | some more => if more.toNat ≠ 255 then ok (n + more.toNat, at_ + 1) else lengthLoop room (at_ + 1) (n + more.toNat)
termination_by room.length - at_
decreasing_by have := (List.getElem?_eq_some_iff.mp _h).1; omega

/-- `length`: the length, and where the block goes on. -/
def readLength (room : Bytes) (at_ first : Nat) : Out (Nat × Nat) := if first = 15 then lengthLoop room at_ first else ok (first, at_)

/-- `while done < n { step(room, from + done, out + done); done += STEP; }`. -/
def stepsLoop (from_ out n : Nat) (done : Nat) (room : Bytes) : Out Bytes :=
  if done < n then do
    let room ← copyWithin room (from_ + done) 16 (out + done)
    stepsLoop from_ out n (done + 16) room
  else ok room
termination_by n - done

/-- `for i in 0..n { room[out + i] = room[from + i]; }`, `k` more from the `i`-th on. -/
def byteLoop (from_ out : Nat) : (k i : Nat) → Bytes → Out Bytes
  | 0, _, room => ok room
  | k + 1, i, room => do
    let room ← copyWithin room (from_ + i) 1 (out + i)
    byteLoop from_ out k (i + 1) room

/-- How the plain bytes get there. -/
def copyPlain (room : Bytes) (from_ n out : Nat) : Out Bytes := if n ≤ 16 ∧ out + 16 ≤ from_ ∧ from_ + 16 ≤ room.length then copyWithin room from_ 16 out else copyWithin room from_ n out

/-- How a match gets there, where the reading is at `at_`. -/
def copyMatch (room : Bytes) (at_ back n out : Nat) : Out Bytes :=
  if back ≥ 16 ∧ out + n + 16 ≤ at_ then stepsLoop (out - back) out n 0 room else
  if back ≥ n then copyWithin room (out - back) n out else
  byteLoop (out - back) out n 0 room

/-- The loop in `unpacked`: each round reads a byte at least, so there are no more of them than the room has bytes. -/
def unpackLoop (to : Nat) : (rounds at_ out : Nat) → Bytes → Out Bytes
  | 0, _, _, _ => panics
  | rounds + 1, at_, out, room => do
    let token ← of room[at_]?
    let (literals, from_) ← readLength room (at_ + 1) (token.toNat >>> 4)
    if from_ + literals > room.length ∨ out + literals > to then no else do
    let room ← copyPlain room from_ literals out
    if from_ + literals = room.length then (if out + literals = to then ok room else no) else do
    let low ← of room[from_ + literals]?
    let high ← of room[from_ + literals + 1]?
    let back := low.toNat + 256 * high.toNat
    let (n, at_) ← readLength room (from_ + literals + 2) (token.toNat &&& 15)
    if back > out + literals ∨ back = 0 ∨ out + literals + (n + 4) > to then no else do
    let room ← copyMatch room at_ back (n + 4) (out + literals)
    unpackLoop to rounds at_ (out + literals + (n + 4)) room

/-- `unpacked`: the last `packed` bytes of the room to its first `to`. -/
def unpacked (room : Bytes) (packed to : Nat) : Out Bytes :=
  if packed > room.length then no else
  if to > room.length then no else
  unpackLoop to (room.length + 1) (room.length - packed) 0 room

/-! ## What's written, byte by byte -/

theorem copyWithin_is {room : Bytes} {from_ n to : Nat} (h1 : from_ + n ≤ room.length) (h2 : to + n ≤ room.length) :
    ∃ r, copyWithin room from_ n to = ok r ∧ r.length = room.length ∧ (∀ i, i < n → r[to + i]? = room[from_ + i]?) ∧ ∀ j, j < to ∨ to + n ≤ j → r[j]? = room[j]? := by
  have lx : ((room.drop from_).take n).length = n := by simp; omega
  refine ⟨_, by unfold copyWithin; rw [cut_of h1]; simp only [ok_then]; rw [set, ite_eq_left (by rw [lx]; exact h2)], by simp; omega, fun i hi => ?_, fun j hj => ?_⟩
  · rw [List.append_assoc, List.getElem?_append_right (by simp; omega), List.getElem?_append_left (by simp; omega)]
    rw [List.getElem?_take_of_lt (by simp; omega), List.getElem?_drop]
    congr 1
    simp only [List.length_take]; omega
  · rw [List.append_assoc]
    rcases hj with hj | hj
    · rw [List.getElem?_append_left (by simp; omega), List.getElem?_take_of_lt hj]
    · rw [List.getElem?_append_right (by simp; omega), List.getElem?_append_right (by simp; omega), List.getElem?_drop]
      congr 1
      simp only [List.length_take, List.length_drop]; omega

theorem copyWithin_calm {room : Bytes} {from_ n to : Nat} (h1 : from_ + n ≤ room.length) (h2 : to + n ≤ room.length) : Calm (copyWithin room from_ n to) := by
  obtain ⟨r, e, -⟩ := copyWithin_is h1 h2
  rw [e]; nofun

/-! ## Whatever the bytes are -/

theorem lengthLoop_ok (room : Bytes) (at_ n : Nat) : Calm (lengthLoop room at_ n) ∧ ∀ v q, lengthLoop room at_ n = ok (v, q) → at_ < q := by
  induction hk : room.length - at_ using Nat.strongRecOn generalizing at_ n with
  | _ k ih =>
    rw [lengthLoop]
    split
    · exact ⟨nofun, nofun⟩
    · next more e =>
      split
      · exact ⟨nofun, fun v q h => by cases h; omega⟩
      · have lt := (List.getElem?_eq_some_iff.mp e).1
        obtain ⟨c, k1⟩ := ih (room.length - (at_ + 1)) (by omega) (at_ + 1) (n + more.toNat) rfl
        exact ⟨c, fun v q h => by have := k1 v q h; omega⟩

theorem readLength_ok (room : Bytes) (at_ first : Nat) : Calm (readLength room at_ first) ∧ ∀ v q, readLength room at_ first = ok (v, q) → at_ ≤ q := by
  unfold readLength
  split
  · obtain ⟨c, k⟩ := lengthLoop_ok room at_ first
    exact ⟨c, fun v q h => Nat.le_of_lt (k v q h)⟩
  · exact ⟨nofun, fun v q h => by cases h; exact Nat.le_refl _⟩

theorem copyPlain_ok {room : Bytes} {from_ n out : Nat} (h1 : from_ + n ≤ room.length) (h2 : out + n ≤ room.length) : ∃ r, copyPlain room from_ n out = ok r ∧ r.length = room.length := by
  unfold copyPlain
  split
  · obtain ⟨r, e, l, -⟩ := copyWithin_is (room := room) (from_ := from_) (n := 16) (to := out) (by omega) (by omega)
    exact ⟨r, e, l⟩
  · obtain ⟨r, e, l, -⟩ := copyWithin_is h1 h2
    exact ⟨r, e, l⟩

theorem stepsLoop_ok {from_ out n done : Nat} {room : Bytes} (h1 : from_ ≤ out) (h2 : out + n + 16 ≤ room.length) : ∃ r, stepsLoop from_ out n done room = ok r ∧ r.length = room.length := by
  induction hk : n - done using Nat.strongRecOn generalizing done room with
  | _ k ih =>
    rw [stepsLoop]
    split
    · obtain ⟨r, e, l, -⟩ := copyWithin_is (room := room) (from_ := from_ + done) (n := 16) (to := out + done) (by omega) (by omega)
      rw [e]
      obtain ⟨r', e', l'⟩ := ih (n - (done + 16)) (by omega) (done := done + 16) (room := r) (by omega) rfl
      exact ⟨r', e', by omega⟩
    · exact ⟨room, rfl, rfl⟩

theorem byteLoop_ok {from_ out k i : Nat} {room : Bytes} (h1 : from_ ≤ out) (h2 : out + i + k ≤ room.length) : ∃ r, byteLoop from_ out k i room = ok r ∧ r.length = room.length := by
  induction k generalizing i room with
  | zero => exact ⟨room, rfl, rfl⟩
  | succ k ih =>
    rw [byteLoop]
    obtain ⟨r, e, l, -⟩ := copyWithin_is (room := room) (from_ := from_ + i) (n := 1) (to := out + i) (by omega) (by omega)
    rw [e]
    obtain ⟨r', e', l'⟩ := ih (i := i + 1) (room := r) (by omega)
    exact ⟨r', e', by omega⟩

theorem copyMatch_ok {room : Bytes} {at_ back n out : Nat} (h1 : back ≤ out) (h2 : out + n ≤ room.length) (h3 : at_ ≤ room.length) : ∃ r, copyMatch room at_ back n out = ok r ∧ r.length = room.length := by
  unfold copyMatch
  split
  · exact stepsLoop_ok (by omega) (by omega)
  · split
    · obtain ⟨r, e, l, -⟩ := copyWithin_is (room := room) (from_ := out - back) (n := n) (to := out) (by omega) h2
      exact ⟨r, e, l⟩
    · exact byteLoop_ok (by omega) (by omega)

theorem lengthLoop_in (room : Bytes) (at_ n : Nat) : ∀ v q, lengthLoop room at_ n = ok (v, q) → q ≤ room.length := by
  induction hk : room.length - at_ using Nat.strongRecOn generalizing at_ n with
  | _ k ih =>
    rw [lengthLoop]
    split
    · nofun
    · next more e =>
      have lt := (List.getElem?_eq_some_iff.mp e).1
      split
      · intro v q h; cases h; omega
      · exact ih (room.length - (at_ + 1)) (by omega) (at_ + 1) (n + more.toNat) rfl

theorem readLength_in (room : Bytes) (at_ first : Nat) (h : at_ ≤ room.length) : ∀ v q, readLength room at_ first = ok (v, q) → q ≤ room.length := by
  unfold readLength
  split
  · exact lengthLoop_in room at_ first
  · intro v q h; cases h; exact h

/-- **Whatever the bytes are, `unpack` never panics:** nothing outside of the room is read or written, and the loop ends. -/
theorem unpackLoop_ok {to rounds at_ out : Nat} {room : Bytes} (ht : to ≤ room.length) (ha : at_ ≤ room.length) (hr : room.length < at_ + rounds) : Calm (unpackLoop to rounds at_ out room) ∧ ∀ r, unpackLoop to rounds at_ out room = ok r → r.length = room.length := by
  induction rounds generalizing at_ out room with
  | zero => omega
  | succ rounds ih =>
    rw [unpackLoop]
    cases h1 : room[at_]? with
    | none => exact ⟨nofun, nofun⟩
    | some token =>
      have lt := (List.getElem?_eq_some_iff.mp h1).1
      simp only [of_some, ok_then]
      obtain ⟨c1, k1⟩ := readLength_ok room (at_ + 1) (token.toNat >>> 4)
      cases h2 : readLength room (at_ + 1) (token.toNat >>> 4) with
      | no => exact ⟨nofun, nofun⟩
      | panics => exact absurd h2 c1
      | ok a =>
        obtain ⟨literals, from_⟩ := a
        have g1 := k1 _ _ h2
        simp only [ok_then]
        split
        · exact ⟨nofun, nofun⟩
        · next c =>
          obtain ⟨r1, e1, l1⟩ := copyPlain_ok (room := room) (from_ := from_) (n := literals) (out := out) (by omega) (by omega)
          rw [e1]
          simp only [ok_then]
          split
          · split
            · exact ⟨nofun, fun r h => by cases h; exact l1⟩
            · exact ⟨nofun, nofun⟩
          · cases h3 : r1[from_ + literals]? with
            | none => exact ⟨nofun, nofun⟩
            | some low =>
              cases h4 : r1[from_ + literals + 1]? with
              | none => exact ⟨nofun, nofun⟩
              | some high =>
                have lt4 := (List.getElem?_eq_some_iff.mp h4).1
                simp only [of_some, ok_then]
                obtain ⟨c5, k5⟩ := readLength_ok r1 (from_ + literals + 2) (token.toNat &&& 15)
                cases h5 : readLength r1 (from_ + literals + 2) (token.toNat &&& 15) with
                | no => exact ⟨nofun, nofun⟩
                | panics => exact absurd h5 c5
                | ok a =>
                  obtain ⟨n, at2⟩ := a
                  have g5 := k5 _ _ h5
                  have g6 := readLength_in r1 _ _ (by omega) _ _ h5
                  simp only [ok_then]
                  split
                  · exact ⟨nofun, nofun⟩
                  · next d =>
                    obtain ⟨r2, e2, l2⟩ := copyMatch_ok (room := r1) (at_ := at2) (back := low.toNat + 256 * high.toNat) (n := n + 4) (out := out + literals) (by omega) (by omega) g6
                    rw [e2]
                    simp only [ok_then]
                    obtain ⟨i1, i2⟩ := ih (at_ := at2) (out := out + literals + (n + 4)) (room := r2) (by omega) (by omega) (by omega)
                    exact ⟨i1, fun r h => by rw [i2 r h]; omega⟩

theorem unpacked_ok (room : Bytes) (packed to : Nat) : Calm (unpacked room packed to) ∧ ∀ r, unpacked room packed to = ok r → r.length = room.length := by
  unfold unpacked
  split
  · exact ⟨nofun, nofun⟩
  · split
    · exact ⟨nofun, nofun⟩
    · exact unpackLoop_ok (by omega) (by omega) (by omega)

/-! ## A block that says something is unpacked to that -/

/-- How many bytes more a length takes. -/
def ext (n : Nat) : Nat := (putLength n).length

theorem length_longBytes (n : Nat) : (longBytes n).length = 1 + n / 255 := by
  induction n using longBytes.induct with
  | case1 n h ih => rw [longBytes, ite_eq_left h, List.length_cons, ih]; omega
  | case2 n h => rw [longBytes, ite_eq_right h, List.length_singleton]; omega

theorem ext_is (n : Nat) : ext n = if n ≥ 15 then 1 + (n - 15) / 255 else 0 := by
  unfold ext putLength
  split
  · exact length_longBytes _
  · rfl

theorem longBytes_read {room : Bytes} {at_ n base : Nat} (st : Stands room at_ (longBytes n)) : lengthLoop room at_ base = ok (base + n, at_ + (longBytes n).length) := by
  induction n using longBytes.induct generalizing at_ base with
  | case1 n h ih =>
    rw [longBytes, ite_eq_left h] at st ⊢
    have full : (UInt8.ofNat 255).toNat = 255 := by rw [ofNat_is]
    generalize UInt8.ofNat 255 = c at st full ⊢
    obtain ⟨st1, st2⟩ := (show Stands room at_ ([c] ++ longBytes (n - 255)) from st).split
    have e : room[at_]? = some c := by simpa using (stands_iff.mp st1).2 0 (by simp)
    rw [lengthLoop]
    split
    · next e' => rw [e] at e'; cases e'
    · next more e' =>
      have e' := Option.some.inj (e.symm.trans e')
      subst e'
      rw [ite_eq_right (by omega), ih (by simpa using st2), full, List.length_cons, show base + 255 + (n - 255) = base + n by omega, show at_ + 1 + (longBytes (n - 255)).length = at_ + ((longBytes (n - 255)).length + 1) by omega]
  | case2 n h =>
    rw [longBytes, ite_eq_right h] at st ⊢
    have e : room[at_]? = some (UInt8.ofNat n) := by simpa using (stands_iff.mp st).2 0 (by simp)
    rw [lengthLoop]
    split
    · next e' => rw [e] at e'; cases e'
    · next more e' =>
      rw [e] at e'; cases e'
      rw [ite_eq_left (by rw [ofNat_is]; omega), ofNat_is, Nat.mod_eq_of_lt (by omega)]; rfl

/-- A length that was written is the one that's read. -/
theorem readLength_put {room : Bytes} {at_ n : Nat} (st : Stands room at_ (putLength n)) : readLength room at_ (min n 15) = ok (n, at_ + ext n) := by
  unfold readLength
  unfold ext
  unfold putLength at st ⊢
  by_cases c : n ≥ 15
  · rw [ite_eq_left c] at st ⊢
    rw [ite_eq_left (by omega), longBytes_read st]
    congr 2; omega
  · rw [ite_eq_right c] at st ⊢
    rw [ite_eq_right (by omega), Nat.min_eq_left (by omega)]; rfl

theorem token_is {a b : Nat} (ha : a < 16) (hb : b < 16) : (UInt8.ofNat (a <<< 4 ||| b)).toNat >>> 4 = a ∧ (UInt8.ofNat (a <<< 4 ||| b)).toNat &&& 15 = b := by
  have key : ∀ a b : Fin 16, (UInt8.ofNat (a.val <<< 4 ||| b.val)).toNat >>> 4 = a.val ∧ (UInt8.ofNat (a.val <<< 4 ||| b.val)).toNat &&& 15 = b.val := by decide
  exact key ⟨a, ha⟩ ⟨b, hb⟩

/-- The room has the first `k` bytes of `b`. -/
def Holds (room b : Bytes) (k : Nat) : Prop := k ≤ b.length ∧ k ≤ room.length ∧ ∀ i, i < k → room[i]? = b[i]?

theorem Holds.whole {room b : Bytes} (h : Holds room b b.length) : room.take b.length = b := by
  apply List.ext_getElem?
  intro i
  by_cases c : i < b.length
  · rw [List.getElem?_take_of_lt c, h.2.2 i c]
  · rw [List.getElem?_eq_none (by simp; omega), List.getElem?_eq_none (by omega)]

/-- What's written before the reading leaves the rest as it is. -/
theorem Stands.kept {r room x : Bytes} {at_ : Nat} (h : Stands room at_ x) (l : r.length = room.length) (same : ∀ j, at_ ≤ j → r[j]? = room[j]?) : Stands r at_ x := by
  obtain ⟨h1, h2⟩ := stands_iff.mp h
  exact stands_iff.mpr ⟨by omega, fun i hi => by rw [same _ (by omega), h2 i hi]⟩

/-- **The plain bytes get to their place,** and nothing of what's still to be read is touched. -/
theorem copyPlain_is {room b : Bytes} {from_ n out : Nat} (h : Holds room b out) (hn : out + n ≤ b.length) (le : out ≤ from_) (st : Stands room from_ ((b.drop out).take n)) :
    ∃ r, copyPlain room from_ n out = ok r ∧ r.length = room.length ∧ Holds r b (out + n) ∧ ∀ j, from_ + n ≤ j → r[j]? = room[j]? := by
  obtain ⟨f1, f2⟩ := stands_iff.mp st
  have lx : ((b.drop out).take n).length = n := by simp; omega
  rw [lx] at f1 f2
  have src : ∀ i, i < n → room[from_ + i]? = b[out + i]? := fun i hi => by rw [f2 i hi, List.getElem?_take_of_lt hi, List.getElem?_drop]
  have both : ∀ m, n ≤ m → from_ + m ≤ room.length → out + m ≤ room.length → (n = m ∨ out + m ≤ from_) → ∃ r, copyWithin room from_ m out = ok r ∧ r.length = room.length ∧ Holds r b (out + n) ∧ ∀ j, from_ + n ≤ j → r[j]? = room[j]? := by
    intro m h1 h2 h3 h4
    obtain ⟨r, e, l, w1, w2⟩ := copyWithin_is (room := room) h2 h3
    refine ⟨r, e, l, ⟨hn, by omega, fun i hi => ?_⟩, fun j hj => w2 j (.inr (by omega))⟩
    by_cases c : i < out
    · rw [w2 i (.inl c), h.2.2 i c]
    · have := w1 (i - out) (by omega)
      rw [show out + (i - out) = i by omega] at this
      rw [this, src _ (by omega)]; congr 1; omega
  unfold copyPlain
  split
  · exact both 16 (by omega) (by omega) (by omega) (.inr (by omega))
  · exact both n (Nat.le_refl _) f1 (by omega) (.inl rfl)

/-- **A match gets to its place,** in whichever way, and nothing of what's still to be read is touched. -/
theorem copyMatch_is {room b : Bytes} {at_ back n out : Nat} (h : Holds room b out) (hn : out + n ≤ b.length) (h1 : 1 ≤ back) (h2 : back ≤ out) (m : ∀ i, i < n → b[out + i]? = b[out - back + i]?) (gap : out + n ≤ at_) (inside : at_ ≤ room.length) :
    ∃ r, copyMatch room at_ back n out = ok r ∧ r.length = room.length ∧ Holds r b (out + n) ∧ ∀ j, at_ ≤ j → r[j]? = room[j]? := by
  -- some bytes more, that come from what's there
  have more : ∀ (r : Bytes) (k done : Nat), r.length = room.length → Holds r b (out + min done n) → done < n → out - back + done + k ≤ out + done ∨ k = 1 → 0 < k → out + done + k ≤ at_ →
      ∃ r', copyWithin r (out - back + done) k (out + done) = ok r' ∧ r'.length = room.length ∧ Holds r' b (out + min (done + k) n) ∧ ∀ j, at_ ≤ j → r'[j]? = r[j]? := by
    intro r k done l hd hlt hk pos fits
    obtain ⟨r', e, l', w1, w2⟩ := copyWithin_is (room := r) (from_ := out - back + done) (n := k) (to := out + done) (by omega) (by omega)
    refine ⟨r', e, by omega, ⟨by omega, by omega, fun i hi => ?_⟩, fun j hj => w2 j (.inr (by omega))⟩
    by_cases c : i < out + done
    · rw [w2 i (.inl c), hd.2.2 i (by omega)]
    · have := w1 (i - (out + done)) (by omega)
      rw [show out + done + (i - (out + done)) = i by omega] at this
      rw [this, hd.2.2 _ (by omega)]
      have := m (i - out) (by omega)
      rw [show out + (i - out) = i by omega] at this
      rw [this]; congr 1; omega
  have start : Holds room b (out + min 0 n) := by rw [Nat.zero_min, Nat.add_zero]; exact h
  unfold copyMatch
  split
  · next c =>
    have loop : ∀ (k done : Nat) (r : Bytes), n - done ≤ k → r.length = room.length → Holds r b (out + min done n) → (∀ j, at_ ≤ j → r[j]? = room[j]?) →
        ∃ r', stepsLoop (out - back) out n done r = ok r' ∧ r'.length = room.length ∧ Holds r' b (out + n) ∧ ∀ j, at_ ≤ j → r'[j]? = room[j]? := by
      intro k
      induction k with
      | zero =>
        intro done r hk l hd same
        rw [stepsLoop, ite_eq_right (by omega)]
        rw [Nat.min_eq_right (by omega)] at hd
        exact ⟨r, rfl, l, hd, same⟩
      | succ k ih =>
        intro done r hk l hd same
        rw [stepsLoop]
        split
        · next lt =>
          obtain ⟨r', e, l', hd', same'⟩ := more r 16 done l hd lt (by omega) (by decide) (by omega)
          rw [e]
          exact ih (done + 16) r' (by omega) l' hd' fun j hj => by rw [same' j hj, same j hj]
        · rw [Nat.min_eq_right (by omega)] at hd
          exact ⟨r, rfl, l, hd, same⟩
    exact loop n 0 room (by omega) rfl start fun _ _ => rfl
  · split
    · next c =>
      by_cases z : n = 0
      · subst z
        obtain ⟨r, e, l, w1, w2⟩ := copyWithin_is (room := room) (from_ := out - back) (n := 0) (to := out) (by omega) (by omega)
        exact ⟨r, e, l, ⟨by omega, by omega, fun i hi => by rw [w2 i (by omega), h.2.2 i (by omega)]⟩, fun j hj => w2 j (by omega)⟩
      · obtain ⟨r', e, l', hd', same'⟩ := more room n 0 rfl start (by omega) (by omega) (by omega) (by omega)
        rw [Nat.zero_add, Nat.min_self] at hd'
        exact ⟨r', e, l', hd', same'⟩
    · have loop : ∀ (k i : Nat) (r : Bytes), i + k = n → r.length = room.length → Holds r b (out + min i n) → (∀ j, at_ ≤ j → r[j]? = room[j]?) →
          ∃ r', byteLoop (out - back) out k i r = ok r' ∧ r'.length = room.length ∧ Holds r' b (out + n) ∧ ∀ j, at_ ≤ j → r'[j]? = room[j]? := by
        intro k
        induction k with
        | zero =>
          intro i r hk l hd same
          rw [Nat.min_eq_right (by omega)] at hd
          exact ⟨r, rfl, l, hd, same⟩
        | succ k ih =>
          intro i r hk l hd same
          rw [byteLoop]
          obtain ⟨r', e, l', hd', same'⟩ := more r 1 i l hd (by omega) (.inr rfl) (by decide) (by omega)
          rw [e]
          exact ih (i + 1) r' (by omega) l' hd' fun j hj => by rw [same' j hj, same j hj]
      exact loop n 0 room (by omega) rfl start fun _ _ => rfl

theorem length_putSeq (plain : Bytes) (m : Option (Nat × Nat)) : (putSeq plain m).length = 1 + ext plain.length + plain.length + match m with | some m => 2 + ext (m.2 - 4) | none => 0 := by
  cases m <;> simp only [putSeq, ext, List.length_cons, List.length_append, length_bytes, List.length_nil] <;> omega

/-- **What's left of a block is hardly longer than what it still says:** by no more than a 256th of it, and two bytes. -/
theorem block_short {b : Bytes} {from_ : Nat} {l : List Seq} {last : Bytes} (h : Told b from_ l last) : (block l last).length ≤ b.length - from_ + (block l last).length / 256 + 2 := by
  induction l generalizing from_ with
  | nil =>
    obtain ⟨h1, h2⟩ := h
    have ll : last.length = b.length - from_ := by rw [h2]; simp
    simp only [block, List.map_nil, List.flatten_nil, List.nil_append, length_putSeq, ext_is]
    split <;> omega
  | cons s l ih =>
    obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := h
    have := ih h8
    have e : (block (s :: l) last).length = (putSeq s.plain (some (s.back, s.n))).length + (block l last).length := by simp [block]
    have c : (putSeq s.plain (some (s.back, s.n))).length ≤ s.plain.length + s.n + (putSeq s.plain (some (s.back, s.n))).length / 256 := by
      simp only [length_putSeq, ext_is]
      split <;> split <;> omega
    rw [e]
    generalize (putSeq s.plain (some (s.back, s.n))).length = x at *
    generalize (block l last).length = y at *
    omega

/-- **What's read of a block that says `b`, is `b`:** the packed bytes lie at the end of the room, and the writing never comes up to what's still to be read. -/
theorem unpackLoop_is {b room : Bytes} {rounds at_ from_ : Nat} {l : List Seq} {last : Bytes} (h : Told b from_ l last) (done : Holds room b from_) (rest : Stands room at_ (block l last)) (ends : at_ + (block l last).length = room.length)
    (big : b.length + (block l last).length / 256 + 32 ≤ room.length) (hr : l.length < rounds) : ∃ r, unpackLoop b.length rounds at_ from_ room = ok r ∧ r.length = room.length ∧ Holds r b b.length := by
  induction l generalizing rounds at_ from_ room with
  | nil =>
    cases rounds with
    | zero => omega
    | succ rounds =>
      have short := block_short h
      obtain ⟨h1, h2⟩ := h
      have ll : last.length = b.length - from_ := by rw [h2]; simp
      simp only [block, List.map_nil, List.flatten_nil, List.nil_append] at rest ends big short
      have len := length_putSeq last none
      simp only [putSeq, Nat.add_zero] at rest len
      obtain ⟨st1, st2⟩ := (show Stands room at_ ([UInt8.ofNat (min last.length 15 <<< 4 ||| min 0 15)] ++ (putLength last.length ++ last ++ [])) from rest).split
      rw [List.append_nil] at st2
      obtain ⟨st2, st3⟩ := st2.split
      have e : room[at_]? = some (UInt8.ofNat (min last.length 15 <<< 4 ||| min 0 15)) := by simpa using (stands_iff.mp st1).2 0 (by simp)
      obtain ⟨t1, -⟩ := token_is (a := min last.length 15) (b := min 0 15) (by omega) (by omega)
      rw [unpackLoop, e]
      simp only [of_some, ok_then, t1]
      rw [readLength_put (by simpa using st2)]
      simp only [ok_then]
      have lp : (putSeq last none).length = 1 + ext last.length + last.length := by have := length_putSeq last none; simpa using this
      rw [ite_eq_right (by omega)]
      obtain ⟨r, e1, l1, hd, -⟩ := copyPlain_is (room := room) (b := b) (from_ := at_ + 1 + ext last.length) (n := last.length) (out := from_) done (by omega) (by omega) (by
        have : (b.drop from_).take last.length = last := by rw [← h2, List.take_length]
        rw [this]
        have := st3
        simp only [List.length_singleton] at this
        exact this)
      rw [e1]
      simp only [ok_then]
      rw [ite_eq_left (by omega), ite_eq_left (by omega)]
      exact ⟨r, rfl, l1, by rwa [show from_ + last.length = b.length by omega] at hd⟩
  | cons s l ih =>
    cases rounds with
    | zero => omega
    | succ rounds =>
      have short := block_short h
      obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := h
      have e0 : block (s :: l) last = putSeq s.plain (some (s.back, s.n)) ++ block l last := by simp [block, List.append_assoc]
      rw [e0] at rest ends big short
      have lp := length_putSeq s.plain (some (s.back, s.n))
      simp only at lp
      obtain ⟨sq, stRest⟩ := rest.split
      simp only [List.length_append] at ends big short
      simp only [putSeq] at sq
      obtain ⟨st1, st2⟩ := (show Stands room at_ ([UInt8.ofNat (min s.plain.length 15 <<< 4 ||| min (s.n - 4) 15)] ++ (putLength s.plain.length ++ s.plain ++ (bytes 2 s.back ++ putLength (s.n - 4)))) from sq).split
      simp only [List.length_singleton] at st2
      obtain ⟨st2, st4⟩ := st2.split
      obtain ⟨st2, st3⟩ := st2.split
      obtain ⟨st4, st5⟩ := st4.split
      simp only [List.length_append, length_bytes] at st4 st5
      have e : room[at_]? = some (UInt8.ofNat (min s.plain.length 15 <<< 4 ||| min (s.n - 4) 15)) := by simpa using (stands_iff.mp st1).2 0 (by simp)
      obtain ⟨t1, t2⟩ := token_is (a := min s.plain.length 15) (b := min (s.n - 4) 15) (by omega) (by omega)
      have short2 := block_short h8
      -- (between the reading and the writing there are thirty bytes at least, before the sequence and behind it)
      generalize hx : (putSeq s.plain (some (s.back, s.n))).length = x at *
      generalize hy : (block l last).length = y at *
      rw [unpackLoop, e]
      simp only [of_some, ok_then, t1, t2]
      rw [readLength_put st2]
      simp only [ok_then]
      rw [ite_eq_right (by omega)]
      obtain ⟨r1, e1, l1, hd1, same1⟩ := copyPlain_is (room := room) (b := b) (from_ := at_ + 1 + ext s.plain.length) (n := s.plain.length) (out := from_) done (by omega) (by omega) (by rw [← h1]; exact st3)
      rw [e1]
      simp only [ok_then]
      rw [ite_eq_right (by omega)]
      have place : at_ + 1 + (ext s.plain.length + s.plain.length) = at_ + 1 + ext s.plain.length + s.plain.length := by omega
      have st4' := st4
      have st5' := st5
      simp only [ext] at place
      rw [show at_ + 1 + ((putLength s.plain.length).length + s.plain.length) = at_ + 1 + ext s.plain.length + s.plain.length by unfold ext; omega] at st4' st5'
      have st4k := st4'.kept l1 same1
      have st5k := st5'.kept l1 fun j hj => same1 j (by omega)
      obtain ⟨-, two⟩ := stands_iff.mp st4k
      have b0 : r1[at_ + 1 + ext s.plain.length + s.plain.length]? = some (UInt8.ofNat s.back) := by have := two 0 (by simp); simpa [bytes] using this
      have b1 : r1[at_ + 1 + ext s.plain.length + s.plain.length + 1]? = some (UInt8.ofNat (s.back / 256)) := by have := two 1 (by simp); simpa [bytes] using this
      rw [b0, b1]
      simp only [of_some, ok_then]
      rw [readLength_put st5k]
      simp only [ok_then]
      have hb : (UInt8.ofNat s.back).toNat + 256 * (UInt8.ofNat (s.back / 256)).toNat = s.back := by rw [ofNat_is, ofNat_is]; omega
      rw [hb, show s.n - 4 + 4 = s.n by omega, ite_eq_right (by omega)]
      obtain ⟨r2, e2, l2, hd2, same2⟩ := copyMatch_is (room := r1) (b := b) (at_ := at_ + 1 + ext s.plain.length + s.plain.length + 2 + ext (s.n - 4)) (back := s.back) (n := s.n) (out := from_ + s.plain.length) hd1 h6 h2 h4 h7 (by omega) (by omega)
      rw [e2]
      simp only [ok_then]
      have rest2 : Stands r2 (at_ + x) (block l last) := (stRest.kept l1 fun j hj => same1 j (by omega)).kept l2 fun j hj => same2 j (by omega)
      obtain ⟨r3, e3, l3, hd3⟩ := ih (rounds := rounds) (at_ := at_ + x) (from_ := from_ + s.plain.length + s.n) (room := r2) h8 hd2 rest2 (by omega) (by omega) (by simp only [List.length_cons] at hr; omega)
      rw [show at_ + 1 + ext s.plain.length + s.plain.length + 2 + ext (s.n - 4) = at_ + x by omega]
      exact ⟨r3, e3, by omega, hd3⟩

/-- **A block that says `b` is unpacked to `b`** in the room that `margin` says, with the packed bytes at its end, whatever else is in it. -/
theorem unpacked_is {b junk : Bytes} {l : List Seq} {last : Bytes} (h : Told b 0 l last) (hj : junk.length + (block l last).length = b.length + margin (block l last).length) :
    ∃ r, unpacked (junk ++ block l last) (block l last).length b.length = ok r ∧ r.length = (junk ++ block l last).length ∧ r.take b.length = b := by
  unfold margin at hj
  rw [Nat.shiftRight_eq_div_pow] at hj
  have len : (junk ++ block l last).length = junk.length + (block l last).length := by simp
  have few : l.length ≤ (block l last).length := by
    clear h hj len
    induction l with
    | nil => simp
    | cons s l ih =>
      have e : (block (s :: l) last).length = (putSeq s.plain (some (s.back, s.n))).length + (block l last).length := by simp [block]
      have := length_putSeq s.plain (some (s.back, s.n))
      simp only [List.length_cons]; omega
  unfold unpacked
  rw [ite_eq_right (by omega), ite_eq_right (by omega), show (junk ++ block l last).length - (block l last).length = junk.length by omega]
  obtain ⟨r, e, lr, hd⟩ := unpackLoop_is (rounds := (junk ++ block l last).length + 1) (at_ := junk.length) (room := junk ++ block l last) h ⟨Nat.zero_le _, Nat.zero_le _, fun i hi => by omega⟩ ⟨junk, [], by simp, rfl⟩ (by omega) (by omega) (by omega)
  exact ⟨r, e, lr, hd.whole⟩

end RowsOfAFile
