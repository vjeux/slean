/-!
# A name in one block: whoever reads it finds the parts that it was made of, and each name has one such block (spec 010 FR127)

`slean_base::names::Name` is a block of bytes: Lean's hash of the name, how many bytes a number has behind it, how many parts there are, of each part how long it is and of which kind, and
then the parts' own bytes. A part is read where the numbers before it say that it is, from either end, and two names are one where their blocks are the same, byte by byte.

What has to hold, for every list of parts (`Raw`: a kind, one of four, and bytes, any number of them):

* `read_from_the_front`, `read_from_the_back`: what's read first from either end is the first part, or the last, and what's left is as if the block had been made without it.
* `a_block_says_its_parts`: so whoever reads a block to its end gets the parts that it was made of.
* `one_block_for_one_name`: two names with the hashes that their parts make have the same block exactly where they have the same parts.
* `a_block_is_its_hash_and_its_parts`: and whatever hash each has, as an object of Lean's can hold another one, they have the same block exactly where both are the same. That's when Lean takes the two
  objects for one name.
* `holding_another`: a name that's made of another one's block, with another hash, has the block of its parts with that hash.
* `with_one_more`, `without_the_last`: a name that's made of another one's block, with a part behind it or without its last one, has the block that its parts make.
* `a_number_goes_back`: a part that's a number is read as that number. Its bytes are as few as it needs, so it has one form.
* A control: with one byte for a number where the largest one needs two, a text of 64 bytes would look like one of none (`Controls.too_narrow_is_wrong`).

Not here: that a text's bytes are a text (the code asks once more as it reads them), and that no part has 2^62 bytes or more.

| here | in the code | as read |
|---|---|---|
| `Raw.head` | `engines/slean-base/src/names.rs` `Raw::head` | `33817c55` |
| `numberBytes`: a number's bytes | `engines/slean-base/src/names.rs` `Raw::of` | `9a5139ac` |
| `number` | `engines/slean-base/src/names.rs` `number` | `70782ed4` |
| `long` | `engines/slean-base/src/names.rs` `long` | `807d5e94` |
| `next` | `engines/slean-base/src/names.rs` `Raws::next` | `a043f95a` |
| `nextBack` | `engines/slean-base/src/names.rs` `Raws::next_back` | `6d9b4aaa` |
| `headsOf` | `engines/slean-base/src/names.rs` `Raws::heads` | `464e020f` |
| `raws` | `engines/slean-base/src/names.rs` `Name::raws` | `140641c9` |
| `ofRaws` | `engines/slean-base/src/names.rs` `Name::of_raws` | `230d74ae` |
| `with_one_more` | `engines/slean-base/src/names.rs` `Name::with` | `49334490` |
| `holding_another` | `engines/slean-base/src/names.rs` `Name::holding` | `ce5cb528` |
| `without_the_last` | `engines/slean-base/src/names.rs` `Name::prefix` | `fbc91c29` |
| `block`, of parts that somebody else has | `engines/slean-base/src/names.rs` `Name::from_iter` | `df8338ee` |
-/

namespace NameInOneBlock

/-- The lowest `wide` bytes of `n`, the lowest one first (`to_le_bytes()[..wide]`). -/
def le : Nat → Nat → List UInt8
  | 0, _ => []
  | wide + 1, n => UInt8.ofNat n :: le wide (n / 256)

/-- The number whose lowest byte is the first one. -/
def number : List UInt8 → Nat
  | [] => 0
  | byte :: bytes => byte.toNat + 256 * number bytes

theorem le_length (wide n : Nat) : (le wide n).length = wide := by
  induction wide generalizing n with
  | zero => rfl
  | succ wide ih => simp [le, ih]

theorem number_le (wide n : Nat) (h : n < 256 ^ wide) : number (le wide n) = n := by
  induction wide generalizing n with
  | zero =>
    have : n = 0 := by simpa using h
    simp [le, number, this]
  | succ wide ih =>
    have small : n / 256 < 256 ^ wide := by
      rw [Nat.div_lt_iff_lt_mul (by decide)]
      rwa [Nat.pow_succ] at h
    have low : (UInt8.ofNat n).toNat = n % 256 := by simp
    simp only [le, number, ih _ small, low]
    omega

/-- How many bits `n` has: 64 less its leading zeros, for a `u64`. -/
def bits (n : Nat) : Nat := if n = 0 then 0 else n.log2 + 1

/-- How many bytes `n` has without the zeros in front. -/
def long (n : Nat) : Nat := (bits n + 7) / 8

theorem lt_long (n : Nat) : n < 256 ^ long n := by
  have below : n < 2 ^ bits n := by
    unfold bits
    split
    · simp [*]
    · exact Nat.lt_log2_self
  have e : 256 ^ long n = 2 ^ (8 * long n) := by rw [Nat.pow_mul]
  rw [e]
  refine Nat.lt_of_lt_of_le below (Nat.pow_le_pow_right (by decide) ?_)
  unfold long
  omega

theorem long_pos (n : Nat) (h : 0 < n) : 0 < long n := by
  unfold long bits
  rw [ite_eq_right (by omega)]
  omega

/-- Of a `u64` it's 8 at the most. -/
theorem long_fits (n : Nat) (h : n < 2 ^ 64) : long n ≤ 8 := by
  unfold long bits
  split
  · omega
  · have : n.log2 < 64 := (Nat.log2_lt (by assumption)).2 h
    omega

/-- A part as a block has it: a text, a number, a number from 2^64 on or below zero, or bytes that are no text. -/
structure Raw where
  kind : Fin 4
  bytes : List UInt8
deriving DecidableEq

/-- How long it is, and in the last two bits its kind (`len << 2 | kind`: [`head_in_bits`]). -/
def Raw.head (r : Raw) : Nat := r.bytes.length * 4 + r.kind.val

theorem head_in_bits (r : Raw) : r.head = r.bytes.length <<< 2 ||| r.kind.val := by
  rw [← Nat.shiftLeft_add_eq_or_of_lt (by simp), Nat.shiftLeft_eq]
  rfl

theorem head_length (r : Raw) : r.head / 4 = r.bytes.length := by
  have := r.kind.isLt
  unfold Raw.head
  omega

theorem head_kind (r : Raw) : Fin.ofNat 4 r.head = r.kind := by
  have := r.kind.isLt
  apply Fin.ext
  show r.head % 4 = r.kind.val
  unfold Raw.head
  omega

/-- What a reader has of a block: how many bytes each head has, the heads, and the parts' bytes. -/
structure Raws where
  wide : Nat
  heads : List UInt8
  bytes : List UInt8

/-- That of these parts. -/
def of (wide : Nat) (parts : List Raw) : Raws :=
  ⟨wide, parts.flatMap fun r => le wide r.head, parts.flatMap Raw.bytes⟩

/-- Reads the first part that's left. -/
def next (r : Raws) : Option (Raw × Raws) :=
  if r.heads.length < r.wide then none
  else
    let head := number (r.heads.take r.wide)
    some (⟨Fin.ofNat 4 head, r.bytes.take (head / 4)⟩,
      ⟨r.wide, r.heads.drop r.wide, r.bytes.drop (head / 4)⟩)

/-- Reads the last one. -/
def nextBack (r : Raws) : Option (Raw × Raws) :=
  if r.heads.length < r.wide then none
  else
    let at_ := r.heads.length - r.wide
    let head := number (r.heads.drop at_)
    let from_ := r.bytes.length - head / 4
    some (⟨Fin.ofNat 4 head, r.bytes.drop from_⟩, ⟨r.wide, r.heads.take at_, r.bytes.take from_⟩)

theorem read_from_the_front (wide : Nat) (r : Raw) (rest : List Raw) (fits : r.head < 256 ^ wide) :
    next (of wide (r :: rest)) = some (r, of wide rest) := by
  have l := le_length wide r.head
  simp only [next, of, List.flatMap_cons, List.length_append, l]
  rw [ite_eq_right (by omega)]
  simp only [List.take_left' l, List.drop_left' l, number_le _ _ fits, head_length, head_kind,
    List.take_left' rfl, List.drop_left' rfl]

theorem read_from_the_back (wide : Nat) (r : Raw) (rest : List Raw) (fits : r.head < 256 ^ wide) :
    nextBack (of wide (rest ++ [r])) = some (r, of wide rest) := by
  have l := le_length wide r.head
  simp only [nextBack, of, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil,
    List.length_append, l]
  rw [ite_eq_right (by omega)]
  simp only [Nat.add_sub_cancel, List.drop_left' rfl, List.take_left' rfl, number_le _ _ fits,
    head_length, head_kind]

theorem nothing_left (wide : Nat) (pos : 0 < wide) :
    next (of wide []) = none ∧ nextBack (of wide []) = none := by
  simp [next, nextBack, of, pos]

/-- All heads of a reader, as numbers (`chunks_exact(wide).map(number)`). -/
def headsOf (wide : Nat) (heads : List UInt8) : List Nat :=
  if _h : wide = 0 ∨ heads.length < wide then []
  else number (heads.take wide) :: headsOf wide (heads.drop wide)
termination_by heads.length
decreasing_by simp only [List.length_drop]; omega

theorem heads_of (wide : Nat) (pos : 0 < wide) (parts : List Raw) (fits : ∀ r ∈ parts, r.head < 256 ^ wide) :
    headsOf wide (of wide parts).heads = parts.map Raw.head := by
  induction parts with
  | nil =>
    rw [headsOf]
    simp [of, pos]
  | cons r rest ih =>
    have l := le_length wide r.head
    have its := ih fun r h => fits r (List.mem_cons_of_mem _ h)
    rw [headsOf]
    simp only [of, List.flatMap_cons, List.length_append, l] at its ⊢
    rw [dite_eq_right (by omega), List.take_left' l, List.drop_left' l, its, number_le _ _ (fits r List.mem_cons_self)]
    rfl

/-- So many parts are left of a reader. -/
theorem parts_left (wide : Nat) (pos : 0 < wide) (parts : List Raw) :
    (of wide parts).heads.length / wide = parts.length := by
  have : (of wide parts).heads.length = parts.length * wide := by
    induction parts with
    | nil => simp [of]
    | cons r rest ih =>
      simp only [of, List.flatMap_cons, List.length_append, le_length, List.length_cons] at ih ⊢
      rw [ih, Nat.succ_mul]
      omega
  rw [this, Nat.mul_div_cancel _ pos]

/-- The bits of all numbers that a block has: so many parts, with these heads. -/
def all (heads : List Nat) : Nat := heads.foldl (· ||| ·) heads.length

theorem le_foldl_or (heads : List Nat) (a : Nat) : a ≤ heads.foldl (· ||| ·) a := by
  induction heads generalizing a with
  | nil => exact Nat.le_refl _
  | cons h rest ih => exact Nat.le_trans Nat.left_le_or (ih _)

theorem mem_le_foldl_or (heads : List Nat) (a : Nat) (h : Nat) (mem : h ∈ heads) : h ≤ heads.foldl (· ||| ·) a := by
  induction heads generalizing a with
  | nil => cases mem
  | cons h' rest ih =>
    cases mem with
    | head => exact Nat.le_trans Nat.right_le_or (le_foldl_or _ _)
    | tail _ mem => exact ih _ mem

/-- How many bytes each of them has. -/
def wide (parts : List Raw) : Nat := long (all (parts.map Raw.head))

theorem head_fits (parts : List Raw) (r : Raw) (mem : r ∈ parts) : r.head < 256 ^ wide parts :=
  Nat.lt_of_le_of_lt (mem_le_foldl_or _ _ _ (List.mem_map_of_mem mem)) (lt_long _)

theorem count_fits (parts : List Raw) : parts.length < 256 ^ wide parts := by
  have := le_foldl_or (parts.map Raw.head) (parts.map Raw.head).length
  exact Nat.lt_of_le_of_lt (by simpa [all] using this) (lt_long _)

theorem wide_pos (parts : List Raw) (some_ : parts ≠ []) : 0 < wide parts := by
  apply long_pos
  have := le_foldl_or (parts.map Raw.head) (parts.map Raw.head).length
  have : 0 < parts.length := List.length_pos_iff.2 some_
  simp only [all, List.length_map] at *
  omega

/-- The block with this hash and of these parts, one at least. -/
def block (hash : Nat) (parts : List Raw) : List UInt8 :=
  le 8 hash ++ UInt8.ofNat (wide parts) :: (le (wide parts) parts.length ++ ((of (wide parts) parts).heads ++ (of (wide parts) parts).bytes))

/-- What a reader has of a block. -/
def raws (block : List UInt8) : Raws :=
  let wide := (block.getD 8 0).toNat
  let rest := block.drop 9
  let count := number (rest.take wide)
  ⟨wide, (rest.drop wide).take (count * wide), (rest.drop wide).drop (count * wide)⟩

theorem heads_length (wide : Nat) (parts : List Raw) : (of wide parts).heads.length = parts.length * wide := by
  induction parts with
  | nil => simp [of]
  | cons r rest ih =>
    simp only [of, List.flatMap_cons, List.length_append, le_length, List.length_cons] at ih ⊢
    rw [ih, Nat.succ_mul]
    omega

theorem raws_of_a_block (hash : Nat) (parts : List Raw) (small : wide parts < 256) :
    raws (block hash parts) = of (wide parts) parts := by
  have l8 := le_length 8 hash
  have w : ((block hash parts).getD 8 0).toNat = wide parts := by
    have : (block hash parts).getD 8 0 = UInt8.ofNat (wide parts) := by
      simp [block, List.getD_eq_getElem?_getD, l8]
    rw [this]
    simp [Nat.mod_eq_of_lt small]
  have rest : (block hash parts).drop 9 =
      le (wide parts) parts.length ++ ((of (wide parts) parts).heads ++ (of (wide parts) parts).bytes) := by
    unfold block
    rw [show (9 : Nat) = (le 8 hash).length + 1 by omega, ← List.drop_drop, List.drop_left' rfl]
    rfl
  have lc := le_length (wide parts) parts.length
  have lh := heads_length (wide parts) parts
  simp only [raws, w, rest, List.take_left' lc, List.drop_left' lc, number_le _ _ (count_fits parts),
    List.take_left' lh, List.drop_left' lh]
  rfl

/-- Reads to the end, `steps` parts at the most. -/
def readAll : Nat → Raws → List Raw
  | 0, _ => []
  | steps + 1, r =>
    match next r with
    | none => []
    | some (part, rest) => part :: readAll steps rest

theorem readAll_of (wide : Nat) (parts : List Raw) (fits : ∀ r ∈ parts, r.head < 256 ^ wide) :
    readAll parts.length (of wide parts) = parts := by
  induction parts with
  | nil => rfl
  | cons r rest ih =>
    simp only [List.length_cons, readAll, read_from_the_front _ _ _ (fits r List.mem_cons_self)]
    rw [ih fun r h => fits r (List.mem_cons_of_mem _ h)]

/-- Whoever reads a block to its end gets the parts that it was made of. -/
theorem a_block_says_its_parts (hash : Nat) (parts : List Raw) (small : wide parts < 256) :
    readAll parts.length (raws (block hash parts)) = parts := by
  rw [raws_of_a_block hash parts small]
  exact readAll_of _ _ (head_fits parts)

/-- Lean's hash of a name: of its parts one after the other, `mix` being how one comes to those before it, and `none_` that of the name without a part. -/
def hashOf (mix : Nat → Raw → Nat) (none_ : Nat) (parts : List Raw) : Nat := parts.foldl mix none_

/-- The hash that a block has: its first eight bytes. -/
theorem hash_of_a_block (hash : Nat) (parts : List Raw) (small : hash < 2 ^ 64) : number ((block hash parts).take 8) = hash := by
  rw [block, List.take_left' (le_length 8 hash)]
  exact number_le 8 hash small

/-- Two names have the same block exactly where they have the same hash and the same parts. -/
theorem a_block_is_its_hash_and_its_parts (ha hb : Nat) (a b : List Raw) (somea : a ≠ []) (someb : b ≠ [])
    (smalla : wide a < 256) (smallb : wide b < 256) (wordsa : ha < 2 ^ 64) (wordsb : hb < 2 ^ 64) :
    block ha a = block hb b ↔ ha = hb ∧ a = b := by
  refine ⟨fun h => ⟨?_, ?_⟩, fun ⟨e, h⟩ => e ▸ h ▸ rfl⟩
  · rw [← hash_of_a_block ha a wordsa, ← hash_of_a_block hb b wordsb, h]
  have e : of (wide a) a = of (wide b) b := by
    rw [← raws_of_a_block _ a smalla, ← raws_of_a_block _ b smallb, h]
  have w : wide a = wide b := congrArg Raws.wide e
  have n : a.length = b.length := by
    rw [← parts_left (wide a) (wide_pos a somea) a, e, w, parts_left (wide b) (wide_pos b someb) b]
  rw [← readAll_of (wide a) a (head_fits a), e, n, readAll_of (wide b) b (head_fits b)]

/-- Two names that have the hashes of their parts have the same block exactly where they have the same parts. -/
theorem one_block_for_one_name (mix : Nat → Raw → Nat) (none_ : Nat) (a b : List Raw) (somea : a ≠ []) (someb : b ≠ [])
    (smalla : wide a < 256) (smallb : wide b < 256) (wordsa : hashOf mix none_ a < 2 ^ 64) (wordsb : hashOf mix none_ b < 2 ^ 64) :
    block (hashOf mix none_ a) a = block (hashOf mix none_ b) b ↔ a = b := by
  rw [a_block_is_its_hash_and_its_parts _ _ a b somea someb smalla smallb wordsa wordsb]
  exact ⟨fun h => h.2, fun h => ⟨h ▸ rfl, h⟩⟩

/-- The block with this hash of what a reader has, and of one part behind that. -/
def ofRaws (hash : Nat) (its : Raws) (last : Option Raw) : List UInt8 :=
  let heads := headsOf its.wide its.heads ++ (last.map Raw.head).toList
  let n := its.heads.length / its.wide + last.toList.length
  let wide := long (heads.foldl (· ||| ·) n)
  le 8 hash ++ UInt8.ofNat wide :: (le wide n ++ (heads.flatMap (le wide) ++ (its.bytes ++ (last.map Raw.bytes).getD [])))

theorem ofRaws_is (hash old : Nat) (pos : 0 < old) (parts : List Raw) (last : Option Raw) (fits : ∀ r ∈ parts, r.head < 256 ^ old) :
    ofRaws hash (of old parts) last = block hash (parts ++ last.toList) := by
  have h := heads_of old pos parts fits
  have n := parts_left old pos parts
  have all_ : headsOf old (of old parts).heads ++ (last.map Raw.head).toList = (parts ++ last.toList).map Raw.head := by
    rw [h]
    cases last <;> simp
  have count : (of old parts).heads.length / old + last.toList.length = (parts ++ last.toList).length := by
    rw [n, List.length_append]
  have bytes : (of old parts).bytes ++ (last.map Raw.bytes).getD [] = (parts ++ last.toList).flatMap Raw.bytes := by
    cases last <;> simp [of]
  show le 8 hash ++ _ :: _ = _
  simp only [show (of old parts).wide = old from rfl, all_, count, bytes]
  simp only [block, wide, all, of, List.length_map, List.flatMap_map]

/-- A name with one more part. -/
theorem with_one_more (mix : Nat → Raw → Nat) (none_ : Nat) (parts : List Raw) (r : Raw) (some_ : parts ≠ []) (small : wide parts < 256) :
    ofRaws (mix (hashOf mix none_ parts) r) (raws (block (hashOf mix none_ parts) parts)) (some r) =
      block (hashOf mix none_ (parts ++ [r])) (parts ++ [r]) := by
  rw [raws_of_a_block _ _ small, ofRaws_is _ _ (wide_pos parts some_) _ _ (head_fits parts)]
  simp [hashOf]

/-- A name made of another one's block, with the hash `other`. -/
theorem holding_another (hash other : Nat) (parts : List Raw) (some_ : parts ≠ []) (small : wide parts < 256) :
    ofRaws other (raws (block hash parts)) none = block other parts := by
  rw [raws_of_a_block _ _ small, ofRaws_is _ _ (wide_pos parts some_) _ _ (head_fits parts)]
  simp

/-- The name without a part, which has no block, with one (`its` are no bytes, however wide). -/
theorem with_the_first (mix : Nat → Raw → Nat) (none_ : Nat) (old : Nat) (pos : 0 < old) (r : Raw) :
    ofRaws (mix none_ r) ⟨old, [], []⟩ (some r) = block (hashOf mix none_ [r]) [r] :=
  ofRaws_is _ old pos [] (some r) (by simp)

/-- A name without its last part, if that isn't its only one: its hash is worked out of what's left. -/
theorem without_the_last (mix : Nat → Raw → Nat) (none_ : Nat) (parts : List Raw) (r : Raw) (hash : Nat)
    (small : wide (parts ++ [r]) < 256) :
    ∃ rest, nextBack (raws (block hash (parts ++ [r]))) = some (r, rest) ∧ readAll parts.length rest = parts ∧
      ofRaws (hashOf mix none_ parts) rest none = block (hashOf mix none_ parts) parts := by
  have fits := head_fits (parts ++ [r])
  have mine : ∀ x ∈ parts, x.head < 256 ^ wide (parts ++ [r]) := fun x h => fits x (List.mem_append_left _ h)
  refine ⟨of (wide (parts ++ [r])) parts, ?_, readAll_of _ _ mine, ?_⟩
  · rw [raws_of_a_block _ _ small]
    exact read_from_the_back _ _ _ (fits r (by simp))
  · rw [ofRaws_is _ _ (wide_pos _ (by simp)) _ _ mine]
    simp

/-- A name made of parts that somebody else has: their heads are written eight bytes wide first. -/
theorem of_others_parts (mix : Nat → Raw → Nat) (none_ : Nat) (parts : List Raw) (fits : ∀ r ∈ parts, r.head < 256 ^ 8) :
    ofRaws (hashOf mix none_ parts) (of 8 parts) none = block (hashOf mix none_ parts) parts := by
  rw [ofRaws_is _ 8 (by decide) _ _ fits]
  simp

/-- A number's bytes: as few as it needs (`&to_le_bytes()[..long]`). -/
def numberBytes (n : Nat) : List UInt8 := (le 8 n).take (long n)

theorem take_le (k wide n : Nat) (h : k ≤ wide) : (le wide n).take k = le k n := by
  induction k generalizing wide n with
  | zero => rfl
  | succ k ih =>
    cases wide with
    | zero => omega
    | succ wide =>
      rw [le, List.take_succ_cons, ih wide _ (by omega)]
      rfl

theorem a_number_goes_back (n : Nat) (h : n < 2 ^ 64) : number (numberBytes n) = n := by
  rw [numberBytes, take_le _ _ _ (long_fits n h)]
  exact number_le _ _ (lt_long n)

/-- No block needs more than eight bytes for a number, so that this has room in one byte. -/
theorem wide_fits (parts : List Raw) (count : parts.length < 2 ^ 64) (heads : ∀ r ∈ parts, r.head < 2 ^ 64) : wide parts ≤ 8 := by
  apply long_fits
  have : ∀ (l : List Nat) (a : Nat), a < 2 ^ 64 → (∀ h ∈ l, h < 2 ^ 64) → l.foldl (· ||| ·) a < 2 ^ 64 := by
    intro l
    induction l with
    | nil => intro a ha _; exact ha
    | cons h rest ih =>
      intro a ha hs
      exact ih _ (Nat.or_lt_two_pow ha (hs h List.mem_cons_self)) fun x hx => hs x (List.mem_cons_of_mem _ hx)
  refine this _ _ (by simpa using count) fun h mem => ?_
  obtain ⟨r, hr, e⟩ := List.mem_map.1 mem
  exact e ▸ heads r hr

namespace Controls

/-- A text of 64 bytes needs a head of two: with one byte it would say what a name's does whose text is empty. -/
theorem too_narrow_is_wrong :
    (⟨0, List.replicate 64 97⟩ : Raw) ≠ ⟨0, []⟩ ∧ le 1 (⟨0, List.replicate 64 97⟩ : Raw).head = le 1 (⟨0, []⟩ : Raw).head := by
  decide

end Controls

#print axioms read_from_the_front
#print axioms read_from_the_back
#print axioms nothing_left
#print axioms a_block_says_its_parts
#print axioms hash_of_a_block
#print axioms a_block_is_its_hash_and_its_parts
#print axioms one_block_for_one_name
#print axioms holding_another
#print axioms with_one_more
#print axioms with_the_first
#print axioms without_the_last
#print axioms of_others_parts
#print axioms a_number_goes_back
#print axioms wide_fits
#print axioms head_in_bits
#print axioms Controls.too_narrow_is_wrong

end NameInOneBlock
