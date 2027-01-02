/-!
# A large block has its room, and only its own pages are told of (spec 010 FR38, FR125)

The C library is asked for more than a block needs, so that few sizes come to its arenas, and so that a block with pages of its own is made of whole huge pages. And the system is told of the pages of a large
block, before it's freed and once one has come: what lies on pages that macOS was told are free may be gone at any moment.

What has to hold, for every size, every threshold and every size of a page:

* `asked_is_enough`: the C library is never asked for less than what's needed.
* `asked_of_an_arena`: from an arena at most an eighth more. `asked_with_pages_of_its_own`: with pages of its own a block is made of whole huge pages, glibc's own words among them, and has less than one more
  than it needs.
* `whole_pages_are_its_own`: what the system is told of begins and ends with a page, and has no byte that isn't the block's.
* `needed_whole`, `partly_needed`: on Linux a block lies on huge pages where it needs them whole, and on small ones from there to the end of its last page: of these it needs less than one huge page. (A page at either end can have
  somebody else's bytes. What the system is told there changes no byte.) Their `h` is `large_needs_more_than_one`, and `enough` is `asked_is_enough`.
* Two controls: rounded down a block would lack room (`Controls.rounded_down_is_too_short`), and with the pages that a block only has a part of somebody else's bytes would be told of
  (`Controls.other_pages_are_others`).

Not here: that `madvise` does what its page says, and that nobody uses a block that he frees.

| here | in the code | as read |
|---|---|---|
| `binOf` | `engines/slean-rt-core/src/alloc.rs` `bin_of` | `f68b8c9a` |
| `binSize` | `engines/slean-rt-core/src/alloc.rs` `bin_size` | `eb83a696` |
| `asked` | `engines/slean-rt-core/src/alloc.rs` `asked_of_glibc` | `f7ef4cac` |
| `asked`, with glibc and above 32 KiB, or the size itself | `engines/slean-rt-core/src/alloc.rs` `asked_of_c` | `3ba27975` |
| `from_`, `to_` | `engines/slean-os/src/large_blocks.rs` `whole_pages` | `511686d7` |
| `whole_pages_are_its_own`: macOS is told that they're free | `engines/slean-os/src/large_blocks.rs` `goes` | `cc568e3a` |
| the same: that they're in use; and on Linux `needed_whole` | `engines/slean-os/src/large_blocks.rs` `comes` | `30b73e44` |
| `rest`, `end_` | `engines/slean-os/src/large_blocks.rs` `partly_needed` | `c9a8bda8` |
| the same pages again, before it gets another size | `engines/slean-os/src/large_blocks.rs` `gets_another_size` | `ffdb684f` |
| its `h`, and `large`: a large block is longer than a huge page | `engines/slean-os/src/large_blocks.rs` `is_large` | `7fa8929b` |
-/

namespace LargeBlocks

/-- 2 MiB. -/
def hugePage := 2097152
/-- glibc's own words with a block. -/
def words := 64
/-- One more than the largest `usize`. -/
def top := 18446744073709551616

def binOf (size : Nat) : Nat :=
  if size ≤ 1024 then (size - 1) >>> 3
  else
    let k := (size - 1).log2
    128 + (k - 10) * 8 + (((size - 1) >>> (k - 3)) &&& 7)

def binSize (bin : Nat) : Nat :=
  if bin < 128 then (bin + 1) * 8
  else
    let k := (bin - 128) / 8 + 10
    let j := (bin - 128) % 8
    1 <<< k + (j + 1) * (1 <<< (k - 3))

/-- The next multiple of a huge page from `n` on. -/
def up (n : Nat) : Nat := (n + (hugePage - 1)) / hugePage * hugePage

def asked (size ownPages : Nat) : Nat :=
  if size ≤ ownPages ∨ size ≤ hugePage then binSize (binOf size)
  else if size + words < top ∧ size + words ≤ top - 1 - hugePage then up (size + words) - words
  else size

/-- What a class has room for: between a size of it and an eighth more. -/
theorem class_of_a_size (size : Nat) (h : 1024 < size) :
    size ≤ binSize (binOf size) ∧ binSize (binOf size) - size ≤ size / 8 := by
  have hm : 1024 ≤ size - 1 := by omega
  have hne : size - 1 ≠ 0 := by omega
  let k := (size - 1).log2
  have hk : 10 ≤ k := (Nat.le_log2 hne).2 (by omega)
  have low : 2 ^ k ≤ size - 1 := Nat.log2_self_le hne
  have high : size - 1 < 2 ^ (k + 1) := Nat.lt_log2_self
  -- everything is counted in eighths of the power of two below it
  obtain ⟨u, hu⟩ : ∃ u, u = 2 ^ (k - 3) := ⟨_, rfl⟩
  have hpos : 0 < u := hu ▸ Nat.two_pow_pos _
  have h8 : 2 ^ k = 8 * u := by
    have e : 2 ^ k = 2 ^ ((k - 3) + 3) := congrArg (2 ^ ·) (by omega)
    rw [e, Nat.pow_add, hu, Nat.mul_comm]
  have h16 : 2 ^ (k + 1) = 16 * u := by rw [Nat.pow_succ, h8]; omega
  obtain ⟨q, hq⟩ : ∃ q, q = (size - 1) / u := ⟨_, rfl⟩
  have q8 : 8 ≤ q := by rw [hq, Nat.le_div_iff_mul_le hpos]; omega
  have q16 : q < 16 := by rw [hq, Nat.div_lt_iff_lt_mul hpos]; omega
  have hbin : binOf size = 128 + (k - 10) * 8 + (q - 8) := by
    have low3 : ((size - 1) >>> (k - 3)) &&& 7 = q - 8 := by
      have e : (size - 1) >>> (k - 3) = q := by rw [Nat.shiftRight_eq_div_pow, ← hu, hq]
      have m : q &&& (2 ^ 3 - 1) = q % 2 ^ 3 := Nat.and_two_pow_sub_one_eq_mod q 3
      rw [e]
      exact m.trans (by omega)
    unfold binOf
    rw [ite_eq_right (by omega)]
    exact congrArg (128 + (k - 10) * 8 + ·) low3
  have hsize : binSize (binOf size) = u * (q + 1) := by
    obtain ⟨b, hb⟩ : ∃ b, b = binOf size := ⟨_, rfl⟩
    have hk' : (b - 128) / 8 + 10 = k := by omega
    have hj : (b - 128) % 8 = q - 8 := by omega
    rw [← hb]
    unfold binSize
    rw [ite_eq_right (by omega)]
    show 1 <<< ((b - 128) / 8 + 10) + ((b - 128) % 8 + 1) * (1 <<< ((b - 128) / 8 + 10 - 3)) = _
    rw [hk', hj, Nat.shiftLeft_eq, Nat.shiftLeft_eq, Nat.one_mul, Nat.one_mul, h8, ← hu, Nat.mul_comm 8 u, Nat.mul_comm (q - 8 + 1) u, ← Nat.mul_add]
    exact congrArg (u * ·) (by omega)
  have below : u * q ≤ size - 1 := by rw [hq]; exact Nat.mul_div_le _ _
  have above : size - 1 < u * (q + 1) := by rw [hq]; exact Nat.lt_mul_div_succ _ hpos
  have more : u * (q + 1) = u * q + u := Nat.mul_succ _ _
  rw [hsize]
  omega

/-- The C library is asked for as much as is needed at least, whatever that is. -/
theorem asked_is_enough (size ownPages : Nat) (h : 1024 < size) : size ≤ asked size ownPages := by
  unfold asked
  split
  · exact (class_of_a_size size h).1
  · split
    · simp only [up, hugePage, words, top] at *; omega
    · exact Nat.le_refl _

/-- Of an arena for an eighth more at most. -/
theorem asked_of_an_arena (size ownPages : Nat) (h : 1024 < size) (its : size ≤ ownPages ∨ size ≤ hugePage) :
    asked size ownPages - size ≤ size / 8 := by
  rw [asked, ite_eq_left its]
  exact (class_of_a_size size h).2

/-- A block with pages of its own is made of whole huge pages, with glibc's words, and one fewer wouldn't hold it. -/
theorem asked_with_pages_of_its_own (size ownPages : Nat) (its : ownPages < size ∧ hugePage < size)
    (there : size + words + hugePage < top) :
    (asked size ownPages + words) % hugePage = 0 ∧ asked size ownPages < size + hugePage := by
  simp only [hugePage, words, top] at *
  rw [asked, ite_eq_right (by simp only [hugePage]; omega), ite_eq_left (by simp only [hugePage, words, top]; omega)]
  simp only [up, hugePage, words]
  omega

/-- One that's asked for with more than a huge page needs more than one itself. -/
theorem large_needs_more_than_one (size ownPages : Nat) (h : 1024 < size) (large : hugePage < asked size ownPages) : hugePage < size := by
  refine Nat.lt_of_not_le fun small => ?_
  rw [asked, ite_eq_left (Or.inr small)] at large
  obtain ⟨k, hk⟩ : ∃ k, k = (size - 1).log2 := ⟨_, rfl⟩
  obtain ⟨j, hj⟩ : ∃ j, j = ((size - 1) >>> (k - 3)) &&& 7 := ⟨_, rfl⟩
  have below : k < 21 := hk ▸ (Nat.log2_lt (by omega)).2 (by simp only [hugePage] at small; omega)
  have few : j < 8 := by
    have m : ((size - 1) >>> (k - 3)) &&& (2 ^ 3 - 1) = ((size - 1) >>> (k - 3)) % 2 ^ 3 := Nat.and_two_pow_sub_one_eq_mod _ 3
    have : j = ((size - 1) >>> (k - 3)) % 2 ^ 3 := hj.trans m
    omega
  have its : binOf size = 128 + (k - 10) * 8 + j := by
    rw [hj, hk, binOf, ite_eq_right (by omega)]
  have all : ∀ b : Fin 216, binSize b.val ≤ hugePage := by decide +kernel
  exact absurd (all ⟨binOf size, by omega⟩) (Nat.not_le_of_lt large)

/-- No size is more than a `usize` holds. -/
theorem asked_fits (size ownPages : Nat) (its : ownPages < size ∧ hugePage < size) (h : size < top) : asked size ownPages < top := by
  rw [asked, ite_eq_right (by omega)]
  split
  · simp only [up, hugePage, words, top] at *; omega
  · exact h

/-- Where the first whole page in the block at `p` begins (`next_multiple_of`). -/
def from_ (p page : Nat) : Nat := (p + (page - 1)) / page * page

/-- Where the last one ends (`& !(page - 1)`, of a power of two). -/
def to_ (p size page : Nat) : Nat := (p + size) / page * page

/-- What the system is told of begins with a page and ends with one, and all of it is the block's. -/
theorem whole_pages_are_its_own (p size k : Nat) (page : Nat) (hp : page = 2 ^ k) (h : hugePage < size) (small : page ≤ hugePage) :
    p ≤ from_ p page ∧ from_ p page ≤ to_ p size page ∧ to_ p size page ≤ p + size ∧
      page ∣ from_ p page ∧ page ∣ to_ p size page := by
  have pos : 0 < page := hp ▸ Nat.two_pow_pos k
  refine ⟨?_, ?_, Nat.div_mul_le_self _ _, Nat.dvd_mul_left _ _, Nat.dvd_mul_left _ _⟩
  · have := Nat.lt_mul_div_succ (p + (page - 1)) pos
    have e : page * ((p + (page - 1)) / page + 1) = from_ p page + page := by
      rw [Nat.mul_succ, Nat.mul_comm]; rfl
    omega
  · exact Nat.mul_le_mul_right _ (Nat.div_le_div_right (by omega))

/-- Where a block of `size` bytes at `p` needs no huge page whole any more (`& !(HUGE_PAGE - 1)`). -/
def rest (p size : Nat) : Nat := (p + size) / hugePage * hugePage

/-- Where its last page ends, for the `asked` bytes that it has (`next_multiple_of`). -/
def end_ (p asked page : Nat) : Nat := (p + asked + (page - 1)) / page * page

/-- The huge pages that are asked for begin with the block's first page, and the block needs all of them but for what's before it on that. -/
theorem needed_whole (p size k : Nat) (page : Nat) (hp : page = 2 ^ k) (h : hugePage < size) :
    to_ p 0 page ≤ p ∧ p < rest p size ∧ rest p size ≤ p + size ∧ hugePage ∣ rest p size := by
  have pos : 0 < page := hp ▸ Nat.two_pow_pos k
  refine ⟨Nat.div_mul_le_self _ _, ?_, Nat.div_mul_le_self _ _, Nat.dvd_mul_left _ _⟩
  simp only [rest, hugePage] at *
  omega

/-- What comes by small pages behind them: all up to the end of the block's last page, of which it needs less than a huge page. -/
theorem partly_needed (p size asked k : Nat) (page : Nat) (hp : page = 2 ^ k) (enough : size ≤ asked) :
    p + size < rest p size + hugePage ∧ rest p size ≤ end_ p asked page ∧ p + asked ≤ end_ p asked page ∧ page ∣ end_ p asked page := by
  have pos : 0 < page := hp ▸ Nat.two_pow_pos k
  have all : p + asked ≤ end_ p asked page := by
    have := Nat.lt_mul_div_succ (p + asked + (page - 1)) pos
    have e : page * ((p + asked + (page - 1)) / page + 1) = end_ p asked page + page := by
      rw [Nat.mul_succ, Nat.mul_comm]; rfl
    omega
  refine ⟨?_, ?_, all, Nat.dvd_mul_left _ _⟩
  · simp only [rest, hugePage]
    omega
  · exact Nat.le_trans (Nat.div_mul_le_self _ _) (Nat.le_trans (Nat.add_le_add_left enough p) all)

/-- What's masked off (`& !(page - 1)`) is what's left of a division, as [`to_`] says it. -/
theorem masked (n k : Nat) : n - (n &&& (2 ^ k - 1)) = n / 2 ^ k * 2 ^ k := by
  rw [Nat.and_two_pow_sub_one_eq_mod]
  have := Nat.div_add_mod' n (2 ^ k)
  omega

namespace Controls

/-- Rounded down to whole huge pages a block of 3 MiB would have 2 MiB. -/
theorem rounded_down_is_too_short : ¬3145728 ≤ (3145728 + words) / hugePage * hugePage - words := by decide

/-- A table of 4 MiB at the beginning of its mapping has three huge pages, and needs two of them whole. -/
theorem one_more_than_it_needs : (asked 4194304 2097152 + words) / hugePage = 3 ∧ rest (2097152 + 16) 4194304 = 2097152 + 2 * hugePage := by decide

/-- With each page that a block has any part of, the first byte that's told of isn't its own. -/
theorem other_pages_are_others : (16400 / 16384 * 16384 : Nat) < 16400 := by decide

end Controls

#print axioms asked_is_enough
#print axioms asked_of_an_arena
#print axioms asked_with_pages_of_its_own
#print axioms asked_fits
#print axioms large_needs_more_than_one
#print axioms whole_pages_are_its_own
#print axioms needed_whole
#print axioms partly_needed
#print axioms masked
#print axioms Controls.rounded_down_is_too_short
#print axioms Controls.one_more_than_it_needs
#print axioms Controls.other_pages_are_others

end LargeBlocks
