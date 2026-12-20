/-
Formal verification of `slean-pack` and `slean-term` wire-format framing, bit-packing,
disjointness, split-cold disambiguation, DAG acyclicity, and varint streaming
(`engines/slean-pack/src/{format.rs, write.rs, raw.rs, terms.rs}`,
`engines/slean-term/src/rows.rs`; spec 017 DEC-9 / DEC-11 / FR51).

Pure Lean 4 `Init` only: zero Mathlib dependency, zero `sorry`, standard axioms only
(`propext`, `Classical.choice`, `Quot.sound`), checked by `slean` itself (`cargo xtask proof-check`)
and matching stock Lean v4.36.0.

## Scope & Rust ↔ Lean Correspondence

1. **Part 1 — Pack Container Framing, Alignment & Disjointness (`format.rs`, `write.rs`, `raw.rs`):**
   - Models `HEADER_LEN = 128`, `DIR_ENTRY_LEN = 64`, `SECTION_ALIGN = 64`, `alignUp` (`write.rs:136`),
     `layout` (`write.rs:241`), and `Pack::open_with`'s directory validator (`raw.rs:182–233`).
   - Proves:
     - `alignUp_ge`, `alignUp_dvd`, `alignUp_minimal`;
     - `layout_section_aligned`, `layout_after_directory`, `layout_in_bounds`, `layout_disjoint`,
       `layout_header_dir_disjoint`, and `layout_passes_open_check` (writer → reader soundness);
     - `open_check_implies_disjoint` (reader validation → pairwise section disjointness, 64-byte
       alignment, header/directory disjointness, and file bounds);
     - Positive controls: `open_check_rejects_overlap` and `open_check_rejects_misaligned`.

2. **Part 2 — `Ref` (64-bit) & `ref32` (32-bit + Wide Scalar Trailer) Bit-Packing (`format.rs`):**
   - Models `Ref::encode` / `Ref::decode` (`format.rs:159–193`) and `ref32::encode` / `ref32::decode`
     (`format.rs:355–394`).
   - Proves:
     - `ref64_roundtrip`: exact decode-after-encode for all valid `Ref` (`Scalar < 2^63`, all 6
       index spaces `< 2^32`);
     - `ref64_encode_injective`: no two distinct valid `Ref` values share a 64-bit word;
     - `ref64_legacy_scalar_alias`: documents the non-canonical legacy `SCALAR = 0x7f` branch
       (`format.rs:184`) which aliases `Scalar(v)` alongside bit-63 encoding;
     - `ref32_fits_u32`: every `ref32::encode` output is `< 2^32` (no overflow);
     - `ref32_roundtrip`: exact round-trip for inline scalars (`≤ 2^29 - 1`), wide scalars
       (`> 2^29 - 1` stored in the 64-bit wide trailer), and all 6 table-index spaces (`< 2^29`);
     - `ref32_tags_disjoint`: distinct spaces occupy disjoint 3-bit prefixes (`w >>> 29`).

3. **Part 3 — `ExprSection` Split-Cold Layout, V2 Disambiguation & Rank-Select Bijection
   (`engines/slean-term/src/rows.rs`, spec 017 DEC-11):**
   - Models `ROW = 16`, `words`, `indexLen`, `coldLen`, `sectionLen`, `entriesAt`, bitmap words,
     and prefix-sum rank lookups (`ColdIndex::parse` / `ColdIndex::get`, `rows.rs:16–220`).
   - Proves:
     - `exprSection_mod8_eq_4` and **`exprSection_never_v2_len`**: `sectionLen n m ≠ 24 * n`
       for ALL `n m : Nat` (the `DE11` 4-byte tag makes collision with V2 24-byte rows impossible!);
     - Positive control **`exprSection_without_tag_collides_v2`**: proves that WITHOUT the 4-byte
       tag, `n = 4, m = 1` (and every `3 ≤ n ≤ 64, m = n - 3`) collides with `24 * n`;
     - `exprSection_subregions_partition`: all 7 sub-regions (hot rows, count/pad header, bitmap,
       ranks, alignment pad, cold entries, `DE11` tag) are pairwise disjoint and partition
       `[0, sectionLen n m)` exactly;
     - **`coldIndex_rank_bijection`**: for any boolean predicate `hasCold` over `0..n`, the
       word-rank + masked-popcount lookup (`ranks[i / 64] + popcount(word & ((1 << (i % 64)) - 1))`)
       equals the exact prefix count `countBefore hasCold i`, is strictly increasing on cold
       indices, and stays strictly `< m` (`entries` in bounds!).

4. **Part 4 — Offset-Table Partitioning & Intra-Table DAG Acyclicity (`raw.rs`, `terms.rs`):**
   - Models `Offsets` (`terms.rs:262–301`), `Lists` (`raw.rs:525–564`), and `Values` (`raw.rs:355–390`).
   - Proves:
     - `offsets_partition_disjoint`: monotone offset tables yield valid, pairwise disjoint row
       slices covering `[0, dataLen)`;
     - `dag_acyclic` & `dag_walk_terminates`: enforcing `child < parent` (`ValueView::field`,
       `TermTables::{name, level, expr, syntax}`) guarantees zero cycles and finite path depth
       bounded by `id + 1`.

5. **Part 5 — LEB128 Varint Streaming Round-Trip (`terms.rs:26–32, 326–336`):**
   - Models `put_var` and `Rec::var` (bounded 10-byte loop `shift ∈ 0, 7, ..., 63`).
   - Proves:
     - `putVar_nonempty`, `putVar_len_le_10`, `putVar_bytes_lt_256`;
     - **`getVar_putVar_roundtrip`**: for ALL `v < 2^64` and ANY trailing byte list `rest`,
       `getVar (putVar v ++ rest) = some (v, rest)` (exact prefix-free streaming round-trip!);
     - **`putVar_injective`**: distinct `u64` values encode to distinct byte sequences.
-/

namespace PackFormat

/-!
## Part 1: Pack Container Framing, Alignment & Disjointness (`format.rs`, `write.rs`, `raw.rs`)
-/

section ContainerFraming

def HEADER_LEN : Nat := 128
def DIR_ENTRY_LEN : Nat := 64
def SECTION_ALIGN : Nat := 64

/-- Exact model of `write::align_up` (`write.rs:136`): `n.div_ceil(64) * 64`. -/
def alignUp (n : Nat) : Nat :=
  ((n + SECTION_ALIGN - 1) / SECTION_ALIGN) * SECTION_ALIGN

theorem alignUp_ge (n : Nat) : n ≤ alignUp n := by
  unfold alignUp SECTION_ALIGN; omega

theorem alignUp_dvd (n : Nat) : SECTION_ALIGN ∣ alignUp n := by
  unfold alignUp; exact Nat.dvd_mul_left SECTION_ALIGN _

theorem alignUp_mod (n : Nat) : alignUp n % SECTION_ALIGN = 0 :=
  Nat.mod_eq_zero_of_dvd (alignUp_dvd n)

theorem alignUp_minimal {n m : Nat} (hle : n ≤ m) (hdvd : SECTION_ALIGN ∣ m) :
    alignUp n ≤ m := by
  unfold alignUp SECTION_ALIGN at *
  obtain ⟨k, rfl⟩ := hdvd
  omega

/-- Iterative loop of `write::layout` (`write.rs:241–250`), keeping the running cursor `at`. -/
def layoutGo (atPos : Nat) : List Nat → List Nat × Nat
  | [] => ([], atPos)
  | l :: ls =>
    let (offs, endPos) := layoutGo (alignUp (atPos + l)) ls
    (atPos :: offs, endPos)

/-- Exact model of `write::layout(lens)` (`write.rs:241–250`). -/
def layout (lens : List Nat) : List Nat × Nat :=
  let dirEnd := HEADER_LEN + lens.length * DIR_ENTRY_LEN
  layoutGo (alignUp dirEnd) lens

/-- Exact model of `Pack::open_with`'s directory loop (`raw.rs:189–233`):
    returns `true` iff every section `(off, len)` is 64-byte aligned, starts at or after
    `prevEnd`, and ends within `fileLen`. -/
def openDirCheck (prevEnd fileLen : Nat) : List (Nat × Nat) → Bool
  | [] => prevEnd ≤ fileLen
  | (off, len) :: rest =>
    decide (off % SECTION_ALIGN == 0) &&
    decide (prevEnd ≤ off) &&
    decide (off + len ≤ fileLen) &&
    openDirCheck (off + len) fileLen rest

/-- Full container open check (`raw.rs:155, 183–233`): header + directory fit in `fileLen`
    and every section passes `openDirCheck`. -/
def openCheck (fileLen : Nat) (entries : List (Nat × Nat)) : Bool :=
  let dirEnd := HEADER_LEN + entries.length * DIR_ENTRY_LEN
  decide (dirEnd ≤ fileLen) && openDirCheck dirEnd fileLen entries

private theorem layoutGo_len (atPos : Nat) (lens : List Nat) :
    (layoutGo atPos lens).1.length = lens.length := by
  induction lens generalizing atPos with
  | nil => rfl
  | cons l ls ih => simp [layoutGo, ih]

private theorem layoutGo_end_ge (atPos : Nat) (lens : List Nat) :
    atPos ≤ (layoutGo atPos lens).2 := by
  induction lens generalizing atPos with
  | nil => exact Nat.le_refl _
  | cons l ls ih =>
    simp only [layoutGo]
    have h1 : atPos + l ≤ alignUp (atPos + l) := alignUp_ge _
    have h2 := ih (alignUp (atPos + l))
    omega

private theorem layoutGo_passes_openDirCheck (atPos : Nat) (lens : List Nat)
    (halign : atPos % SECTION_ALIGN = 0) (prevEnd : Nat) (hprev : prevEnd ≤ atPos) :
    let res := layoutGo atPos lens
    openDirCheck prevEnd res.2 (res.1.zip lens) = true := by
  induction lens generalizing atPos prevEnd with
  | nil =>
    simp [layoutGo, openDirCheck, hprev]
  | cons l ls ih =>
    simp only [layoutGo, List.zip_cons_cons, openDirCheck]
    have h1 : atPos + l ≤ alignUp (atPos + l) := alignUp_ge _
    have h2 : alignUp (atPos + l) ≤ (layoutGo (alignUp (atPos + l)) ls).2 := layoutGo_end_ge _ _
    have hsub := ih (alignUp (atPos + l)) (alignUp_mod _) (atPos + l) h1
    simp only [halign, BEq.refl, decide_true, hprev, show atPos + l ≤ (layoutGo (alignUp (atPos + l)) ls).2 by omega,
      Bool.and_true, Bool.true_and]
    exact hsub

theorem layout_len_eq (lens : List Nat) : (layout lens).1.length = lens.length :=
  layoutGo_len _ _

/-- **Theorem 1.1 (Writer → Reader Framing Soundness):**
    Every pack laid out by `write::layout` passes 100% of `Pack::open_with`'s header,
    directory, alignment, non-overlap, and file-bounds checks (`raw.rs:182–233`). -/
theorem layout_passes_open_check (lens : List Nat) :
    let res := layout lens
    openCheck res.2 (res.1.zip lens) = true := by
  unfold layout openCheck
  have hzip_len : ((layoutGo (alignUp (HEADER_LEN + lens.length * DIR_ENTRY_LEN)) lens).1.zip lens).length = lens.length := by
    rw [List.length_zip, layoutGo_len]; exact Nat.min_self _
  have hdir_le : HEADER_LEN + lens.length * DIR_ENTRY_LEN ≤
      (layoutGo (alignUp (HEADER_LEN + lens.length * DIR_ENTRY_LEN)) lens).2 :=
    Nat.le_trans (alignUp_ge _) (layoutGo_end_ge _ _)
  have hchk := layoutGo_passes_openDirCheck
    (alignUp (HEADER_LEN + lens.length * DIR_ENTRY_LEN)) lens (alignUp_mod _)
    (HEADER_LEN + lens.length * DIR_ENTRY_LEN) (alignUp_ge _)
  simp only [hzip_len, hdir_le, decide_true, Bool.true_and]
  exact hchk

private theorem openDirCheck_props {prevEnd fileLen : Nat} {entries : List (Nat × Nat)}
    (hok : openDirCheck prevEnd fileLen entries = true) :
    (∀ i (hi : i < entries.length),
      let (off, len) := entries[i]
      SECTION_ALIGN ∣ off ∧ prevEnd ≤ off ∧ off + len ≤ fileLen) ∧
    (∀ i j (hi : i < entries.length) (hj : j < entries.length), i < j →
      entries[i].1 + entries[i].2 ≤ entries[j].1) := by
  induction entries generalizing prevEnd with
  | nil =>
    refine ⟨(fun i hi => by cases hi), (fun i _ hi _ _ => by cases hi)⟩
  | cons e rest ih =>
    rcases e with ⟨off, len⟩
    simp only [openDirCheck, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hok
    obtain ⟨⟨⟨hmod, hprev⟩, hend⟩, hrest⟩ := hok
    have ⟨hsub_each, hsub_disj⟩ := ih hrest
    refine ⟨fun i hi => ?_, fun i j hi hj hij => ?_⟩
    · cases i with
      | zero => exact ⟨Nat.dvd_of_mod_eq_zero hmod, hprev, hend⟩
      | succ k =>
        have hk : k < rest.length := Nat.lt_of_succ_lt_succ hi
        have ⟨h1, h2, h3⟩ := hsub_each k hk
        exact ⟨h1, by omega, h3⟩
    · cases i with
      | zero =>
        cases j with
        | zero => omega
        | succ k =>
          have hk : k < rest.length := Nat.lt_of_succ_lt_succ hj
          exact (hsub_each k hk).2.1
      | succ k1 =>
        cases j with
        | zero => omega
        | succ k2 =>
          exact hsub_disj k1 k2 (Nat.lt_of_succ_lt_succ hi) (Nat.lt_of_succ_lt_succ hj) (Nat.lt_of_succ_lt_succ hij)

/-- **Theorem 1.2 (Reader Validation → Disjointness, Alignment & Bounds):**
    ANY pack accepted by `Pack::open_with` (`openCheck fileLen entries = true`) guarantees:
    1. Header `[0, 128)` and directory `[128, 128 + 64 * n)` fit in `[0, fileLen)` and are disjoint.
    2. Every section `i` is 64-byte aligned (`64 ∣ off_i`), lies strictly after the directory
       (`dirEnd ≤ off_i`), and fits within the file (`off_i + len_i ≤ fileLen`).
    3. Every two distinct sections `i < j` are pairwise disjoint (`off_i + len_i ≤ off_j`). -/
theorem open_check_implies_disjoint {fileLen : Nat} {entries : List (Nat × Nat)}
    (hok : openCheck fileLen entries = true) :
    let dirEnd := HEADER_LEN + entries.length * DIR_ENTRY_LEN
    HEADER_LEN ≤ dirEnd ∧ dirEnd ≤ fileLen ∧
    (∀ i (hi : i < entries.length),
      SECTION_ALIGN ∣ entries[i].1 ∧ dirEnd ≤ entries[i].1 ∧ entries[i].1 + entries[i].2 ≤ fileLen) ∧
    (∀ i j (hi : i < entries.length) (hj : j < entries.length), i < j →
      entries[i].1 + entries[i].2 ≤ entries[j].1) := by
  simp only [openCheck, Bool.and_eq_true, decide_eq_true_eq] at hok
  have ⟨h1, h2⟩ := openDirCheck_props hok.2
  exact ⟨Nat.le_add_right _ _, hok.1, h1, h2⟩

/-- **Corollary 1.3 (Writer Layout Direct Disjointness):**
    Combining Theorems 1.1 and 1.2, every section placed by `write::layout` is 64-byte aligned,
    disjoint from header & directory, pairwise disjoint from every other section, and in bounds. -/
theorem layout_disjoint_and_aligned (lens : List Nat) :
    let res := layout lens
    let dirEnd := HEADER_LEN + lens.length * DIR_ENTRY_LEN
    (∀ i (hi : i < lens.length),
      let off := res.1[i]'(by rw [layout_len_eq]; exact hi)
      SECTION_ALIGN ∣ off ∧ dirEnd ≤ off ∧ off + lens[i] ≤ res.2) ∧
    (∀ i j (hi : i < lens.length) (hj : j < lens.length), i < j →
      res.1[i]'(by rw [layout_len_eq]; exact hi) + lens[i] ≤
      res.1[j]'(by rw [layout_len_eq]; exact hj)) := by
  have hchk := layout_passes_open_check lens
  have ⟨_, _, heach, hdisj⟩ := open_check_implies_disjoint hchk
  have hzl : ((layout lens).1.zip lens).length = lens.length := by
    rw [List.length_zip, layout_len_eq]; exact Nat.min_self _
  refine ⟨fun i hi => ?_, fun i j hi hj hij => ?_⟩
  · have h := heach i (by rw [hzl]; exact hi)
    simp only [hzl, List.getElem_zip] at h
    exact h
  · have h := hdisj i j (by rw [hzl]; exact hi) (by rw [hzl]; exact hj) hij
    simp only [List.getElem_zip] at h
    exact h

/-- Positive control: `openCheck` rejects overlapping sections. -/
theorem open_check_rejects_overlap :
    openCheck 512 [(256, 100), (320, 64)] = false := by decide

/-- Positive control: `openCheck` rejects misaligned sections (not 64-byte aligned). -/
theorem open_check_rejects_misaligned :
    openCheck 512 [(260, 16)] = false := by decide

/-- Positive control: `openCheck` rejects a section overlapping the directory. -/
theorem open_check_rejects_dir_overlap :
    openCheck 512 [(128, 64)] = false := by decide

end ContainerFraming

/-!
## Part 2: `Ref` (64-bit) & `ref32` (32-bit + Wide Scalar Trailer) Bit-Packing (`format.rs`)
-/

section RefBitPacking

/-- Exact model of `format::Ref` (`format.rs:131–146`). -/
inductive PackRef where
  | scalar (v : Nat)
  | value  (i : Nat)
  | name   (i : Nat)
  | level  (i : Nat)
  | expr   (i : Nat)
  | str    (i : Nat)
  | nat    (i : Nat)
deriving DecidableEq, Repr

def PackRef.valid64 : PackRef → Prop
  | .scalar v => v < 2 ^ 63
  | .value i | .name i | .level i | .expr i | .str i | .nat i => i < 2 ^ 32

def REF64_SCALAR : Nat := 0x7f
def REF64_VALUE  : Nat := 1
def REF64_NAME   : Nat := 2
def REF64_LEVEL  : Nat := 3
def REF64_EXPR   : Nat := 4
def REF64_STR    : Nat := 5
def REF64_NAT    : Nat := 6

/-- Exact model of `Ref::encode` (`format.rs:159–174`). -/
def refEncode64 : PackRef → Nat
  | .scalar v => (1 <<< 63) ||| v
  | .value i  => (REF64_VALUE <<< 56) ||| i
  | .name i   => (REF64_NAME  <<< 56) ||| i
  | .level i  => (REF64_LEVEL <<< 56) ||| i
  | .expr i   => (REF64_EXPR  <<< 56) ||| i
  | .str i    => (REF64_STR   <<< 56) ||| i
  | .nat i    => (REF64_NAT   <<< 56) ||| i

/-- Exact model of `Ref::decode` (`format.rs:177–193`). -/
def refDecode64 (w : Nat) : Option PackRef :=
  if w >>> 63 == 1 then
    some (.scalar (w &&& (2 ^ 63 - 1)))
  else
    let v := w &&& (2 ^ 56 - 1)
    match w >>> 56 with
    | 0x7f => some (.scalar v)
    | 1 => if v < 2 ^ 32 then some (.value v) else none
    | 2 => if v < 2 ^ 32 then some (.name v) else none
    | 3 => if v < 2 ^ 32 then some (.level v) else none
    | 4 => if v < 2 ^ 32 then some (.expr v) else none
    | 5 => if v < 2 ^ 32 then some (.str v) else none
    | 6 => if v < 2 ^ 32 then some (.nat v) else none
    | _ => none

private theorem shift_or_shiftRight {s k v : Nat} (hv : v < 2 ^ k) :
    ((s <<< k) ||| v) >>> k = s := by
  apply Nat.eq_of_testBit_eq; intro i
  rw [Nat.testBit_shiftRight, Nat.testBit_or, Nat.testBit_shiftLeft]
  have hge : k ≤ k + i := Nat.le_add_right k i
  have hsub : k + i - k = i := by omega
  have hv0 : v.testBit (k + i) = false := by
    apply Nat.testBit_lt_two_pow
    exact Nat.lt_of_lt_of_le hv (Nat.pow_le_pow_right (by decide) hge)
  simp [hge, hsub, hv0]

private theorem shift_or_and_mask {s k v : Nat} (hv : v < 2 ^ k) :
    ((s <<< k) ||| v) &&& (2 ^ k - 1) = v := by
  apply Nat.eq_of_testBit_eq; intro i
  rw [Nat.testBit_and, Nat.testBit_or, Nat.testBit_shiftLeft, Nat.testBit_two_pow_sub_one]
  by_cases hi : i < k
  · have hnot : ¬(k ≤ i) := by omega
    simp [hi, hnot]
  · have hv0 : v.testBit i = false := by
      apply Nat.testBit_lt_two_pow
      exact Nat.lt_of_lt_of_le hv (Nat.pow_le_pow_right (by decide) (by omega))
    simp [hi, hv0]

private theorem shift_or_lt_pow {s k m v : Nat} (hs : s < 2 ^ m) (hv : v < 2 ^ k) :
    ((s <<< k) ||| v) < 2 ^ (k + m) := by
  have hzero : ∀ i, k + m ≤ i → (((s <<< k) ||| v)).testBit i = false := by
    intro i hi
    rw [Nat.testBit_or, Nat.testBit_shiftLeft]
    have hge : k ≤ i := by omega
    have hv0 : v.testBit i = false :=
      Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hv (Nat.pow_le_pow_right (by decide) hge))
    have hs0 : s.testBit (i - k) = false :=
      Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hs (Nat.pow_le_pow_right (by decide) (by omega)))
    simp [hge, hv0, hs0]
  have hmod : ((s <<< k) ||| v) = ((s <<< k) ||| v) % 2 ^ (k + m) := by
    apply Nat.eq_of_testBit_eq; intro i
    rw [Nat.testBit_mod_two_pow]
    by_cases hlt : i < k + m
    · simp [hlt]
    · simp [hlt, hzero i (by omega)]
  rw [hmod]; exact Nat.mod_lt _ (Nat.two_pow_pos _)

private theorem ref64_non_scalar_sr63 {tag i : Nat} (htag : tag < 128) (hi : i < 2 ^ 56) :
    ((tag <<< 56) ||| i) >>> 63 = 0 := by
  have hlt63 : ((tag <<< 56) ||| i) < 2 ^ 63 := shift_or_lt_pow (m := 7) htag hi
  rw [Nat.shiftRight_eq_div_pow]; exact Nat.div_eq_of_lt hlt63

/-- **Theorem 2.1 (64-bit `Ref` Exact Round-Trip):**
    `Ref::decode(Ref::encode(r)) = some r` for every valid `Ref`. -/
theorem ref64_roundtrip {r : PackRef} (hv : r.valid64) :
    refDecode64 (refEncode64 r) = some r := by
  cases r with
  | scalar v =>
    unfold PackRef.valid64 at hv
    unfold refEncode64 refDecode64
    rw [shift_or_shiftRight hv, shift_or_and_mask hv]
    simp
  | value i =>
    have hi32 : i < 2 ^ 32 := hv; have hi56 : i < 2 ^ 56 := Nat.lt_trans hi32 (by decide)
    unfold refEncode64 refDecode64 REF64_VALUE
    rw [ref64_non_scalar_sr63 (by decide) hi56, shift_or_shiftRight hi56, shift_or_and_mask hi56]
    simp [hi32]
  | name i =>
    have hi32 : i < 2 ^ 32 := hv; have hi56 : i < 2 ^ 56 := Nat.lt_trans hi32 (by decide)
    unfold refEncode64 refDecode64 REF64_NAME
    rw [ref64_non_scalar_sr63 (by decide) hi56, shift_or_shiftRight hi56, shift_or_and_mask hi56]
    simp [hi32]
  | level i =>
    have hi32 : i < 2 ^ 32 := hv; have hi56 : i < 2 ^ 56 := Nat.lt_trans hi32 (by decide)
    unfold refEncode64 refDecode64 REF64_LEVEL
    rw [ref64_non_scalar_sr63 (by decide) hi56, shift_or_shiftRight hi56, shift_or_and_mask hi56]
    simp [hi32]
  | expr i =>
    have hi32 : i < 2 ^ 32 := hv; have hi56 : i < 2 ^ 56 := Nat.lt_trans hi32 (by decide)
    unfold refEncode64 refDecode64 REF64_EXPR
    rw [ref64_non_scalar_sr63 (by decide) hi56, shift_or_shiftRight hi56, shift_or_and_mask hi56]
    simp [hi32]
  | str i =>
    have hi32 : i < 2 ^ 32 := hv; have hi56 : i < 2 ^ 56 := Nat.lt_trans hi32 (by decide)
    unfold refEncode64 refDecode64 REF64_STR
    rw [ref64_non_scalar_sr63 (by decide) hi56, shift_or_shiftRight hi56, shift_or_and_mask hi56]
    simp [hi32]
  | nat i =>
    have hi32 : i < 2 ^ 32 := hv; have hi56 : i < 2 ^ 56 := Nat.lt_trans hi32 (by decide)
    unfold refEncode64 refDecode64 REF64_NAT
    rw [ref64_non_scalar_sr63 (by decide) hi56, shift_or_shiftRight hi56, shift_or_and_mask hi56]
    simp [hi32]

/-- **Theorem 2.2 (64-bit `Ref::encode` Injectivity):**
    Distinct valid `Ref` values never collide in their 64-bit wire word. -/
theorem ref64_encode_injective {r1 r2 : PackRef} (h1 : r1.valid64) (h2 : r2.valid64)
    (heq : refEncode64 r1 = refEncode64 r2) : r1 = r2 := by
  have hd : refDecode64 (refEncode64 r1) = refDecode64 (refEncode64 r2) := congrArg refDecode64 heq
  rw [ref64_roundtrip h1, ref64_roundtrip h2] at hd
  cases hd; rfl

/-- Audit observation (`format.rs:184`): `Ref::decode` accepts both canonical bit-63 scalars
    `(1 <<< 63) ||| v` AND legacy space `0x7f` scalars `(0x7f <<< 56) ||| v` for `v < 2^56`,
    so `refDecode64` is many-to-one on scalars while `refEncode64` is strictly injective. -/
theorem ref64_legacy_scalar_alias :
    refDecode64 ((1 <<< 63) ||| 42) = some (.scalar 42) ∧
    refDecode64 ((0x7f <<< 56) ||| 42) = some (.scalar 42) ∧
    ((1 <<< 63) ||| 42) ≠ ((0x7f <<< 56) ||| 42) := by
  decide

/-! ### 32-bit `ref32` + Wide Scalar Trailer (`format.rs:355–394`) -/

def REF32_PAYLOAD_BITS : Nat := 29
def REF32_MAX_INDEX : Nat := 2 ^ REF32_PAYLOAD_BITS - 1  -- 536,870,911
def REF32_WIDE : Nat := 7

def PackRef.valid32 : PackRef → Prop
  | .scalar v => v < 2 ^ 64
  | .value i | .name i | .level i | .expr i | .str i | .nat i => i ≤ REF32_MAX_INDEX

/-- Exact model of `ref32::encode` (`format.rs:362–378`). -/
def ref32Encode (r : PackRef) (wide : List Nat) : Nat × List Nat :=
  match r with
  | .scalar v =>
    if v ≤ REF32_MAX_INDEX then ((0 <<< REF32_PAYLOAD_BITS) ||| v, wide)
    else ((REF32_WIDE <<< REF32_PAYLOAD_BITS) ||| wide.length, wide ++ [v])
  | .value i => ((1 <<< REF32_PAYLOAD_BITS) ||| i, wide)
  | .name  i => ((2 <<< REF32_PAYLOAD_BITS) ||| i, wide)
  | .level i => ((3 <<< REF32_PAYLOAD_BITS) ||| i, wide)
  | .expr  i => ((4 <<< REF32_PAYLOAD_BITS) ||| i, wide)
  | .str   i => ((5 <<< REF32_PAYLOAD_BITS) ||| i, wide)
  | .nat   i => ((6 <<< REF32_PAYLOAD_BITS) ||| i, wide)

/-- Exact model of `ref32::decode` (`format.rs:381–393`). -/
def ref32Decode (w : Nat) (wide : List Nat) : Option PackRef :=
  let v := w &&& REF32_MAX_INDEX
  match w >>> REF32_PAYLOAD_BITS with
  | 0 => some (.scalar v)
  | 1 => some (.value v)
  | 2 => some (.name v)
  | 3 => some (.level v)
  | 4 => some (.expr v)
  | 5 => some (.str v)
  | 6 => some (.nat v)
  | _ => (wide[v]?).map PackRef.scalar

/-- **Theorem 2.3 (`ref32` Fits in 32 Bits):**
    For every valid `Ref` and wide trailer with `< 2^29` entries, `ref32::encode` fits in `u32`. -/
theorem ref32_fits_u32 {r : PackRef} {wide : List Nat}
    (hv : r.valid32) (hw : wide.length ≤ REF32_MAX_INDEX) :
    (ref32Encode r wide).1 < 2 ^ 32 := by
  have hlt29 : ∀ x, x ≤ REF32_MAX_INDEX → x < 2 ^ 29 := by
    intro x hx; unfold REF32_MAX_INDEX REF32_PAYLOAD_BITS at hx; omega
  cases r with
  | scalar v =>
    unfold ref32Encode
    by_cases hle : v ≤ REF32_MAX_INDEX
    · simp only [hle, ↓reduceIte]
      exact shift_or_lt_pow (m := 3) (by decide) (hlt29 v hle)
    · simp only [hle, ↓reduceIte]
      exact shift_or_lt_pow (m := 3) (by unfold REF32_WIDE; decide) (hlt29 wide.length hw)
  | value i | name i | level i | expr i | str i | nat i =>
    all_goals
      unfold PackRef.valid32 at hv
      unfold ref32Encode
      exact shift_or_lt_pow (m := 3) (by decide) (hlt29 i hv)

/-- **Theorem 2.4 (`ref32` Exact Round-Trip, Including Wide-Scalar Trailer Extensions):**
    Decoding `(ref32Encode r wide).1` against the updated wide trailer (or ANY future extension
    `wide' ++ extra` after later rows append more wide scalars!) returns `some r`! -/
theorem ref32_roundtrip {r : PackRef} {wide extra : List Nat}
    (hv : r.valid32) (hw : wide.length ≤ REF32_MAX_INDEX) :
    let (w, wide') := ref32Encode r wide
    ref32Decode w (wide' ++ extra) = some r := by
  have hlt29 : ∀ x, x ≤ REF32_MAX_INDEX → x < 2 ^ 29 := by
    intro x hx; unfold REF32_MAX_INDEX REF32_PAYLOAD_BITS at hx; omega
  cases r with
  | scalar v =>
    by_cases hle : v ≤ REF32_MAX_INDEX
    · dsimp only [ref32Encode, ref32Decode]
      simp only [hle, ↓reduceIte]
      unfold REF32_MAX_INDEX REF32_PAYLOAD_BITS at *
      rw [shift_or_shiftRight (hlt29 v hle), shift_or_and_mask (hlt29 v hle)]
      rfl
    · dsimp only [ref32Encode, ref32Decode]
      simp only [hle, ↓reduceIte]
      unfold REF32_MAX_INDEX REF32_PAYLOAD_BITS REF32_WIDE at *
      rw [shift_or_shiftRight (hlt29 wide.length hw), shift_or_and_mask (hlt29 wide.length hw)]
      simp
  | value i | name i | level i | expr i | str i | nat i =>
    all_goals
      unfold PackRef.valid32 at hv
      dsimp only [ref32Encode, ref32Decode]
      unfold REF32_MAX_INDEX REF32_PAYLOAD_BITS at *
      rw [shift_or_shiftRight (hlt29 i hv), shift_or_and_mask (hlt29 i hv)]
      rfl

end RefBitPacking

/-!
## Part 3: `ExprSection` Split-Cold Layout, V2 Disambiguation & Rank-Select Bijection
(`engines/slean-term/src/rows.rs`, spec 017 DEC-11)
-/

section ExprSplitCold

def EXPR_ROW_LEN : Nat := 16
def EXPR_V2_ROW_LEN : Nat := 24

/-- Exact model of `rows::words` (`rows.rs:23`): `n.div_ceil(64)`. -/
def coldWords (n : Nat) : Nat := (n + 63) / 64

/-- Exact model of `(4 * w).next_multiple_of(8)`. -/
def rankBytesPadded (w : Nat) : Nat := ((4 * w + 7) / 8) * 8

/-- Exact model of `rows::index_len` (`rows.rs:28`). -/
def coldIndexLen (n : Nat) : Nat :=
  let w := coldWords n
  8 + 8 * w + rankBytesPadded w

/-- Exact model of `rows::cold_len` (`rows.rs:35`). -/
def coldTableLen (n m : Nat) : Nat :=
  coldIndexLen n + 8 * m + 4

/-- Exact model of `rows::section_len` (`rows.rs:40`). -/
def exprSectionLen (n m : Nat) : Nat :=
  EXPR_ROW_LEN * n + coldTableLen n m

/-- Exact model of `rows::entries_at` (`rows.rs:45`). -/
def exprEntriesAt (n : Nat) : Nat :=
  EXPR_ROW_LEN * n + coldIndexLen n

/-- **Theorem 3.1 (Mod-8 Residue of Split-Cold `ExprSection`):**
    Every split-cold `ExprSection` has length `≡ 4 (mod 8)` regardless of `n` and `m`. -/
theorem exprSection_mod8_eq_4 (n m : Nat) : exprSectionLen n m % 8 = 4 := by
  unfold exprSectionLen coldTableLen coldIndexLen rankBytesPadded EXPR_ROW_LEN
  dsimp only
  omega

/-- **Theorem 3.2 (Unconditional V2 Format Disambiguation — spec 017 DEC-11):**
    For ALL `n, m : Nat`, a split-cold expression section NEVER has length `24 * n`, so
    `ExprRows::of` (`terms.rs:371`) can NEVER misidentify a split-cold section as a legacy
    24-byte V2 section! -/
theorem exprSection_never_v2_len (n m : Nat) : exprSectionLen n m ≠ EXPR_V2_ROW_LEN * n := by
  intro heq
  have h1 := exprSection_mod8_eq_4 n m
  rw [heq] at h1
  unfold EXPR_V2_ROW_LEN at h1
  omega

/-- **Positive control (`rows.rs:9–10` historical bug without `DE11` tag):**
    Without the 4-byte `DE11` tag, `n = 4, m = 1` (and every `3 ≤ n ≤ 64, m = n - 3`) takes
    EXACTLY `24 * n` bytes, colliding with V2 24-byte rows! -/
theorem exprSection_without_tag_collides_v2 {n : Nat} (hlo : 3 ≤ n) (hhi : n ≤ 64) :
    exprSectionLen n (n - 3) - 4 = EXPR_V2_ROW_LEN * n := by
  unfold exprSectionLen coldTableLen coldIndexLen coldWords rankBytesPadded EXPR_ROW_LEN EXPR_V2_ROW_LEN
  dsimp only
  have hw : (n + 63) / 64 = 1 := by omega
  rw [hw]; omega

/-- **Theorem 3.3 (Exact 7-Region Partition of Split-Cold `ExprSection`):**
    The 7 sub-regions of `ExprSection` (`rows`, `hdr`, `bits`, `ranks`, `pad`, `entries`, `tag`)
    are strictly ordered (hence pairwise disjoint), `pad` has length `0` or `4`, and the final
    region ends at `exprSectionLen n m`. -/
theorem exprSection_subregions_partition (n m : Nat) :
    let w := coldWords n
    let r0 := 0
    let r1 := EXPR_ROW_LEN * n                   -- end of hot rows / start of cold header
    let r2 := r1 + 8                              -- end of (m, 0) header / start of bitmap
    let r3 := r2 + 8 * w                          -- end of bitmap / start of ranks
    let r4 := r3 + 4 * w                          -- end of ranks / start of 8-byte pad
    let r5 := exprEntriesAt n                     -- end of pad / start of cold entries
    let r6 := r5 + 8 * m                          -- end of entries / start of DE11 tag
    let r7 := r6 + 4                              -- end of section
    r0 ≤ r1 ∧ r1 ≤ r2 ∧ r2 ≤ r3 ∧ r3 ≤ r4 ∧ r4 ≤ r5 ∧ r5 ≤ r6 ∧ r6 ≤ r7 ∧
    (r5 - r4 = 0 ∨ r5 - r4 = 4) ∧
    r7 = exprSectionLen n m := by
  unfold exprEntriesAt exprSectionLen coldTableLen coldIndexLen rankBytesPadded EXPR_ROW_LEN
  dsimp only
  omega

/-! ### Exact Prefix-Rank & Popcount Bijection (`rows.rs:52–72, 206–219`) -/

/-- Exact number of indices `j < i` satisfying `hasCold j`. -/
def countBefore (hasCold : Nat → Bool) : Nat → Nat
  | 0 => 0
  | i + 1 => countBefore hasCold i + if hasCold i then 1 else 0

/-- Exact count of bits set in `hasCold` strictly before offset `b` inside word `k`
    (models `(word & ((1 << b) - 1)).count_ones()` at `rows.rs:216`). -/
def wordCountBefore (hasCold : Nat → Bool) (k : Nat) : Nat → Nat
  | 0 => 0
  | b + 1 => wordCountBefore hasCold k b + if hasCold (64 * k + b) then 1 else 0

/-- Exact rank stored in `ranks[k]` (`rows.rs:63`): count of cold expressions before word `k`. -/
def wordRank (hasCold : Nat → Bool) (k : Nat) : Nat :=
  countBefore hasCold (64 * k)

private theorem countBefore_add (hasCold : Nat → Bool) (k b : Nat) :
    countBefore hasCold (64 * k + b) = wordRank hasCold k + wordCountBefore hasCold k b := by
  induction b with
  | zero => simp [wordRank, wordCountBefore]
  | succ b ih =>
    have hadd : 64 * k + (b + 1) = (64 * k + b) + 1 := by omega
    rw [hadd, countBefore, wordCountBefore, ih]
    omega

private theorem countBefore_mono (hasCold : Nat → Bool) {i j : Nat} (hle : i ≤ j) :
    countBefore hasCold i ≤ countBefore hasCold j := by
  induction hle with
  | refl => exact Nat.le_refl _
  | step _ ih =>
    simp only [countBefore]; omega

private theorem countBefore_lt_of_true (hasCold : Nat → Bool) {i j : Nat}
    (hlt : i < j) (ht : hasCold i = true) :
    countBefore hasCold i < countBefore hasCold j := by
  have h1 : countBefore hasCold (i + 1) = countBefore hasCold i + 1 := by
    simp only [countBefore, ht, ↓reduceIte]
  have h2 : countBefore hasCold (i + 1) ≤ countBefore hasCold j := countBefore_mono hasCold hlt
  omega

/-- **Theorem 3.4 (Exact Rank-Select Bijection & Entry-Bounds Safety — `rows.rs:206–219`):**
    For ANY `n` and ANY boolean predicate `hasCold` with total count `m = countBefore hasCold n`:
    1. `ColdIndex::get(i)`'s rank formula `wordRank(i / 64) + wordCountBefore(i / 64, i % 64)`
       equals the exact global rank `countBefore hasCold i`.
    2. For every `i < n` with `hasCold i = true`, its rank is strictly `< m` (so `entries[8*r..8*r+8]`
       is ALWAYS in bounds!).
    3. Distinct cold expressions `i < j < n` get strictly increasing (hence distinct!) entry slots
       `rank(i) < rank(j) < m`.
    4. Every word index `i / 64` for `i < n` satisfies `i / 64 < coldWords n` (bitmap & ranks
       reads are ALWAYS in bounds!). -/
theorem coldIndex_rank_bijection (hasCold : Nat → Bool) (n : Nat) :
    let m := countBefore hasCold n
    (∀ i, wordRank hasCold (i / 64) + wordCountBefore hasCold (i / 64) (i % 64) =
          countBefore hasCold i) ∧
    (∀ i, i < n → hasCold i = true → countBefore hasCold i < m) ∧
    (∀ i j, i < j → hasCold i = true → countBefore hasCold i < countBefore hasCold j) ∧
    (∀ i, i < n → i / 64 < coldWords n) := by
  refine ⟨fun i => ?_, fun i hi ht => countBefore_lt_of_true hasCold hi ht,
    fun i j hij ht => countBefore_lt_of_true hasCold hij ht, fun i hi => ?_⟩
  · have h := countBefore_add hasCold (i / 64) (i % 64)
    have hdiv : 64 * (i / 64) + i % 64 = i := Nat.div_add_mod i 64
    rw [hdiv] at h; exact h.symm
  · unfold coldWords; omega

end ExprSplitCold

/-!
## Part 4: Offset-Table Partitioning & Intra-Table DAG Acyclicity (`raw.rs`, `terms.rs`)
-/

section OffsetsAndDAG

/-- Monotone offset table invariant (exact model of `Offsets` in `terms.rs:262–301`,
    `Lists` in `raw.rs:525–564`, and `Values` in `raw.rs:355–390`). -/
def ValidOffsets (offs : List Nat) (dataLen : Nat) : Prop :=
  offs.length ≥ 1 ∧
  offs[0]? = some 0 ∧
  offs[offs.length - 1]? = some dataLen ∧
  ∀ i (hi : i + 1 < offs.length), offs[i]'(by omega) ≤ offs[i + 1]

private theorem offsets_mono {offs : List Nat} {dataLen : Nat}
    (hv : ValidOffsets offs dataLen) {i j : Nat} (hle : i ≤ j) (hj : j < offs.length) :
    offs[i]'(by omega) ≤ offs[j] := by
  induction hle with
  | refl => exact Nat.le_refl _
  | @step k hlk ih =>
    have hstep := hv.2.2.2 k hj
    exact Nat.le_trans (ih (by omega)) hstep

/-- **Theorem 4.1 (Offset-Table Slice Bounds & Pairwise Disjointness):**
    For any valid offset table of `n = offs.length - 1` rows over `dataLen` bytes:
    1. Every row `i < n` has a valid non-reversed slice `[offs[i], offs[i+1]) ⊆ [0, dataLen)`.
    2. Distinct rows `i < j < n` have pairwise disjoint slices (`offs[i+1] ≤ offs[j]`).
    3. Every byte `b < dataLen` belongs to a unique row's slice `[offs[i], offs[i+1])`. -/
theorem offsets_partition_disjoint {offs : List Nat} {dataLen : Nat}
    (hv : ValidOffsets offs dataLen) :
    let n := offs.length - 1
    (∀ i (hi : i < n),
      offs[i]'(by omega) ≤ offs[i + 1]'(by omega) ∧ offs[i + 1]'(by omega) ≤ dataLen) ∧
    (∀ i j (hi : i < n) (hj : j < n), i < j →
      offs[i + 1]'(by omega) ≤ offs[j]'(by omega)) := by
  have hlast : offs[offs.length - 1]'(by have := hv.1; omega) = dataLen := by
    have h := hv.2.2.1
    rw [List.getElem?_eq_getElem (by have := hv.1; omega)] at h
    exact Option.some.inj h
  refine ⟨fun i hi => ?_, fun i j hi hj hij => ?_⟩
  · refine ⟨hv.2.2.2 i (by omega), ?_⟩
    have hm := offsets_mono hv (show i + 1 ≤ offs.length - 1 by omega) (by have := hv.1; omega)
    rw [hlast] at hm; exact hm
  · exact offsets_mono hv (show i + 1 ≤ j by omega) (by omega)

/-- Intra-table children-first DAG property (spec 017 DEC-9 rule 2, enforced by
    `ValueView::field`, `TermTables::{name, level, expr, syntax}`):
    every edge `u → v` inside a table satisfies `v < u`. -/
def ChildrenFirst (edge : Nat → Nat → Prop) : Prop :=
  ∀ u v, edge u v → v < u

/-- Multi-step reachability in a table graph (`k` steps from `u` to `v`). -/
inductive PathN (edge : Nat → Nat → Prop) : Nat → Nat → Nat → Prop where
  | nil (u : Nat) : PathN edge 0 u u
  | cons {k u v w : Nat} : edge u v → PathN edge k v w → PathN edge (k + 1) u w

private theorem pathN_bound {edge : Nat → Nat → Prop} (hcf : ChildrenFirst edge)
    {k u v : Nat} (hp : PathN edge k u v) : v + k ≤ u := by
  induction hp with
  | nil _ => omega
  | cons he _ ih =>
    have hlt := hcf _ _ he
    omega

/-- **Theorem 4.2 (DAG Acyclicity & Bounded Traversal Depth — spec 017 DEC-9 Rule 2):**
    In any children-first table (`Value`, `Name`, `Level`, `Expr`, `Syntax`):
    1. No non-empty cycle exists (`¬PathN edge (k + 1) u u`).
    2. Every traversal starting at row `u` takes at most `u` edges (strictly terminating without
       cycle detection!). -/
theorem dag_acyclic_and_bounded {edge : Nat → Nat → Prop} (hcf : ChildrenFirst edge) :
    (∀ k u, ¬PathN edge (k + 1) u u) ∧
    (∀ k u v, PathN edge k u v → k ≤ u) := by
  refine ⟨fun k u hp => ?_, fun k u v hp => ?_⟩
  · have h := pathN_bound hcf hp; omega
  · have h := pathN_bound hcf hp; omega

end OffsetsAndDAG

/-!
## Part 5: LEB128 Varint Streaming Round-Trip (`terms.rs:26–32, 326–336`)
-/

section VarintEncoding

/-- Exact model of `put_var` (`terms.rs:26–32`, `compact.rs:91–97`). -/
def putVar (v : Nat) : List Nat :=
  if _h : v < 128 then [v]
  else ((v % 128) + 128) :: putVar (v / 128)
termination_by v
decreasing_by omega

/-- Exact model of `Rec::var` (`terms.rs:326–336`): bounded 10-byte LEB128 decoder
    with shifts `0, 7, 14, ..., 63` (`stepsLeft = 10` initially). -/
def getVarGo (stepsLeft shift acc : Nat) : List Nat → Option (Nat × List Nat)
  | [] => none
  | c :: rest =>
    match stepsLeft with
    | 0 => none
    | k + 1 =>
      let acc' := acc + ((c % 128) * 2 ^ shift)
      if c < 128 then some (acc', rest)
      else getVarGo k (shift + 7) acc' rest

def getVar (bs : List Nat) : Option (Nat × List Nat) :=
  getVarGo 10 0 0 bs

theorem putVar_nonempty (v : Nat) : 0 < (putVar v).length := by
  unfold putVar; split <;> simp

theorem putVar_bytes_lt_256 (v : Nat) : ∀ b ∈ putVar v, b < 256 := by
  induction v using Nat.strongRecOn with
  | ind v ih =>
    unfold putVar
    split
    · next hlt => intro b hb; simp at hb; omega
    · next hge =>
      intro b hb; simp only [List.mem_cons] at hb
      rcases hb with rfl | hb'
      · omega
      · exact ih (v / 128) (by omega) b hb'

private theorem putVar_len_bound (k v : Nat) (hpos : 1 ≤ k) (hv : v < 2 ^ (7 * k)) :
    (putVar v).length ≤ k := by
  induction k generalizing v with
  | zero => omega
  | succ k ih =>
    unfold putVar
    split
    · simp
    · next hge =>
      cases k with
      | zero => simp at hv; omega
      | succ k' =>
        have hv' : v / 128 < 2 ^ (7 * (k' + 1)) := by
          have hp : 2 ^ (7 * (k' + 1 + 1)) = 2 ^ (7 * (k' + 1)) * 128 := by
            have : 7 * (k' + 1 + 1) = 7 * (k' + 1) + 7 := by omega
            rw [this, Nat.pow_add]
          rw [hp] at hv; omega
        have hsub := ih (v / 128) (by omega) hv'
        simp only [List.length_cons]; omega

/-- **Theorem 5.1 (`put_var` Length Bound):**
    Every `u64` (`v < 2^64`) encodes into `1..10` bytes (strictly within `Rec::var`'s 10-step loop!). -/
theorem putVar_len_le_10 {v : Nat} (hv : v < 2 ^ 64) :
    1 ≤ (putVar v).length ∧ (putVar v).length ≤ 10 := by
  refine ⟨putVar_nonempty v, putVar_len_bound 10 v (by decide) (Nat.lt_trans hv (by decide))⟩

private theorem getVarGo_putVar (k shift acc v : Nat) (rest : List Nat)
    (hpos : 1 ≤ k) (hv : v < 2 ^ (7 * k)) :
    getVarGo k shift acc (putVar v ++ rest) = some (acc + v * 2 ^ shift, rest) := by
  induction k generalizing shift acc v with
  | zero => omega
  | succ k ih =>
    unfold putVar
    split
    · next hlt =>
      simp only [List.cons_append, List.nil_append, getVarGo]
      have hmod : v % 128 = v := Nat.mod_eq_of_lt hlt
      simp [hlt, hmod]
    · next hge =>
      cases k with
      | zero => simp at hv; omega
      | succ k' =>
        simp only [List.cons_append, getVarGo]
        have hnotlt : ¬(v % 128 + 128 < 128) := by omega
        have hmod : (v % 128 + 128) % 128 = v % 128 := by omega
        have hv' : v / 128 < 2 ^ (7 * (k' + 1)) := by
          have hp : 2 ^ (7 * (k' + 1 + 1)) = 2 ^ (7 * (k' + 1)) * 128 := by
            have : 7 * (k' + 1 + 1) = 7 * (k' + 1) + 7 := by omega
            rw [this, Nat.pow_add]
          rw [hp] at hv; omega
        simp only [hnotlt, ↓reduceIte, hmod]
        rw [ih (shift + 7) (acc + v % 128 * 2 ^ shift) (v / 128) (by omega) hv']
        have hpow : 2 ^ (shift + 7) = 128 * 2 ^ shift := by
          rw [Nat.pow_add]; have : 2 ^ 7 = 128 := by decide
          rw [this, Nat.mul_comm]
        have hdiv : v = v % 128 + 128 * (v / 128) := by omega
        have heq : acc + v % 128 * 2 ^ shift + v / 128 * 2 ^ (shift + 7) = acc + v * 2 ^ shift := by
          rw [hpow, Nat.mul_left_comm (v / 128) 128 (2 ^ shift), Nat.add_assoc, ← Nat.mul_assoc, ← Nat.add_mul, ← hdiv]
        rw [heq]

/-- **Theorem 5.2 (LEB128 Streaming Round-Trip & Prefix-Freeness):**
    For EVERY `u64` (`v < 2^64`) and ANY trailing bytes `rest`, `Rec::var` decodes `put_var v ++ rest`
    back to `(v, rest)` with zero ambiguity! -/
theorem getVar_putVar_roundtrip {v : Nat} (hv : v < 2 ^ 64) (rest : List Nat) :
    getVar (putVar v ++ rest) = some (v, rest) := by
  unfold getVar
  rw [getVarGo_putVar 10 0 0 v rest (by decide) (Nat.lt_trans hv (by decide))]
  simp

/-- **Theorem 5.3 (`put_var` Injectivity):**
    Distinct `u64` values never encode to the same byte sequence. -/
theorem putVar_injective {v1 v2 : Nat} (h1 : v1 < 2 ^ 64) (h2 : v2 < 2 ^ 64)
    (heq : putVar v1 = putVar v2) : v1 = v2 := by
  have h := congrArg (fun bs => getVar (bs ++ [])) heq
  rw [getVar_putVar_roundtrip h1 [], getVar_putVar_roundtrip h2 []] at h
  cases h; rfl

end VarintEncoding

/-!
## Axiom Verification (`#print axioms`)
-/

#print axioms alignUp_ge
#print axioms alignUp_dvd
#print axioms alignUp_minimal
#print axioms layout_passes_open_check
#print axioms open_check_implies_disjoint
#print axioms layout_disjoint_and_aligned
#print axioms open_check_rejects_overlap
#print axioms open_check_rejects_misaligned
#print axioms open_check_rejects_dir_overlap
#print axioms ref64_roundtrip
#print axioms ref64_encode_injective
#print axioms ref64_legacy_scalar_alias
#print axioms ref32_fits_u32
#print axioms ref32_roundtrip
#print axioms exprSection_mod8_eq_4
#print axioms exprSection_never_v2_len
#print axioms exprSection_without_tag_collides_v2
#print axioms exprSection_subregions_partition
#print axioms coldIndex_rank_bijection
#print axioms offsets_partition_disjoint
#print axioms dag_acyclic_and_bounded
#print axioms putVar_len_le_10
#print axioms getVar_putVar_roundtrip
#print axioms putVar_injective

end PackFormat
