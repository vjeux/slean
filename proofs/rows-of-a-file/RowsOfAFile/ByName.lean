import RowsOfAFile.Whole
import RowsOfAFile.Modules

/-!
# Modules by their names' hashes, and functions by their numbers

`modules_of`, `alike`, `module_of_function`, `function`, `functions_of` and `numbers_of_functions` of `read.rs`.
-/

namespace RowsOfAFile

open Out

/-! ## `modules_of`, `alike` -/

/-- An array of pairs as `u32_at` reads it: two words each. -/
def asWords (l : List (Nat × Nat)) : Words := ⟨2 * l.length, fun k => match l[k / 2]? with
  | some r => if k % 2 = 0 then r.1 else r.2
  | none => 0⟩

theorem asWords_get {l : List (Nat × Nat)} {i : Nat} {r : Nat × Nat} (h : l[i]? = some r) : (asWords l).get (2 * i) = ok r.1 ∧ (asWords l).get (2 * i + 1) = ok r.2 := by
  have lt := (List.getElem?_eq_some_iff.mp h).1
  unfold Words.get asWords
  simp only
  rw [ite_eq_left (by omega), ite_eq_left (by omega), show 2 * i / 2 = i by omega, show (2 * i + 1) / 2 = i by omega, h]
  simp only [show 2 * i % 2 = 0 by omega, show (2 * i + 1) % 2 = 1 by omega, ↓reduceIte, Nat.succ_ne_self, and_self]

/-- `Form::modules_of`: `byName` is the array of the front. -/
def modulesOf (byName : List (Nat × Nat)) (half : Nat) : Out (List Nat) := withHash (asWords byName) byName.length half

/-- **Whoever looks for a module by its name's hash gets each that has it.** (`by_name.sort_unstable()`.) -/
theorem modulesOf_is {byName : List (Nat × Nat)} (order : InOrder byName) (half : Nat) : modulesOf byName half = ok (having byName half) := withHash_is order fun _ _ => asWords_get

theorem modulesOf_calm (byName : List (Nat × Nat)) (half : Nat) : Calm (modulesOf byName half) := withHash_calm (Nat.le_refl _)

/-- `Form::alike`: the numbers of those that have the hash of the one before or of the one behind them. -/
def alike (byName : List (Nat × Nat)) : List Nat := (byName.zipIdx.filter fun x => (match x.2 with
    | 0 => false
    | k + 1 => (byName[k]?.map Prod.fst) == some x.1.1) || (byName[x.2 + 1]?.map Prod.fst) == some x.1.1).map fun x => x.1.2

/-- What's found by one hash are neighbours: from the first that has it on, as long as it's the same. -/
theorem takeSame_is {w : Words} {half n i : Nat} {l : List Nat} (h : takeSame w half n i = ok l) : ∀ (k : Nat) (v : Nat), l[k]? = some v → w.get (2 * (i + k)) = ok half ∧ w.get (2 * (i + k) + 1) = ok v ∧ k < n := by
  induction n generalizing i l with
  | zero => rw [takeSame] at h; cases h; simp
  | succ n ih =>
    rw [takeSame] at h
    obtain ⟨x, h1, h⟩ := then_ok.mp h
    split at h
    · next e =>
      obtain ⟨v, h2, h⟩ := then_ok.mp h
      obtain ⟨l', h3, h⟩ := then_ok.mp h
      cases h
      intro k u hu
      cases k with
      | zero => simp at hu; subst hu; rw [Nat.add_zero, h1, h2, e]; exact ⟨rfl, rfl, by omega⟩
      | succ k =>
        have := ih h3 k u (by simpa using hu)
        rw [show i + 1 + k = i + (k + 1) by omega] at this
        exact ⟨this.1, this.2.1, by omega⟩
    · cases h; simp

/-- **Whatever a file is, where one hash finds two modules, each of them is among those that are looked at (`alike`):** so no two of one name are found by it unseen (`of_one_name`). -/
theorem found_together {byName : List (Nat × Nat)} {half : Nat} {l : List Nat} (h : modulesOf byName half = ok l) (two : 2 ≤ l.length) : ∀ v ∈ l, v ∈ alike byName := by
  intro v hv
  unfold modulesOf withHash at h
  obtain ⟨first, -, h⟩ := then_ok.mp h
  obtain ⟨k, hk⟩ := List.getElem?_of_mem hv
  have at_ : ∀ k v, l[k]? = some v → byName[first + k]? = some (half, v) := fun k v hk => by
    obtain ⟨h1, h2, h3⟩ := takeSame_is h k v hk
    have lt : first + k < byName.length := by omega
    have hq : byName[first + k]? = some byName[first + k] := List.getElem?_eq_getElem lt
    obtain ⟨g1, g2⟩ := asWords_get hq
    rw [g1] at h1; rw [g2] at h2
    rw [hq, ← Out.ok.inj h1, ← Out.ok.inj h2]
  have mine := at_ k v hk
  have lt := (List.getElem?_eq_some_iff.mp hk).1
  unfold alike
  refine List.mem_map.mpr ⟨((half, v), first + k), List.mem_filter.mpr ⟨?_, ?_⟩, rfl⟩
  · rw [List.mem_iff_getElem?]
    exact ⟨first + k, by rw [List.getElem?_zipIdx, mine]; simp⟩
  · by_cases z : k = 0
    · -- the one behind it has it, too
      have hq : l[k + 1]? = some l[1] := by subst z; exact List.getElem?_eq_getElem (by omega)
      have := at_ _ _ hq
      rw [← Nat.add_assoc] at this
      simp [this]
    · have lt' : k - 1 < l.length := by omega
      have := at_ (k - 1) _ (List.getElem?_eq_getElem lt')
      rw [show first + k = first + (k - 1) + 1 by omega]
      simp [this]

/-! ## `function` -/

/-- `Form::module_of_function`: the module of the function `n`, of `count`. (`module::FUNCTIONS` is 14.) -/
def moduleOfFunction (mods : List (List Nat)) (count n : Nat) : Out Nat := do
  let k ← partition (fun i => do ok (decide ((← moduleWord mods i 14) ≤ n))) 0 mods.length
  if k = 0 ∨ n ≥ count then no else ok (k - 1)

/-- `Form::function`: `n` is the function's number, of `count`; given back are its module, and its place among that one's functions. -/
def functionOf (mods : List (List Nat)) (count n : Nat) : Out (Nat × Nat) := do
  let of ← moduleOfFunction mods count n
  let first ← moduleWord mods of 14
  ok (of, ← sub n first)

/-- What `Form::functions_of` hands on: the value that is the entries of the module's code. (`FLAGS` is 1, `IS_MODULE` 1, `ENTRIES` 8, `CODE` 11.) -/
def codeOf (mods : List (List Nat)) (m : Nat) : Out Nat := do
  let flags ← moduleWord mods m 1
  moduleWord mods m (if flags &&& 1 ≠ 0 then 12 else 8)

/-- `Form::numbers_of_functions`: from the first number of the module's functions to the next one's. -/
def numbersOfFunctions (mods : List (List Nat)) (count m : Nat) : Out (Nat × Nat) := do
  let from_ ← moduleWord mods m 14
  let to ← (if m + 1 < mods.length then moduleWord mods (m + 1) 14 else ok count)
  ok (from_, to)

theorem moduleWord_calm {mods : List (List Nat)} (h : ∀ m ∈ mods, m.length = 16) {m i : Nat} (hm : m < mods.length) (hi : i < 16) : ∃ v, moduleWord mods m i = ok v := by
  have hq : mods[m]? = some mods[m] := List.getElem?_eq_getElem hm
  have lt : i < mods[m].length := by rw [h _ (List.getElem_mem hm)]; exact hi
  unfold moduleWord
  rw [idx_is hq]
  exact ⟨_, idx_is (List.getElem?_eq_getElem lt)⟩

/-- **Whatever a file is, asking where a function is never panics,** and the module that's given is there. -/
theorem functionOf_calm {mods : List (List Nat)} (h : ∀ m ∈ mods, m.length = 16) (count n : Nat) : Calm (functionOf mods count n) ∧ ∀ r, functionOf mods count n = ok r → r.1 < mods.length ∧ n < count ∧ Calm (codeOf mods r.1) := by
  obtain ⟨c, k⟩ := partition_ok (is := fun i => do ok (decide ((← moduleWord mods i 14) ≤ n))) (from_ := 0) (to := mods.length) fun i hi => by
    obtain ⟨v, e⟩ := moduleWord_calm h hi (i := 14) (by decide)
    rw [e]; exact calm_ok _
  have one : Calm (moduleOfFunction mods count n) ∧ ∀ of, moduleOfFunction mods count n = ok of → of < mods.length ∧ n < count ∧ ∃ first, moduleWord mods of 14 = ok first ∧ first ≤ n := by
    unfold moduleOfFunction
    refine ⟨calm_then c fun p _ => by split; exact calm_no; exact calm_ok _, fun of hof => ?_⟩
    obtain ⟨p, hp, hof⟩ := then_ok.mp hof
    obtain ⟨-, k2, k3⟩ := k p hp
    split at hof
    · cases hof
    · next z =>
      cases hof
      have hm : p - 1 < mods.length := by omega
      obtain ⟨first, e2⟩ := moduleWord_calm h hm (i := 14) (by decide)
      refine ⟨hm, by omega, first, e2, ?_⟩
      rcases k3 with g | g
      · omega
      · rw [e2] at g; simpa using Out.ok.inj g
  unfold functionOf
  constructor
  · refine calm_then one.1 fun of hof => ?_
    obtain ⟨-, -, first, e, le⟩ := one.2 of hof
    rw [e]
    simp only [ok_then]
    rw [sub_is le]; exact calm_ok _
  · intro r hr
    obtain ⟨of, hof, hr⟩ := then_ok.mp hr
    obtain ⟨h1, h2, first, e, le⟩ := one.2 of hof
    rw [e] at hr
    simp only [ok_then] at hr
    rw [sub_is le] at hr
    cases hr
    refine ⟨h1, h2, ?_⟩
    obtain ⟨flags, e1⟩ := moduleWord_calm h h1 (i := 1) (by decide)
    obtain ⟨code, e3⟩ := moduleWord_calm h h1 (i := if flags &&& 1 ≠ 0 then 12 else 8) (by split <;> decide)
    unfold codeOf
    rw [e1]
    simp only [ok_then]
    rw [e3]; exact calm_ok _

/-- **A function is of the module whose functions begin at or before its number, as the next one's don't,** and as far behind the first of these. -/
theorem functionOf_is {mods : List (List Nat)} {count n m first : Nat} {row : List Nat} (rising : ∀ i k x y, i ≤ k → moduleWord mods i 14 = ok x → moduleWord mods k 14 = ok y → x ≤ y) (h : ∀ m ∈ mods, m.length = 16) (hm : mods[m]? = some row) (h14 : row[14]? = some first)
    (low : first ≤ n) (high : ∀ y, moduleWord mods (m + 1) 14 = ok y → n < y) (there : n < count) : functionOf mods count n = ok (m, n - first) := by
  have lt := (List.getElem?_eq_some_iff.mp hm).1
  have word : moduleWord mods m 14 = ok first := by unfold moduleWord; rw [idx_is hm]; exact idx_is h14
  have part : partition (fun i => do ok (decide ((← moduleWord mods i 14) ≤ n))) 0 mods.length = ok (m + 1) := by
    refine partition_is (fun i _ hi => ?_) (Nat.zero_le _) (by omega)
    obtain ⟨v, e⟩ := moduleWord_calm h hi (i := 14) (by decide)
    rw [e]
    simp only [ok_then]
    congr 1
    apply decide_eq_decide.mpr
    constructor
    · intro le
      rcases Nat.lt_or_ge m i with g | g
      · have hi' : m + 1 < mods.length := by omega
        obtain ⟨y, e'⟩ := moduleWord_calm h hi' (i := 14) (by decide)
        have := rising (m + 1) i y v g e' e
        have := high y e'
        omega
      · omega
    · intro g
      have := rising i m v first (by omega) e word
      omega
  unfold functionOf moduleOfFunction
  rw [part]
  simp only [ok_then]
  rw [ite_eq_right (by omega), Nat.add_sub_cancel]
  simp only [ok_then]
  rw [word]
  simp only [ok_then]
  rw [sub_is low]
  rfl

/-- **Whoever opens what `of_rows` wrote and looks for a module by its name's hash gets each that has it.** -/
theorem each_module_is_found {hash : Bytes → Bytes} {g : Given} {s : Content} {file : Bytes} (hashed : ∀ x, (hash x).length = 32) (right : g.Right s) (h : ofRows hash g s = ok file) (behind : Bytes) :
    ∃ k, openFile hash g.number (file ++ behind) = ok k ∧ ∀ half, modulesOf k.byName half = ok (having g.rest.byName half) := by
  obtain ⟨k, e, names, -⟩ := what_is_written_is_opened hashed right h behind
  exact ⟨k, e, fun half => by rw [names]; exact modulesOf_is right.byName.1 half⟩

end RowsOfAFile
