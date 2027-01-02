import Std.Data.HashMap.Lemmas

/-!
# The copies of functions that an import's modules have, by what each was made for (spec 017 FR101)

`specCacheExt`'s state is a map from a call's key to the copy of a function that the specializer made for it. Lean makes the map at the import, of all entries of all modules, one `insert` after the other. slean makes
it when somebody reads it (`proofs/StatesMadeWhenAsked.lean`), and answers a question about one key without it. This file proves that both are Lean's:

* `a_copy_is_leans`: the copy that's found for a key is the one that Lean's map has by it, and where none is found that map has none. Only keys that look like the one that's asked for are gone through (`outline`), and of these
  only those with its hash. These are compared with one another, by the rows of their files, and the last one alone with the key that's asked for. Where two of them aren't the same key nothing is said, and the map is asked.
* `the_table_is_leans`: the map has Lean's buckets, in each the same entries in the same order, the same number of buckets and of entries: whatever the keys are, and however many have one hash. It's made by numbers
  (`slean_base::buckets::Numbered`), and no cell of it is made twice.
* `by_the_first`: whether two keys with one hash are the same is mostly said by whether each is the same as the first one with that hash, which all threads find out at once beforehand. It's the same answer, whichever one
  that first is.

A key is any `K` here, with `==` as Lean has it for expressions (`Expr.eqv`), and its hash. What's asked of these two is what Lean's map asks, too: `==` is an equivalence, and two that are the same have one hash.

## What it takes for granted, and who sees to that

* **Keys that are the same have the same outline**: `outline_same` of `proofs/SameByRows.lean`. That `Copied::has_key_of` is `==`, asked of the rows, is proved there, too.
* **The hash is `Expr.hash`**, read in the object or worked out of the rows by the function that makes the object (`Known` of `proofs/PagesMadeWhenRead.lean`).
* **Half a hash says in which bucket an entry is**, for as many buckets as there can be: `of_short` of `proofs/NamesInCommon.lean`. `bucket n h` is that here.
* **The entries** are in the order of the modules, and each module's in the order of its array, whoever reads which of them (`Imported::all`: `desks::each` gives what each thread has in the order of the pieces). An entry
  whose key is a projection stands for several (`Kept::found_by`), as `addEntry` has it.
* `Table.insert` is `Std.HashMap.insert` (`Std.DHashMap.Internal.Raw₀.insert`, `expandIfNecessary`, `expand`), written down for lists. `Controls` holds it against the map itself. And `SLEAN_DEBUG=recheck` makes Lean's map by
  Lean's own steps and compares the objects, for each question and for the whole.

| here | in the code | as read |
|---|---|---|
| `Found.copy`: those with the outline, in their order | `ports/slean-tables/src/copies.rs` `Imported::alike` | `378077e0` |
| `Found.copy`: those of them with the hash; the last one | `ports/slean-tables/src/copies.rs` `Imported::copy` | `f60f7ef2` |
| who asks that | `ports/slean-tables/src/copies.rs` `Imported::find` | `1fa03b63` |
| `all`: the entries, in their order | `ports/slean-tables/src/copies.rs` `Imported::all` | `f0e8af4e` |
| the same: what each stands for | `ports/slean-tables/src/copies.rs` `Copied::all` | `23a3d132` |
| the same, for Lean's own map: `addEntry` | `ports/slean-tables/src/copies.rs` `add_entry` | `b7549f0d` |
| the same | `ports/slean-tables/src/copies.rs` `Kept::found_by` | `e0228e9e` |
| `hash` | `ports/slean-tables/src/copies.rs` `Copied::hash` | `19c224bc` |
| `Ours.add`, `isSame`, `first`; `cells` | `ports/slean-tables/src/copies.rs` `Imported::table` | `3c51b791` |
| `Ours.add`: the one that's there | `engines/slean-base/src/buckets.rs` `Numbered::find` | `a46b712e` |
| `Table.add`, `Table.grow`, `Table.expand` | `engines/slean-base/src/buckets.rs` `Numbered::add` | `8c45efb5` |
| `Table.put` | `engines/slean-base/src/buckets.rs` `Numbered::put` | `29a0206f` |
| `Table.lists`, from the first one on | `engines/slean-base/src/buckets.rs` `Numbered::from` | `51cdd2e1` |
| `Table.grow`: when | `engines/slean-base/src/buckets.rs` `Buckets::hold` | `f5e43e98` |
| the same | `engines/slean-base/src/buckets.rs` `needed` | `fb53f1de` |
-/

namespace CopiesByTheirKeys

/-! ## One copy -/

namespace Found

variable {K V O : Type} [BEq K] [Hashable K]

/-- Lean's map: one `insert` after the other. -/
def leans (all : List (K × V)) : Std.HashMap K V := all.foldl (fun m e => m.insert e.1 e.2) {}

/-- What it has for a key: the key that it holds, which is another object than the one that's asked for, and the value. -/
def has (m : Std.HashMap K V) (key : K) : Option (K × V) := match m.getKey? key, m[key]? with
  | some k, some v => some (k, v)
  | _, _ => none

/-- What slean finds: of those with the key's outline and its hash the last one, if it has the key, and all of them one. `none`: nothing is said. -/
def copy [DecidableEq O] (outline : K → O) (all : List (K × V)) (key : K) : Option (Option (K × V)) :=
  let its := (all.filter fun e => outline e.1 = outline key).filter fun e => hash e.1 = hash key
  match its.getLast? with
  | none => some none
  | some last => if its.all (·.1 == last.1) then some (if last.1 == key then some last else none) else none

variable [EquivBEq K] [LawfulHashable K]

/-- Of the entries with one key Lean's map has the last one: its key, and its value. -/
theorem leans_has (all : List (K × V)) (key : K) : has (leans all) key = (all.filter (·.1 == key)).getLast? := by
  suffices ∀ l : List (K × V), has (leans l.reverse) key = (l.reverse.filter (·.1 == key)).getLast? by
    have := this all.reverse; rwa [List.reverse_reverse] at this
  intro l
  induction l with
  | nil => simp [leans, has]
  | cons e l ih =>
    have step : leans (e :: l).reverse = (leans l.reverse).insert e.1 e.2 := by simp [leans, List.foldl_append]
    rw [step, List.reverse_cons, List.filter_append, List.getLast?_append]
    cases c : e.1 == key with
    | true => simp only [has, Std.HashMap.getKey?_insert, Std.HashMap.getElem?_insert, c, ↓reduceIte, List.filter_cons_of_pos, List.filter_nil, List.getLast?_singleton, Option.some_or]
    | false =>
      simp only [has, Std.HashMap.getKey?_insert, Std.HashMap.getElem?_insert, c, Bool.false_eq_true, ↓reduceIte, not_false_eq_true, List.filter_cons_of_neg, List.filter_nil, List.getLast?_nil,
        Option.none_or]
      exact ih

/-- **Theorem.** What's found for a key is what Lean's map has for it. -/
theorem a_copy_is_leans [DecidableEq O] {outline : K → O} (alike : ∀ a b : K, (a == b) = true → outline a = outline b) (all : List (K × V)) (key : K)
    {found : Option (K × V)} (h : copy outline all key = some found) : found = has (leans all) key := by
  rw [leans_has]
  simp only [copy, List.filter_filter] at h
  -- (those with the key are among those that are gone through)
  have those : (all.filter (·.1 == key)) = (all.filter fun e => decide (hash e.1 = hash key) && decide (outline e.1 = outline key)).filter (·.1 == key) := by
    rw [List.filter_filter]
    refine List.filter_congr fun e _ => ?_
    by_cases c : e.1 == key
    · simp [c, hash_eq c, alike _ _ c]
    · simp [c]
  split at h
  · rename_i none
    cases h
    rw [List.getLast?_eq_none_iff] at none
    rw [those, none]; rfl
  · rename_i last is
    split at h
    · rename_i every
      have every := List.all_eq_true.mp every
      cases c : last.1 == key with
      | true =>
        simp only [c, ↓reduceIte, Option.some.injEq] at h
        rw [those, List.filter_eq_self.mpr (fun e he => BEq.trans (every e he) c), is, h]
      | false =>
        simp only [c, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at h
        rw [those, List.filter_eq_nil_iff.mpr (fun e he q => by rw [BEq.trans (BEq.symm (every e he)) q] at c; cases c), ← h]; rfl
    · cases h

end Found

/-! ## The whole table -/

/-- A map's buckets, each with its entries, the first one first. -/
structure Table (E : Type) where
  count : Nat
  lists : Nat → List E
  size : Nat

namespace Table

variable {E : Type} (bucket : Nat → E → Nat)

/-- `e` comes first in its bucket (`reinsertAux`). -/
def put (t : Table E) (e : E) : Table E := ⟨t.count, fun i => if bucket t.count e == i then e :: t.lists i else t.lists i, t.size⟩

/-- `expand`: twice as many buckets get all entries, bucket after bucket, each from its first entry on. -/
def expand (t : Table E) : Table E := (List.range t.count).foldl (fun new i => (t.lists i).foldl (put bucket) new) ⟨2 * t.count, fun _ => [], t.size⟩

/-- `expandIfNecessary`: three entries to four buckets at most. -/
def grow (t : Table E) : Table E := if t.size + t.size / 3 ≤ t.count then t else t.expand bucket

/-- One more entry. -/
def add (t : Table E) (e : E) : Table E := grow bucket ⟨t.count, (t.put bucket e).lists, t.size + 1⟩

/-- `{}`: sixteen buckets. -/
def none : Table E := ⟨16, fun _ => [], 0⟩

/-- The same buckets with other things in them. -/
def map {F : Type} (f : E → F) (t : Table E) : Table F := ⟨t.count, fun i => (t.lists i).map f, t.size⟩

end Table

/-- `f`, but `b` at `a`. -/
def upd {β : Type} (f : Nat → β) (a : Nat) (b : β) : Nat → β := fun x => if x = a then b else f x
theorem upd_same {β : Type} (f : Nat → β) (a : Nat) (b : β) : upd f a b a = b := by simp [upd]
theorem upd_other {β : Type} (f : Nat → β) {a x : Nat} (b : β) (h : x ≠ a) : upd f a b x = f x := by simp [upd, h]

section
variable {K V H : Type} (same : K → K → Bool) (short : K → H) (bucket : Nat → H → Nat)

/-- `AssocList.replace`: the first one with the key goes, with its key, and the new one is there. -/
def replace (e : K × V) : List (K × V) → List (K × V)
  | [] => []
  | x :: l => if same x.1 e.1 then e :: l else x :: replace e l

/-- Lean's `insert`. -/
def Table.insert (m : Table (K × V)) (e : K × V) : Table (K × V) :=
  if (m.lists (bucket m.count (short e.1))).any (same ·.1 e.1) then
    ⟨m.count, fun j => if bucket m.count (short e.1) == j then replace same e (m.lists j) else m.lists j, m.size⟩
  else m.add (fun n e => bucket n (short e.1)) e

/-- slean's: the table has the entries' numbers, with the hash that each came with (`Numbered`); beside it is which entry a number stands for. -/
structure Ours (K V H : Type) where
  table : Table Nat
  hashes : Nat → H
  its : Nat → K × V

def Ours.add [DecidableEq H] (o : Ours K V H) (e : K × V) : Ours K V H :=
  match (o.table.lists (bucket o.table.count (short e.1))).find? fun n => decide (o.hashes n = short e.1) && same (o.its n).1 e.1 with
  | some n => ⟨o.table, o.hashes, upd o.its n e⟩
  | none =>
    ⟨o.table.add (fun count n => bucket count (upd o.hashes o.table.size (short e.1) n)) o.table.size, upd o.hashes o.table.size (short e.1), upd o.its o.table.size e⟩

/-- What each bucket gets in the end: a cell for each of its numbers. -/
def Ours.cells (o : Ours K V H) : Table (K × V) := o.table.map o.its

end

/-! ### What a table has after it has grown -/

section
variable {E F : Type} {b : Nat → E → Nat}

theorem fold_put (l : List E) : ∀ t : Table E, l.foldl (Table.put b) t = ⟨t.count, fun i => (l.filter fun e => b t.count e == i).reverse ++ t.lists i, t.size⟩ := by
  induction l with
  | nil => intro t; rfl
  | cons e l ih =>
    intro t
    rw [List.foldl_cons, ih]
    simp only [Table.put, Table.mk.injEq, and_true, true_and]
    funext i
    cases c : b t.count e == i <;> simp [c]

theorem expand_is (t : Table E) : t.expand b = ⟨2 * t.count, fun i => (((List.range t.count).flatMap t.lists).filter fun e => b (2 * t.count) e == i).reverse, t.size⟩ := by
  have all (l : List Nat) : ∀ u : Table E, l.foldl (fun new i => (t.lists i).foldl (Table.put b) new) u = (l.flatMap t.lists).foldl (Table.put b) u := by
    induction l with
    | nil => intro u; rfl
    | cons i l ih => intro u; rw [List.foldl_cons, ih, List.flatMap_cons, List.foldl_append]
  rw [Table.expand, all, fold_put]
  simp

/-- A table of numbers and one of entries grow alike. -/
theorem map_expand {f : E → F} {c : Nat → F → Nat} {t : Table E} (alike : ∀ i, ∀ e ∈ t.lists i, c (2 * t.count) (f e) = b (2 * t.count) e) : (t.map f).expand c = (t.expand b).map f := by
  rw [expand_is, expand_is]
  simp only [Table.map, Table.mk.injEq, and_true, true_and]
  funext i
  rw [← List.map_flatMap, List.filter_map, List.map_reverse]
  congr 2
  refine List.filter_congr fun e he => ?_
  obtain ⟨k, -, hk⟩ := List.mem_flatMap.mp he
  simp [alike k e hk]

end

section
variable {K V H : Type} {same : K → K → Bool} {short : K → H} {bucket : Nat → H → Nat}

/-- What holds after each entry: each number is once in the table, in its bucket, with the hash of the entry that it stands for. -/
structure Good (bucket : Nat → H → Nat) (short : K → H) (o : Ours K V H) : Prop where
  some : 0 < o.table.count
  there : ∀ i n, n ∈ o.table.lists i ↔ n < o.table.size ∧ bucket o.table.count (o.hashes n) = i
  once : ∀ i, (o.table.lists i).Nodup
  hashes : ∀ n, n < o.table.size → o.hashes n = short (o.its n).1

theorem good_none (its : Nat → K × V) (hashes : Nat → H) : Good bucket short ⟨.none, hashes, its⟩ :=
  ⟨by simp [Table.none], by simp [Table.none], by simp [Table.none], by simp [Table.none]⟩

theorem good_expand {o : Ours K V H} (g : Good bucket short o) (lt : ∀ n h, 0 < n → bucket n h < n) :
    Good bucket short ⟨o.table.expand fun count n => bucket count (o.hashes n), o.hashes, o.its⟩ := by
  rw [expand_is]
  refine ⟨Nat.mul_pos (by decide) g.some, fun i n => ?_, fun i => ?_, g.hashes⟩
  · simp only [List.mem_reverse, List.mem_filter, List.mem_flatMap, List.mem_range, beq_iff_eq, g.there]
    constructor
    · rintro ⟨⟨_, _, l, _⟩, e⟩; exact ⟨l, e⟩
    · rintro ⟨l, e⟩; exact ⟨⟨_, lt _ _ g.some, l, rfl⟩, e⟩
  · refine List.pairwise_reverse.mpr (List.Pairwise.imp Ne.symm (List.Pairwise.filter _ ?_))
    refine List.pairwise_flatMap.mpr ⟨fun i _ => g.once i, ?_⟩
    refine List.Pairwise.imp (fun {i j} (ne : i ≠ j) x hx y hy e => ?_) List.nodup_range
    subst e
    exact ne (((g.there _ _).mp hx).2.symm.trans ((g.there _ _).mp hy).2)

/-- Where the first one with the key is taken out and the new one is put, among numbers that are there once. -/
theorem replace_is {its : Nat → K × V} {e : K × V} {n : Nat} : ∀ {l : List Nat}, l.Nodup → l.find? (fun n => same (its n).1 e.1) = some n →
    replace same e (l.map its) = l.map (upd its n e)
  | [], _, h => by simp at h
  | m :: l, once, h => by
    have once := List.nodup_cons.mp once
    simp only [List.map_cons, replace]
    cases c : same (its m).1 e.1 with
    | true =>
      simp only [List.find?_cons, c] at h; cases h
      simp only [↓reduceIte, upd_same, List.cons.injEq, true_and]
      exact (List.map_congr_left fun k hk => upd_other its e (fun q : k = n => once.1 (q ▸ hk))).symm
    | false =>
      simp only [List.find?_cons, c] at h
      have ne : m ≠ n := fun q => by
        have := List.find?_some h; rw [← q, c] at this; cases this
      simp only [Bool.false_eq_true, ↓reduceIte, upd_other _ _ ne, List.cons.injEq, true_and]
      exact replace_is once.2 h

/-- One more number, before the table grows: what holds holds on, and its cells are Lean's. -/
theorem put_right {o : Ours K V H} (g : Good bucket short o) (e : K × V) :
    let t : Table Nat := ⟨o.table.count, (o.table.put (fun count n => bucket count (upd o.hashes o.table.size (short e.1) n)) o.table.size).lists, o.table.size + 1⟩
    Good bucket short ⟨t, upd o.hashes o.table.size (short e.1), upd o.its o.table.size e⟩ ∧
      t.map (upd o.its o.table.size e) = ⟨o.table.count, (o.cells.put (fun count e => bucket count (short e.1)) e).lists, o.table.size + 1⟩ := by
  intro t
  have new (i : Nat) : o.table.size ∉ o.table.lists i := fun h => Nat.lt_irrefl _ ((g.there _ _).mp h).1
  have lists (i : Nat) : t.lists i = if bucket o.table.count (short e.1) == i then o.table.size :: o.table.lists i else o.table.lists i := by
    simp only [t, Table.put, upd_same]
  refine ⟨⟨g.some, fun i n => ?_, fun i => ?_, fun n hn => ?_⟩, ?_⟩
  · simp only [lists]
    by_cases c : n = o.table.size
    · subst c
      cases q : bucket o.table.count (short e.1) == i
      · simp only [Bool.false_eq_true, ↓reduceIte, new, upd_same, false_iff, not_and]
        exact fun _ => ne_of_beq_false q
      · simp [t, upd_same, eq_of_beq q]
    · have : n ∈ (if bucket o.table.count (short e.1) == i then o.table.size :: o.table.lists i else o.table.lists i) ↔ n ∈ o.table.lists i := by
        cases bucket o.table.count (short e.1) == i <;> simp [c]
      rw [this, g.there, upd_other _ _ c]
      exact and_congr_left fun _ => by simp only [t]; omega
  · simp only [lists]
    cases bucket o.table.count (short e.1) == i
    · exact g.once i
    · exact List.nodup_cons.mpr ⟨new i, g.once i⟩
  · by_cases c : n = o.table.size
    · subst c; simp only [upd_same]
    · simp only [upd_other _ _ c]; exact g.hashes n (by simp only [t] at hn; omega)
  · simp only [Table.map, Table.mk.injEq, lists]
    refine ⟨rfl, funext fun i => ?_, rfl⟩
    have rest : (o.table.lists i).map (upd o.its o.table.size e) = (o.table.lists i).map o.its := List.map_congr_left fun n hn => upd_other _ _ fun c => new i (c ▸ hn)
    simp only [Table.put, Ours.cells, Table.map]
    by_cases q : bucket o.table.count (short e.1) = i <;> simp [q, upd_same, rest]

/-- **One entry after the other, slean's table has the cells of Lean's.** -/
theorem add_right [DecidableEq H] (alike : ∀ a b, same a b = true → short a = short b) (lt : ∀ n h, 0 < n → bucket n h < n) {o : Ours K V H} (g : Good bucket short o) (e : K × V) :
    Good bucket short (o.add same short bucket e) ∧ (o.add same short bucket e).cells = o.cells.insert same short bucket e := by
  -- (the hash says nothing that the key doesn't)
  have finds : ∀ l : List Nat, (∀ n ∈ l, n < o.table.size) →
      l.find? (fun n => decide (o.hashes n = short e.1) && same (o.its n).1 e.1) = l.find? (fun n => same (o.its n).1 e.1) := by
    intro l
    induction l with
    | nil => intro _; rfl
    | cons n l ih =>
      intro h
      have : (decide (o.hashes n = short e.1) && same (o.its n).1 e.1) = same (o.its n).1 e.1 := by
        cases c : same (o.its n).1 e.1 with
        | false => simp
        | true => simp [g.hashes _ (h n (by simp)), alike _ _ c]
      simp only [List.find?_cons, this, ih fun m hm => h m (by simp [hm])]
  have finds := finds (o.table.lists (bucket o.table.count (short e.1))) fun n hn => ((g.there _ _).mp hn).1
  have isThere : ((o.cells.lists (bucket o.cells.count (short e.1))).any (same ·.1 e.1)) =
      ((o.table.lists (bucket o.table.count (short e.1))).find? (fun n => same (o.its n).1 e.1)).isSome := by
    rw [Bool.eq_iff_iff]
    simp [Ours.cells, Table.map, List.find?_isSome]
  simp only [Ours.add, Table.insert, finds, isThere]
  cases found : (o.table.lists (bucket o.table.count (short e.1))).find? (fun n => same (o.its n).1 e.1) with
  | some n =>
    have here := (g.there _ _).mp (List.mem_of_find?_eq_some found)
    have is := List.find?_some found
    refine ⟨⟨g.some, g.there, g.once, fun m hm => ?_⟩, ?_⟩
    · by_cases c : m = n
      · subst c; simp only [upd_same]; rw [g.hashes _ hm]; exact alike _ _ is
      · simp only [upd_other _ _ c]; exact g.hashes m hm
    · simp only [Option.isSome_some, ↓reduceIte, Ours.cells, Table.map, Table.mk.injEq, and_true, true_and]
      funext j
      by_cases q : bucket o.table.count (short e.1) = j
      · subst q
        simp only [BEq.rfl, ↓reduceIte]
        exact (replace_is (g.once _) found).symm
      · simp only [beq_iff_eq, q, ↓reduceIte]
        exact List.map_congr_left fun m hm => upd_other _ _ fun c => q (by subst c; exact here.2.symm.trans ((g.there _ _).mp hm).2)
  | none =>
    simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte, Table.add, Table.grow, show o.cells.size = o.table.size from rfl, show o.cells.count = o.table.count from rfl]
    have put := put_right g e
    by_cases c : o.table.size + 1 + (o.table.size + 1) / 3 ≤ o.table.count
    · simp only [c, ↓reduceIte]
      exact put
    · simp only [c, ↓reduceIte]
      refine ⟨good_expand put.1 lt, ?_⟩
      rw [← put.2]
      refine (map_expand fun i n hn => ?_).symm
      rw [← put.1.hashes n ((put.1.there _ _).mp hn).1]

/-- **Theorem.** All entries, one after the other: each bucket has the cells of Lean's, in the same order, there are as many buckets, and as many entries. -/
theorem the_table_is_leans [DecidableEq H] (alike : ∀ a b, same a b = true → short a = short b) (lt : ∀ n h, 0 < n → bucket n h < n) (its : Nat → K × V) (hashes : Nat → H) (all : List (K × V)) :
    (all.foldl (Ours.add same short bucket) ⟨.none, hashes, its⟩).cells = all.foldl (Table.insert same short bucket) .none := by
  suffices ∀ o : Ours K V H, Good bucket short o → (all.foldl (Ours.add same short bucket) o).cells = all.foldl (Table.insert same short bucket) o.cells from
    this _ (good_none its hashes)
  induction all with
  | nil => exact fun _ _ => rfl
  | cons e all ih =>
    intro o g
    have step := add_right alike lt g e
    rw [List.foldl_cons, List.foldl_cons, ih _ step.1, step.2]

/-! ### Whether two keys are the same, by the first one with their hash -/

/-- `first k`: the first key with `k`'s hash, or whichever. Where one of the two is the same as that, the other one's being so or not says it all. -/
def isSame (same : K → K → Bool) (first : K → K) [DecidableEq K] (a b : K) : Bool :=
  if first a = first b ∧ (same (first a) a || same (first b) b) = true then same (first a) a == same (first b) b else same a b

theorem by_the_first [DecidableEq K] (first : K → K) (symm : ∀ a b, same a b = true → same b a = true)
    (trans : ∀ a b c, same a b = true → same b c = true → same a c = true) (a b : K) : isSame same first a b = same a b := by
  simp only [isSame]
  split
  · rename_i h
    obtain ⟨e, h⟩ := h
    rw [← e] at h ⊢
    cases x : same (first a) a <;> cases y : same (first a) b <;> simp only [x, y, Bool.or_self, Bool.false_eq_true] at h
    · cases z : same a b with
      | false => rfl
      | true => rw [trans _ _ _ y (symm _ _ z)] at x; cases x
    · cases z : same a b with
      | false => rfl
      | true => rw [trans _ _ _ x z] at y; cases y
    · rw [trans _ _ _ (symm _ _ x) y]; rfl
  · rfl

end

/-! ## Controls -/

namespace Controls

/-- A key, in whichever form. Each three keys have one hash. -/
structure Key where
  n : Nat
  form : Nat
deriving Repr

instance : BEq Key := ⟨fun a b => a.n == b.n⟩
instance : Hashable Key := ⟨fun k => hash (k.n / 3)⟩

/-- Its bucket, as Lean's map has it. -/
def bucket (count : Nat) (h : UInt64) : Nat := if c : 0 < count then (Std.DHashMap.Internal.mkIdx count c h).1.toNat else 0

def lists (t : Table (Key × Nat)) : List (List (Nat × Nat × Nat)) := (List.range t.count).map fun i => (t.lists i).map fun (k, v) => (k.n, k.form, v)

/-- The buckets of Lean's own map. -/
def own (m : Std.HashMap Key Nat) : List (List (Nat × Nat × Nat)) := m.inner.inner.buckets.toList.map fun l => l.toList.map fun ⟨k, v⟩ => (k.n, k.form, v)

/-- 1,000 entries; each key three times, each time in another form. -/
def many : List (Key × Nat) := (List.range 1000).map fun i => (⟨i * 7 % 334, i / 334⟩, i)

-- `Table.insert` is the map's own `insert`: the same buckets, each with the same entries in the same order.
#guard lists (many.foldl (Table.insert (· == ·) hash bucket) .none) = own (many.foldl (fun m e => m.insert e.1 e.2) {})
-- And so after each of the first 60, keys with one hash among them, while it grows from its first buckets on.
def close : List (Key × Nat) := (List.range 60).map fun i => (⟨i * 5 % 48, i / 48⟩, i)
#guard (List.range 61).all fun n => lists ((close.take n).foldl (Table.insert (· == ·) hash bucket) .none) = own ((close.take n).foldl (fun m e => m.insert e.1 e.2) {})
#guard (many.foldl (Table.insert (· == ·) hash bucket) .none).size = 334
#guard (many.foldl (fun (m : Std.HashMap Key Nat) e => m.insert e.1 e.2) {}).size = 334
#guard (many.foldl (Table.insert (· == ·) hash bucket) .none).count = 512

/-- Where the entry that's there kept its key, whoever asks for one would be given another object: Lean's has the last one's. -/
def keeps (t : Table (Key × Nat)) (e : Key × Nat) : Table (Key × Nat) :=
  if (t.lists (bucket t.count (hash e.1))).any (·.1 == e.1) then ⟨t.count, fun j => (t.lists j).map fun x => if x.1 == e.1 then (x.1, e.2) else x, t.size⟩
  else t.add (fun n e => bucket n (hash e.1)) e
#guard lists (many.foldl keeps .none) ≠ own (many.foldl (fun m e => m.insert e.1 e.2) {})

-- Keys with one hash that aren't the same: then nothing is said, and the map is asked.
#guard (Found.copy (fun _ => ()) many ⟨5, 0⟩).isNone
-- Where the outline tells them apart, it's said, and it's what the map has.
#guard ((Found.copy Key.n many ⟨5, 0⟩).map (·.map fun e => (e.1.form, e.2))) = some ((Found.has (Found.leans many) ⟨5, 0⟩).map fun e => (e.1.form, e.2))
#guard (Found.copy Key.n many ⟨5, 0⟩).join.isSome

/-- **An outline that tells two forms of one key apart finds none, or another one.** -/
example : Found.copy (fun k : Key => k.form) [(⟨1, 0⟩, 5)] ⟨1, 1⟩ = some none ∧ (Found.has (Found.leans [((⟨1, 0⟩ : Key), 5)]) ⟨1, 1⟩).isSome := by
  refine ⟨rfl, ?_⟩
  have : EquivBEq Key := { rfl := fun {a} => beq_self_eq_true a.n, symm := fun h => by simpa [BEq.beq, eq_comm] using h, trans := fun h h' => by simp_all [BEq.beq] }
  have : LawfulHashable Key := ⟨fun a b h => congrArg (fun n => hash (n / 3)) (eq_of_beq (show (a.n == b.n) = true from h))⟩
  rw [Found.leans_has]; rfl

end Controls

end CopiesByTheirKeys

#print axioms CopiesByTheirKeys.Found.a_copy_is_leans
#print axioms CopiesByTheirKeys.the_table_is_leans
#print axioms CopiesByTheirKeys.by_the_first
