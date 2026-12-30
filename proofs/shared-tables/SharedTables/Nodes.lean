import Lean.Data.PersistentHashMap
/-! # A node of Lean's persistent hash map goes by those keys alone whose hash begins with its digits, and a map can be made out of another one

A file's tables of `simp`'s lemmas and of the instances are maps by a first key, with a tree below each (`KeyTrees.lean`), and maps of names (spec 012 FR5). A file takes the table of the
running file that's most like it and makes only what's different (`ports/slean-tables`). It has to be the table that Lean's import would have made, object for object, since everybody can
see who goes through it.

A map has a node for each beginning of the keys' hashes, of 32 slots, one for the next digit. A slot is empty, has one key, or a node of its own; and as long as there are fewer than
four keys in one that's a list of them, in an order that everybody can see who goes through the map.

* `run_eq`: what's there after any `insert`s and `alter`s goes by **one list of the keys**, each once, with its value. `insert` writes over a key where it stands. **`alter` takes it out
  and puts it at the end.** (The trees are filed by `alter`, the names of lemmas and of instances by `insert`.)
* `by_digits`: so a node is what those steps alone make whose keys' hashes begin with its digits, in their order. That's so at each depth.
* `made_anew`: and a table of trees that was filed by `alter` is the same if each first key is inserted once, with its tree, **in the order of the first keys' last entries**.
* `value`: that tree is made of the first key's own entries, in their order.
* `bug_by_the_first_entry`: by their first ones it's another table.
* **`exch_is`, `root_exch_is`: the map of a file with the keys `A`, with what's said to be different (`Says`), is the one that a file with the keys `B` has.** `turn` says which insert a key
  is there by in the new file. What the changes don't name stays as it was, so they have to name every key that's in only one of the two, or with another value, and in each list that
  no change goes to the keys have to stand in the new file's order (`InOrder`).
* `bug_not_in_order`: with a list that stands otherwise, and isn't named, it's another map.

**Taken for granted:** keys that are `==` have one hash. Of the code: that `Import::changed` names all that `Says` and `InOrder` ask for. (`differ`: the modules that only one of the two files has, whole.
Of the others, `moved` are those that aren't in one order with the rest in both files; only what these have can stand elsewhere. `overtaken` asks for each of their keys whether another one that may
share a list with it, by the first three digits of its hash, stands on the other side of it now; `lists_at_the_top` names them all where a list may have keys with fewer digits in common.) `slean-tables`' tests
compare 3,600 such maps with the ones that Lean's inserts make one by one, 600 of them with keys that share lists deep down.

**Not covered: `erase`.** Up to Lean 4.36 a lemma that's added erases its converse (`←thm` and `thm`) from the names if that's there, which has another hash, and what it's unfolded by. The names of
one with such an entry are made in Lean's way, one by one (`Kind::takes_out`, `TakenOut.lean`), its trees as here. One with two modules whose entries are one array is made in Lean's way as a whole
(`Store::modules`).

| here | in the code | as read |
|---|---|---|
| `exch` for a node of slots | `engines/slean-rt/src/containers/phash_map.rs` `Exchange::entries` | `e7d0912f` |
| `exch` for one slot, `there`, `merge` | `engines/slean-rt/src/containers/phash_map.rs` `Exchange::slot` | `2ba2da48` |
| `slotOf`, `byTurn` | `engines/slean-rt/src/containers/phash_map.rs` `Exchange::list` | `8abf461e` |
| `few` | `engines/slean-rt/src/containers/phash_map.rs` `has_few` | `1fed7c5b` |
| `root_exch_is`: the first node | `engines/slean-rt/src/containers/phash_map.rs` `exchanged` | `a5e1a450` |
| `Says`, `InOrder` | `ports/slean-tables/src/lib.rs` `Import::changed` | `e32c9ae2` |
| `InOrder`: which modules | `ports/slean-tables/src/lib.rs` `moved` | `b9c596d2` |
| `InOrder`: which keys of theirs | `ports/slean-tables/src/lib.rs` `overtaken` | `518c3868` |
| `InOrder`: where a list is of two digits | `engines/slean-rt/src/containers/phash_map.rs` `lists_at_the_top` | `ad0d5c6e` |
| the changes of a map of names; `turn` by the first entry, as `insert` | `ports/slean-tables/src/lib.rs` `Import::map` | `cccdea03` |
| the changes of a table of trees; `turn` by the last entry, as `alter` | `ports/slean-tables/src/lib.rs` `Import::tree` | `3d466b6e` |
| `order_of_alters`: the last entry of each first key | `ports/slean-tables/src/lib.rs` `Lasts::of` | `537d7281` |
| each module at one place | `ports/slean-tables/src/lib.rs` `Store::modules` | `827c845d` |

The last lines here run Lean's own `insert` and `alter` beside this model. -/
namespace Nodes

variable {K V : Type} [BEq K]

/-- A step with the key `key`. -/
structure Op (K V : Type) where
  key : K
  /-- Its new value, from the one that it has. -/
  new : Option V → V
  /-- `alter`, else `insert`. -/
  alters : Bool

/-- What's in a slot: nothing, a key, or a node: a list of keys, or 32 slots. -/
inductive Slot (K V : Type) where
  | null
  | entry (k : K) (v : V)
  | collision (l : List (K × V))
  | entries (slots : Nat → Slot K V)

/-- What the step does to a list of keys. -/
def Op.on (o : Op K V) (l : List (K × V)) : List (K × V) := match l.find? (o.key == ·.1) with
  | none => l ++ [(o.key, o.new none)]
  | some e =>
    if o.alters then l.filter (fun e => !(o.key == e.1)) ++ [(o.key, o.new (some e.2))]
    else l.map fun e => if o.key == e.1 then (o.key, o.new (some e.2)) else e

def upd {β : Type} (f : Nat → β) (i : Nat) (b : β) : Nat → β := fun j => if j = i then b else f j

/-- The insert of a key with a value. -/
def ins (e : K × V) : Op K V := ⟨e.1, fun _ => e.2, false⟩

variable (digit : Nat → K → Nat)

/-- Lean's `insertAux` and `alterAux`. `n`: how many nodes there may be one below the other from here on (`maxDepth`), and `digit n`: the digit that the next one goes by. -/
def step : Nat → Op K V → Slot K V → Slot K V
  | _, o, .null => .entry o.key (o.new none)
  | _, o, .entry k v => if o.key == k then .entry o.key (o.new (some v)) else .collision [(k, v), (o.key, o.new none)]
  | 0, o, .collision l => .collision (o.on l)
  | n + 1, o, .collision l =>
    if l.any (o.key == ·.1) || l.length + 1 < 4 then .collision (o.on l) else
    .entries ((l ++ [(o.key, o.new none)]).foldl (fun s e => upd s (digit n e.1) (step n (ins e) (s (digit n e.1)))) fun _ => .null)
  | 0, _, .entries s => .entries s
  | n + 1, o, .entries s => .entries (upd s (digit n o.key) (step n o (s (digit n o.key))))

/-- What a list of keys looks like. -/
def canon : Nat → List (K × V) → Slot K V
  | _, [] => .null
  | _, [e] => .entry e.1 e.2
  | 0, l => .collision l
  | n + 1, l => if l.length < 4 then .collision l else .entries fun i => canon n (l.filter fun e => digit n e.1 = i)

def run (n : Nat) (ops : List (Op K V)) : Slot K V := ops.foldl (fun s o => step digit n o s) .null
/-- The keys with their values after these steps, in the order that counts. -/
def order (ops : List (Op K V)) : List (K × V) := ops.foldl (fun l o => o.on l) []

/-- No two of them are `==`. -/
def Distinct (l : List (K × V)) : Prop := l.Pairwise fun a b => (a.1 == b.1) = false

theorem ite_yes {α : Type} {c : Prop} [Decidable c] {a b : α} (h : c) : (if c then a else b) = a := by simp [h]
theorem ite_no {α : Type} {c : Prop} [Decidable c] {a b : α} (h : ¬ c) : (if c then a else b) = b := by simp [h]

section
variable [EquivBEq K]

omit [EquivBEq K] in
theorem on_absent {o : Op K V} {l : List (K × V)} (h : l.any (o.key == ·.1) = false) : o.on l = l ++ [(o.key, o.new none)] := by
  have : l.find? (o.key == ·.1) = none := by
    rw [List.find?_eq_none]
    intro e he c
    rw [List.any_eq_false] at h
    exact h e he c
  simp only [Op.on, this]

omit [EquivBEq K] in
theorem on_there {o : Op K V} {l : List (K × V)} {e : K × V} (h : l.find? (o.key == ·.1) = some e) : o.on l =
    if o.alters then l.filter (fun e => !(o.key == e.1)) ++ [(o.key, o.new (some e.2))] else l.map fun e => if o.key == e.1 then (o.key, o.new (some e.2)) else e := by
  simp only [Op.on, h]

omit [EquivBEq K] in
theorem find_some_of_any {o : Op K V} {l : List (K × V)} (h : l.any (o.key == ·.1) = true) : ∃ e, l.find? (o.key == ·.1) = some e := by
  cases c : l.find? (o.key == ·.1) with
  | some e => exact ⟨e, rfl⟩
  | none =>
    rw [List.find?_eq_none] at c
    obtain ⟨e, he, q⟩ := List.any_eq_true.1 h
    exact absurd q (c e he)

theorem not_both {a b c : K} (h : (a == b) = false) (x : (c == a) = true) : (c == b) = false := by
  cases y : c == b with
  | false => rfl
  | true => exact (Bool.eq_false_iff.1 h (BEq.trans (BEq.symm x) y)).elim

theorem on_distinct (o : Op K V) {l : List (K × V)} (d : Distinct l) : Distinct (o.on l) := by
  cases h : l.any (o.key == ·.1) with
  | false =>
    rw [on_absent h]
    refine List.pairwise_append.2 ⟨d, List.pairwise_singleton .., fun a ha b hb => ?_⟩
    rw [List.mem_singleton.1 hb]
    cases c : a.1 == o.key with
    | false => rfl
    | true => exact absurd (BEq.symm c) (List.any_eq_false.1 h a ha)
  | true =>
    obtain ⟨e, he⟩ := find_some_of_any h
    rw [on_there he]
    split
    · refine List.pairwise_append.2 ⟨d.filter _, List.pairwise_singleton .., fun a ha b hb => ?_⟩
      rw [List.mem_singleton.1 hb]
      have := (List.mem_filter.1 ha).2
      cases c : a.1 == o.key with
      | false => rfl
      | true => rw [BEq.symm c] at this; exact absurd this (by decide)
    · refine List.pairwise_map.2 (d.imp fun {a b} h => ?_)
      split <;> split
      · next x y => exact absurd y (Bool.eq_false_iff.1 (not_both h x))
      · next x y => exact Bool.eq_false_iff.2 y
      · next x y =>
        cases c : a.1 == o.key with
        | false => rfl
        | true => exact absurd (BEq.symm c) x
      · exact h

/-- The step takes nothing out. -/
theorem on_length (o : Op K V) {l : List (K × V)} (d : Distinct l) : (o.on l).length = if l.any (o.key == ·.1) then l.length else l.length + 1 := by
  cases h : l.any (o.key == ·.1) with
  | false => rw [on_absent h]; simp
  | true =>
    obtain ⟨e, he⟩ := find_some_of_any h
    rw [on_there he]
    split
    · clear he
      simp only [List.length_append, List.length_cons, List.length_nil, ite_true]
      induction l with
      | nil => exact absurd h (by simp)
      | cons a l ih =>
        rw [Distinct, List.pairwise_cons] at d
        rw [List.filter_cons]
        cases c : o.key == a.1 with
        | true =>
          have : l.filter (fun e => !(o.key == e.1)) = l := by
            rw [List.filter_eq_self]
            intro b hb
            rw [not_both (d.1 b hb) c]; rfl
          simp [this]
        | false =>
          have h' : l.any (o.key == ·.1) = true := by simpa [List.any_cons, c] using h
          simp only [Bool.not_false, ite_true, List.length_cons]
          exact congrArg (· + 1) (ih d.2 h')
    · simp

omit [EquivBEq K] in
/-- A part of the keys that goes by what they are: the steps with others change nothing of it, -/
theorem on_other (o : Op K V) (l : List (K × V)) (p : K → Bool) (same : ∀ a b, (a == b) = true → p a = p b) (no : p o.key = false) : (o.on l).filter (fun e => p e.1) = l.filter fun e => p e.1 := by
  cases h : l.any (o.key == ·.1) with
  | false => rw [on_absent h]; simp [no]
  | true =>
    obtain ⟨e, he⟩ := find_some_of_any h
    rw [on_there he]
    split
    · have nil : ([(o.key, o.new (some e.2))] : List (K × V)).filter (fun e => p e.1) = [] := by simp [no]
      rw [List.filter_append, nil, List.append_nil, List.filter_filter]
      refine List.filter_congr fun e _ => ?_
      cases c : o.key == e.1 with
      | false => simp
      | true => simp [← same _ _ c, no]
    · clear he h
      induction l with
      | nil => rfl
      | cons a l ih =>
        rw [List.map_cons, List.filter_cons, List.filter_cons, ih]
        cases c : o.key == a.1 with
        | false => simp
        | true => simp [no, ← same _ _ c]

omit [EquivBEq K] in
/-- and those with its own do the same to it as to all. -/
theorem on_mine (o : Op K V) {l : List (K × V)} (p : K → Bool) (same : ∀ a b, (a == b) = true → p a = p b) (yes : p o.key = true) :
    (o.on l).filter (fun e => p e.1) = o.on (l.filter fun e => p e.1) := by
  have found : (l.filter fun e => p e.1).find? (o.key == ·.1) = l.find? (o.key == ·.1) := by
    induction l with
    | nil => rfl
    | cons a l ih =>
      rw [List.filter_cons]
      cases c : o.key == a.1 with
      | true => rw [← same _ _ c, yes]; simp [c]
      | false =>
        have : (a :: l).find? (o.key == ·.1) = l.find? (o.key == ·.1) := by simp [c]
        rw [this, ← ih]
        split
        · simp [c]
        · rfl
  cases h : l.find? (o.key == ·.1) with
  | none => simp only [Op.on, found, h]; simp [yes]
  | some e =>
    simp only [Op.on, found, h]
    split
    · simp only [List.filter_append, List.filter_filter, List.filter_cons, yes, List.filter_nil, ite_true]
      congr 1
      exact List.filter_congr fun e _ => Bool.and_comm ..
    · clear h found
      induction l with
      | nil => rfl
      | cons a l ih =>
        rw [List.map_cons, List.filter_cons, List.filter_cons, ih]
        cases c : o.key == a.1 with
        | false =>
          simp only [Bool.false_eq_true, ite_false]
          cases q : p a.1 with
          | true => simp only [ite_true, List.map_cons, c, Bool.false_eq_true, ite_false]
          | false => simp only [Bool.false_eq_true, ite_false]
        | true => simp [yes, ← same _ _ c, c]

variable (same : ∀ n a b, (a == b) = true → digit n a = digit n b)
include same

/-- Keys that are new to it, one after the other, each in its slot. -/
theorem split_up (n : Nat) (ih : ∀ (o : Op K V) (l : List (K × V)), Distinct l → step digit n o (canon digit n l) = canon digit n (o.on l)) (l : List (K × V)) (d : Distinct l) :
    l.foldl (fun s e => upd s (digit n e.1) (step digit n (ins e) (s (digit n e.1)))) (fun _ => .null) = fun i => canon digit n (l.filter fun e => digit n e.1 = i) := by
  suffices ∀ (b a : List (K × V)), Distinct (a ++ b) → b.foldl (fun s e => upd s (digit n e.1) (step digit n (ins e) (s (digit n e.1)))) (fun i => canon digit n (a.filter fun e => digit n e.1 = i)) =
      fun i => canon digit n ((a ++ b).filter fun e => digit n e.1 = i) by
    have := this l [] (by simpa using d)
    simpa [canon] using this
  intro b
  induction b with
  | nil => intro a _; simp
  | cons e b ihb =>
    intro a d
    have d' : Distinct ((a ++ [e]) ++ b) := by simpa using d
    rw [List.foldl_cons]
    have e1 : (upd (fun i => canon digit n (a.filter fun e => digit n e.1 = i)) (digit n e.1) (step digit n (ins e) (canon digit n (a.filter fun x => digit n x.1 = digit n e.1)))) =
        fun i => canon digit n ((a ++ [e]).filter fun e => digit n e.1 = i) := by
      funext i
      have da : Distinct a := (List.pairwise_append.1 d).1
      have absent : a.any ((ins e).key == ·.1) = false := by
        rw [List.any_eq_false]
        intro x hx c
        have := (List.pairwise_append.1 d).2.2 x hx e (List.mem_cons_self ..)
        rw [BEq.symm (show (e.1 == x.1) = true from c)] at this
        exact absurd this (by decide)
      have on := on_absent absent
      by_cases c : i = digit n e.1
      · subst c
        simp only [upd, ite_true]
        rw [ih _ _ (da.filter _)]
        have := on_mine (ins e) (l := a) (fun k => decide (digit n k = digit n e.1)) (fun a b h => by simp [same n a b h]) (by simp [ins])
        rw [← this, on]; rfl
      · simp only [upd, c, ite_false]
        rw [List.filter_append]
        simp [Ne.symm c]
    rw [e1, ihb _ d']
    simp

theorem step_canon : ∀ (n : Nat) (o : Op K V) (l : List (K × V)), Distinct l → step digit n o (canon digit n l) = canon digit n (o.on l) := by
  intro n
  induction n with
  | zero =>
    intro o l d
    match l with
    | [] => simp [canon, step, Op.on]
    | [e] =>
      simp only [canon, step, Op.on, List.find?_cons, List.find?_nil]
      cases c : o.key == e.1 with
      | true => simp only [ite_true]; split <;> simp [c, canon]
      | false => simp [canon]
    | a :: b :: l =>
      have len := on_length o d
      have : 2 ≤ (o.on (a :: b :: l)).length := by rw [len]; split <;> simp
      simp only [canon, step]
      match h : o.on (a :: b :: l), this with
      | x :: y :: r, _ => rfl
  | succ n ih =>
    intro o l d
    have len := on_length o d
    match l with
    | [] => simp [canon, step, Op.on]
    | [e] =>
      simp only [canon, step, Op.on, List.find?_cons, List.find?_nil]
      cases c : o.key == e.1 with
      | true => simp only [ite_true]; split <;> simp [c, canon]
      | false => simp [canon]
    | a :: b :: l =>
      have two : 2 ≤ (o.on (a :: b :: l)).length := by rw [len]; split <;> simp
      have big : canon digit (n + 1) (o.on (a :: b :: l)) =
          if (o.on (a :: b :: l)).length < 4 then .collision (o.on (a :: b :: l)) else .entries fun i => canon digit n ((o.on (a :: b :: l)).filter fun e => digit n e.1 = i) := by
        match h : o.on (a :: b :: l), two with
        | x :: y :: r, _ => rfl
      rw [big]
      simp only [canon]
      by_cases small : (a :: b :: l).length < 4
      · simp only [small, ite_true, step]
        cases h : (a :: b :: l).any (o.key == ·.1) with
        | true =>
          rw [h] at len
          simp only [ite_true] at len
          simp only [Bool.true_or, ite_true]
          rw [len, ite_yes small]
        | false =>
          rw [h] at len
          simp only [Bool.false_eq_true, ite_false] at len
          by_cases s : (a :: b :: l).length + 1 < 4
          · rw [len, ite_yes s, ite_yes (by rw [Bool.false_or]; exact decide_eq_true s)]
          · rw [len, ite_no s, ite_no (by rw [Bool.false_or]; exact fun q => s (of_decide_eq_true q))]
            congr 1
            rw [← on_absent h]
            exact split_up digit same n ih _ (on_distinct o d)
      · have : ¬ (o.on (a :: b :: l)).length < 4 := by rw [len]; split <;> omega
        simp only [small, this, ite_false, step]
        congr 1
        funext i
        by_cases c : i = digit n o.key
        · subst c
          simp only [upd, ite_true]
          rw [ih _ _ (d.filter _), ← on_mine o (fun k => decide (digit n k = digit n o.key)) (fun a b h => by simp [same n a b h]) (by simp)]
        · simp only [upd, c, ite_false]
          rw [← on_other o (a :: b :: l) (fun k => decide (digit n k = i)) (fun a b h => by simp [same n a b h]) (by simp [Ne.symm c])]

omit same in
theorem order_distinct (ops : List (Op K V)) : Distinct (order ops) := by
  suffices ∀ (ops : List (Op K V)) (l : List (K × V)), Distinct l → Distinct (ops.foldl (fun l o => o.on l) l) from this ops [] List.Pairwise.nil
  intro ops
  induction ops with
  | nil => exact fun _ d => d
  | cons o ops ih => exact fun l d => ih _ (on_distinct o d)

/-- **Theorem.** What's in a slot after any steps goes by one list of the keys that they're with. -/
theorem run_eq (n : Nat) (ops : List (Op K V)) : run digit n ops = canon digit n (order ops) := by
  suffices ∀ (ops : List (Op K V)) (l : List (K × V)), Distinct l → ops.foldl (fun s o => step digit n o s) (canon digit n l) = canon digit n (ops.foldl (fun l o => o.on l) l) by
    simpa [run, order, canon] using this ops [] List.Pairwise.nil
  intro ops
  induction ops with
  | nil => exact fun _ _ => rfl
  | cons o ops ih => intro l d; rw [List.foldl_cons, List.foldl_cons, step_canon digit same n o l d]; exact ih _ (on_distinct o d)

omit [EquivBEq K] same in
theorem order_filter (p : K → Bool) (same : ∀ a b, (a == b) = true → p a = p b) (ops : List (Op K V)) : (order ops).filter (fun e => p e.1) = order (ops.filter fun o => p o.key) := by
  suffices ∀ (ops : List (Op K V)) (l : List (K × V)), (ops.foldl (fun l o => o.on l) l).filter (fun e => p e.1) = (ops.filter fun o => p o.key).foldl (fun l o => o.on l) (l.filter fun e => p e.1) from
    this ops []
  intro ops
  induction ops with
  | nil => exact fun _ => rfl
  | cons o ops ih =>
    intro l
    rw [List.foldl_cons, ih, List.filter_cons]
    cases c : p o.key with
    | true => rw [on_mine o p same c]; rfl
    | false => rw [on_other o l p same c]; rfl

/-- **Theorem.** The slot for one more digit has what those steps alone make whose keys have that digit. (It's again a slot after some steps: so this holds at each depth.) -/
theorem by_digits (n : Nat) (ops : List (Op K V)) (slots : Nat → Slot K V) (h : run digit (n + 1) ops = .entries slots) (i : Nat) :
    slots i = run digit n (ops.filter fun o => digit n o.key = i) := by
  rw [run_eq digit same] at h ⊢
  rw [← order_filter (fun k => decide (digit n k = i)) (fun a b h => by simp [same n a b h])]
  match e : order ops, h with
  | a :: b :: l, h =>
    simp only [canon] at h
    split at h
    · cases h
    · cases h; rfl

/-- Lean's map: its root has 32 slots from the start. -/
def root (n : Nat) (ops : List (Op K V)) : Nat → Slot K V := ops.foldl (fun s o => upd s (digit n o.key) (step digit n o (s (digit n o.key)))) fun _ => .null

omit [EquivBEq K] same in
/-- **Theorem.** The same for the root's slots. -/
theorem root_by_digits (n : Nat) (ops : List (Op K V)) (i : Nat) : root digit n ops i = run digit n (ops.filter fun o => digit n o.key = i) := by
  suffices ∀ (ops : List (Op K V)) (s : Nat → Slot K V), ops.foldl (fun s o => upd s (digit n o.key) (step digit n o (s (digit n o.key)))) s i =
      (ops.filter fun o => digit n o.key = i).foldl (fun s o => step digit n o s) (s i) from this ops _
  intro ops
  induction ops with
  | nil => exact fun _ => rfl
  | cons o ops ih =>
    intro s
    rw [List.foldl_cons, ih, List.filter_cons]
    by_cases c : digit n o.key = i
    · simp [upd, c]
    · simp [upd, c, Ne.symm c]

omit same in
theorem order_ins (l : List (K × V)) (d : Distinct l) : order (l.map ins) = l := by
  suffices ∀ (b a : List (K × V)), Distinct (a ++ b) → (b.map ins).foldl (fun l o => o.on l) a = a ++ b by simpa [order] using this l [] (by simpa using d)
  intro b
  induction b with
  | nil => intro a _; simp
  | cons e b ih =>
    intro a d
    have absent : a.any ((ins e).key == ·.1) = false := by
      rw [List.any_eq_false]
      intro x hx c
      have := (List.pairwise_append.1 d).2.2 x hx e (List.mem_cons_self ..)
      rw [BEq.symm (show (e.1 == x.1) = true from c)] at this
      exact absurd this (by decide)
    rw [List.map_cons, List.foldl_cons, on_absent absent]
    have := ih (a ++ [e]) (by simpa using d)
    simpa [ins] using this

/-- **Theorem.** Each key inserted once, with the value that it has in the end, in the order that counts (`order`): that makes the same map. -/
theorem made_anew (n : Nat) (ops : List (Op K V)) : root digit n ((order ops).map ins) = root digit n ops := by
  funext i
  rw [root_by_digits, root_by_digits, run_eq digit same, run_eq digit same]
  have p (a b : K) (h : (a == b) = true) : decide (digit n a = i) = decide (digit n b = i) := by simp [same n a b h]
  rw [← order_filter (fun k => decide (digit n k = i)) p, ← order_filter (fun k => decide (digit n k = i)) p, order_ins _ (order_distinct ops)]

end

/-- Of keys that are `==` the last one stays, where it stands. -/
def lasts : List K → List K
  | [] => []
  | k :: ks => if ks.any (k == ·) then lasts ks else k :: lasts ks

section
variable [EquivBEq K]

theorem any_congr {a b : K} (h : (a == b) = true) (l : List K) : l.any (a == ·) = l.any (b == ·) := by
  induction l with
  | nil => rfl
  | cons c l ih =>
    have : (a == c) = (b == c) := by
      cases x : a == c with
      | true => exact (BEq.trans (BEq.symm h) x).symm
      | false =>
        cases y : b == c with
        | true => rw [BEq.trans h y] at x; exact absurd x (by decide)
        | false => rfl
    rw [List.any_cons, List.any_cons, ih, this]

theorem lasts_snoc (ks : List K) (k : K) : lasts (ks ++ [k]) = (lasts ks).filter (fun a => !(k == a)) ++ [k] := by
  induction ks with
  | nil => simp [lasts]
  | cons a ks ih =>
    rw [List.cons_append, lasts, lasts, List.any_append]
    cases c : a == k with
    | true =>
      have c' : (k == a) = true := BEq.symm c
      cases h : ks.any (a == ·) with
      | true => simp [ih, c]
      | false => simp [ih, c, c']
    | false =>
      have c' : (k == a) = false := by
        cases q : k == a with
        | false => rfl
        | true => rw [BEq.symm q] at c; exact absurd c (by decide)
      cases h : ks.any (a == ·) with
      | true => simp [ih]
      | false => simp [ih, c, c']

/-- **Theorem.** Where all are `alter`s that's the order of the keys' last steps. -/
theorem order_of_alters (ops : List (Op K V)) (all : ∀ o ∈ ops, o.alters = true) : (order ops).map (·.1) = lasts (ops.map (·.key)) := by
  suffices ∀ (r : List (Op K V)), (∀ o ∈ r, o.alters = true) → (order r.reverse).map (·.1) = lasts (r.reverse.map (·.key)) by
    have := this ops.reverse (fun o h => all o (List.mem_reverse.1 h)); simpa using this
  intro r
  induction r with
  | nil => exact fun _ => rfl
  | cons o r ih =>
    intro all
    have ih := ih fun o h => all o (List.mem_cons_of_mem _ h)
    have yes := all o (List.mem_cons_self ..)
    rw [List.reverse_cons, List.map_append, List.map_singleton, lasts_snoc, ← ih, order, List.foldl_append]
    show ((o.on (order r.reverse)).map _) = _
    cases h : (order r.reverse).any (o.key == ·.1) with
    | false =>
      rw [on_absent h, List.map_append]
      congr 1
      rw [List.filter_eq_self.2]
      intro a ha
      obtain ⟨e, he, q⟩ := List.mem_map.1 ha
      have := List.any_eq_false.1 h e he
      subst q
      simpa using this
    | true =>
      obtain ⟨e, he⟩ := find_some_of_any h
      rw [on_there he, yes, ite_yes rfl, List.map_append, List.filter_map]
      rfl

/-- **Theorem.** The value of a key goes by the steps with that key alone, in their order. -/
theorem value (ops : List (Op K V)) (k : K) : ((order ops).find? (k == ·.1)).map (·.2) = (ops.filter (k == ·.key)).foldl (fun v o => some (o.new v)) none := by
  have p (a b : K) (h : (a == b) = true) : (k == a) = (k == b) := by
    cases x : k == a with
    | true => exact (BEq.trans x h).symm
    | false =>
      cases y : k == b with
      | true => rw [BEq.trans y (BEq.symm h)] at x; exact absurd x (by decide)
      | false => rfl
  have e : (order ops).find? (k == ·.1) = ((order ops).filter (k == ·.1)).head? := by rw [List.head?_filter]
  rw [e, order_filter (k == ·) p ops]
  suffices ∀ (ops : List (Op K V)) (l : List (K × V)), (∀ o ∈ ops, (k == o.key) = true) → (∀ e ∈ l, (k == e.1) = true) → l.length ≤ 1 →
      ((ops.foldl (fun l o => o.on l) l).head?).map (·.2) = ops.foldl (fun v o => some (o.new v)) (l.head?.map (·.2)) from
    this _ [] (fun o h => (List.mem_filter.1 h).2) (fun _ h => absurd h List.not_mem_nil) (Nat.zero_le _)
  intro ops
  induction ops with
  | nil => exact fun _ _ _ _ => rfl
  | cons o ops ih =>
    intro l ho hl one
    have hk := ho o (List.mem_cons_self ..)
    rw [List.foldl_cons, List.foldl_cons]
    have l' : o.on l = [(o.key, o.new (l.head?.map (·.2)))] := by
      match l, one with
      | [], _ => rfl
      | [e], _ =>
        have : (o.key == e.1) = true := BEq.trans (BEq.symm hk) (hl e (List.mem_cons_self ..))
        simp only [Op.on, List.find?_cons, this]
        split <;> simp [this]
    rw [l']
    exact ih _ (fun o h => ho o (List.mem_cons_of_mem _ h)) (fun e h => by rw [List.mem_singleton.1 h]; exact hk) (Nat.le_refl _)

end

/-! ## A map made out of another one (`exchanged`)

`turn`: which insert a key is there by in the file that the new map is of, a number (in the code a pair of them: the module's place, and which of its entries). -/

section
variable (turn : K → Nat)

/-- One list of keys in the order of their turns. -/
def place (e : K × V) : List (K × V) → List (K × V)
  | [] => [e]
  | x :: l => if turn e.1 < turn x.1 then e :: x :: l else x :: place e l
def byTurn (l : List (K × V)) : List (K × V) := l.foldr (place turn) []

/-- What a list of keys is as a slot (`Exchange::list`). -/
def slotOf : List (K × V) → Slot K V
  | [] => .null
  | [e] => .entry e.1 e.2
  | l => .collision l

/-- The change of the key `k`. -/
def change (C : List (K × Option V)) (k : K) : Option (K × Option V) := C.find? (·.1 == k)

/-- What's there now of the keys `A`: a changed one with what the change says, if it's there still; any other as it was. -/
def there (C : List (K × Option V)) (A : List (K × V)) : List (K × V) := A.filterMap fun e => match change C e.1 with
  | some c => c.2.map fun v => (c.1, v)
  | none => some e

/-- And then those of the changes that are new. -/
def merge (C : List (K × Option V)) (A : List (K × V)) : List (K × V) := C.foldl (fun l c => match c.2 with
  | some v => if l.any (c.1 == ·.1) then l else l ++ [(c.1, v)]
  | none => l) (there C A)

/-- The keys of a slot that has at most one list of them. -/
def listOf : Slot K V → Option (List (K × V))
  | .null => some []
  | .entry k v => some [(k, v)]
  | .collision l => some l
  | .entries _ => none

/-- The keys of a node of slots, one slot after the other, if there are less than four (`has_few`). -/
def few (s : Nat → Slot K V) : Option (List (K × V)) :=
  let all := (List.range 32).flatMap fun i => (listOf (s i)).getD []
  if ((List.range 32).all fun i => (listOf (s i)).isSome) && decide (all.length < 4) then some all else none

/-- All these keys as changes. -/
def asNew (l : List (K × V)) : List (K × Option V) := l.map fun e => (e.1, some e.2)

/-- The slot `old` with the changes `C`, where there may be `n` nodes one below the other (`Exchange::slot`, and `entries` for the node below it). -/
def exch : Nat → List (K × Option V) → Slot K V → Slot K V
  | 0, C, old => match listOf old with
    | none => old
    | some l => slotOf (byTurn turn (merge C l))
  | n + 1, C, old => match listOf old, old with
    | none, .entries s =>
      let made := fun i => if C.any (fun c => digit n c.1 = i) then exch n (C.filter fun c => digit n c.1 = i) (s i) else s i
      match few made with
      | some l => slotOf (byTurn turn (there C l))
      | none => .entries made
    | none, _ => old
    | some l, _ =>
      let items := merge C l
      if items.length < 4 then slotOf (byTurn turn items) else
      .entries fun i => if (asNew items).any (fun c => digit n c.1 = i) then exch n ((asNew items).filter fun c => digit n c.1 = i) .null else .null

/-- Each list of the old map that no change goes to stands in the order of the turns that its keys have now (`Import::in_order`). -/
def InOrder : Nat → List (K × Option V) → List (K × V) → Prop
  | 0, C, A => C = [] → A.Pairwise fun a b => turn a.1 < turn b.1
  | n + 1, C, A => (A.length < 4 → C = [] → A.Pairwise fun a b => turn a.1 < turn b.1) ∧
    (4 ≤ A.length → ∀ i, InOrder n (C.filter fun c => digit n c.1 = i) (A.filter fun e => digit n e.1 = i))

/-- The changes `C` say all that's another one in `B` than in `A`: two lists of keys as `order` gives them, `B` in the order of the turns. -/
structure Says (C : List (K × Option V)) (A B : List (K × V)) : Prop where
  distinct : Distinct A ∧ Distinct B ∧ C.Pairwise fun a b => (a.1 == b.1) = false
  kept : ∀ e, change C e.1 = none → (e ∈ A ↔ e ∈ B)
  new : ∀ c ∈ C, ∀ v, c.2 = some v → (c.1, v) ∈ B
  gone : ∀ c ∈ C, c.2 = none → ∀ b ∈ B, (c.1 == b.1) = false
  sorted : B.Pairwise fun a b => turn a.1 < turn b.1

/-! ### Lists -/

omit [BEq K] in
theorem mem_place {e x : K × V} : ∀ {l : List (K × V)}, x ∈ place turn e l ↔ x = e ∨ x ∈ l
  | [] => by simp [place]
  | y :: l => by
    simp only [place]
    split
    · simp
    · simp only [List.mem_cons, mem_place (l := l)]
      exact ⟨fun | .inl h => .inr (.inl h) | .inr (.inl h) => .inl h | .inr (.inr h) => .inr (.inr h),
        fun | .inl h => .inr (.inl h) | .inr (.inl h) => .inl h | .inr (.inr h) => .inr (.inr h)⟩

omit [BEq K] in
theorem place_sorted {e : K × V} : ∀ {l : List (K × V)}, l.Pairwise (fun a b => turn a.1 < turn b.1) → (∀ x ∈ l, turn e.1 ≠ turn x.1) →
    (place turn e l).Pairwise fun a b => turn a.1 < turn b.1
  | [], _, _ => List.pairwise_singleton ..
  | y :: l, h, ne => by
    have ⟨h1, h2⟩ := List.pairwise_cons.1 h
    simp only [place]
    split
    · next lt => exact List.pairwise_cons.2 ⟨fun x hx => (List.mem_cons.1 hx).elim (fun e => e ▸ lt) fun hx => Nat.lt_trans lt (h1 x hx), h⟩
    · next ge =>
      refine List.pairwise_cons.2 ⟨fun x hx => ?_, place_sorted h2 fun x hx => ne x (List.mem_cons_of_mem _ hx)⟩
      rcases (mem_place turn).1 hx with rfl | hx
      · have := ne y (List.mem_cons_self ..); omega
      · exact h1 x hx

omit [BEq K] in
theorem sorted_ext : ∀ {a b : List (K × V)}, a.Pairwise (fun a b => turn a.1 < turn b.1) → b.Pairwise (fun a b => turn a.1 < turn b.1) → (∀ x, x ∈ a ↔ x ∈ b) → a = b
  | [], b, _, _, h => by cases b with | nil => rfl | cons y b => exact absurd ((h y).2 (List.mem_cons_self ..)) List.not_mem_nil
  | x :: a, [], _, _, h => absurd ((h x).1 (List.mem_cons_self ..)) List.not_mem_nil
  | x :: a, y :: b, ha, hb, h => by
    have ⟨a1, a2⟩ := List.pairwise_cons.1 ha
    have ⟨b1, b2⟩ := List.pairwise_cons.1 hb
    have e : x = y := by
      rcases List.mem_cons.1 ((h x).1 (List.mem_cons_self ..)) with e | e
      · exact e
      · rcases List.mem_cons.1 ((h y).2 (List.mem_cons_self ..)) with f | f
        · exact f.symm
        · have := a1 y f; have := b1 x e; omega
    subst e
    refine congrArg _ (sorted_ext a2 b2 fun z => ⟨fun hz => ?_, fun hz => ?_⟩)
    · rcases List.mem_cons.1 ((h z).1 (List.mem_cons_of_mem _ hz)) with rfl | hz'
      · have := a1 z hz; omega
      · exact hz'
    · rcases List.mem_cons.1 ((h z).2 (List.mem_cons_of_mem _ hz)) with rfl | hz'
      · have := b1 z hz; omega
      · exact hz'

omit [BEq K] in
/-- A list with no key twice, of the same entries as the sorted `B`, is `B` once it's in order. -/
theorem byTurn_is {l B : List (K × V)} (d : l.Nodup) (same : ∀ x, x ∈ l ↔ x ∈ B) (s : B.Pairwise fun a b => turn a.1 < turn b.1) : byTurn turn l = B := by
  -- two entries of `B` have different turns
  have apart : ∀ x ∈ B, ∀ y ∈ B, x ≠ y → turn x.1 ≠ turn y.1 := by
    clear same d
    induction B with
    | nil => intro x hx; exact absurd hx List.not_mem_nil
    | cons b B ih =>
      have ⟨h1, h2⟩ := List.pairwise_cons.1 s
      intro x hx y hy ne
      rcases List.mem_cons.1 hx with ex | hx' <;> rcases List.mem_cons.1 hy with ey | hy'
      · exact absurd (ex.trans ey.symm) ne
      · rw [ex]; exact Nat.ne_of_lt (h1 y hy')
      · rw [ey]; exact Nat.ne_of_gt (h1 x hx')
      · exact ih h2 x hx' y hy' ne
  have go : ∀ l : List (K × V), l.Nodup → (∀ x ∈ l, x ∈ B) → (byTurn turn l).Pairwise (fun a b => turn a.1 < turn b.1) ∧ ∀ x, x ∈ byTurn turn l ↔ x ∈ l := by
    intro l
    induction l with
    | nil => exact fun _ _ => ⟨List.Pairwise.nil, fun x => by simp [byTurn]⟩
    | cons e l ih =>
      intro d h
      have ⟨n1, n2⟩ := List.nodup_cons.1 d
      obtain ⟨p, q⟩ := ih n2 fun x hx => h x (List.mem_cons_of_mem _ hx)
      refine ⟨place_sorted turn p fun x hx => ?_, fun x => ?_⟩
      · have hx := (q x).1 hx
        exact apart e (h e (List.mem_cons_self ..)) x (h x (List.mem_cons_of_mem _ hx)) fun e' => n1 (e' ▸ hx)
      · show x ∈ place turn e (byTurn turn l) ↔ _
        rw [mem_place, q, List.mem_cons]
  obtain ⟨p, q⟩ := go l d fun x hx => (same x).1 hx
  exact sorted_ext turn p s fun x => (q x).trans (same x)

section
variable [EquivBEq K]

/-- The keys are told apart by `==`: an entry that a list has is its only one with that key. -/
theorem the_one {l : List (K × V)} (d : Distinct l) {a b : K × V} (ha : a ∈ l) (hb : b ∈ l) (e : (a.1 == b.1) = true) : a = b := by
  induction l with
  | nil => exact absurd ha List.not_mem_nil
  | cons x l ih =>
    have ⟨h1, h2⟩ := List.pairwise_cons.1 d
    rcases List.mem_cons.1 ha with ea | ha' <;> rcases List.mem_cons.1 hb with eb | hb'
    · rw [ea, eb]
    · subst ea; rw [h1 b hb'] at e; cases e
    · subst eb; rw [BEq.symm_false (h1 a ha')] at e; cases e
    · exact ih h2 ha' hb'

theorem Distinct.nodup {l : List (K × V)} (d : Distinct l) : l.Nodup := d.imp fun {a b} h e => by subst e; rw [BEq.refl] at h; cases h

omit [EquivBEq K] in
theorem change_some {C : List (K × Option V)} {k : K} {c : K × Option V} (h : change C k = some c) : c ∈ C ∧ (c.1 == k) = true :=
  ⟨List.mem_of_find?_eq_some h, by simpa using List.find?_some h⟩
omit [EquivBEq K] in
theorem change_none {C : List (K × Option V)} {k : K} : change C k = none ↔ ∀ c ∈ C, (c.1 == k) = false := by
  simp [change, List.find?_eq_none]

/-- The entries of `merge C A`: the old ones that no change is about, and what the changes say is there. -/
theorem mem_merge {C : List (K × Option V)} {A : List (K × V)} (dc : C.Pairwise fun a b => (a.1 == b.1) = false) (da : Distinct A) :
    Distinct (merge C A) ∧ ∀ e, e ∈ merge C A ↔ (e ∈ A ∧ change C e.1 = none) ∨ ∃ c ∈ C, c.2 = some e.2 ∧ c.1 = e.1 := by
  -- what `there` has
  have mt : ∀ e, e ∈ there C A ↔ (e ∈ A ∧ change C e.1 = none) ∨ ∃ c ∈ C, c.2 = some e.2 ∧ c.1 = e.1 ∧ ∃ a ∈ A, change C a.1 = some c := by
    intro e
    simp only [there, List.mem_filterMap]
    constructor
    · rintro ⟨a, ha, h⟩
      split at h
      · next c hc =>
        obtain ⟨v, hv, rfl⟩ := Option.map_eq_some_iff.1 h
        exact .inr ⟨c, (change_some hc).1, hv, rfl, a, ha, hc⟩
      · next hn => cases h; exact .inl ⟨ha, hn⟩
    · rintro (⟨ha, hn⟩ | ⟨c, _, hv, hk, a, ha, hc⟩)
      · exact ⟨e, ha, by rw [hn]⟩
      · exact ⟨a, ha, by rw [hc]; simp [hv, hk]⟩
  have dt : Distinct (there C A) := by
    refine List.pairwise_filterMap.2 (da.imp fun {a b} h x hx y hy => ?_)
    have key : ∀ {a x : K × V}, (match change C a.1 with | some c => c.2.map fun v => (c.1, v) | none => some a) = some x → (x.1 == a.1) = true := by
      intro a x hx
      split at hx
      · next c hc => obtain ⟨v, _, rfl⟩ := Option.map_eq_some_iff.1 hx; exact (change_some hc).2
      · cases hx; exact BEq.refl _
    cases q : x.1 == y.1 with
    | false => rfl
    | true => rw [BEq.trans (BEq.trans (BEq.symm (key hx)) q) (key hy)] at h; cases h
  -- and then the changes, one after the other
  suffices ∀ (C' : List (K × Option V)) (l : List (K × V)), (∀ c ∈ C', c ∈ C) → C'.Pairwise (fun a b => (a.1 == b.1) = false) → Distinct l →
      (∀ e ∈ l, ∀ c ∈ C', (c.1 == e.1) = true → c.2 = some e.2 ∧ c.1 = e.1) →
      Distinct (C'.foldl (fun l c => match c.2 with | some v => if l.any (c.1 == ·.1) then l else l ++ [(c.1, v)] | none => l) l) ∧
      ∀ e, e ∈ C'.foldl (fun l c => match c.2 with | some v => if l.any (c.1 == ·.1) then l else l ++ [(c.1, v)] | none => l) l ↔ e ∈ l ∨ ∃ c ∈ C', c.2 = some e.2 ∧ c.1 = e.1 by
    have fits : ∀ e ∈ there C A, ∀ c ∈ C, (c.1 == e.1) = true → c.2 = some e.2 ∧ c.1 = e.1 := by
      intro e he c hc q
      rcases (mt e).1 he with ⟨_, hn⟩ | ⟨c', hc', hv, hk, _⟩
      · rw [change_none.1 hn c hc] at q; cases q
      · have : c = c' := by
          rw [← hk] at q
          exact the_one (V := Option V) dc hc hc' q
        subst this; exact ⟨hv, hk⟩
    obtain ⟨p, q⟩ := this C (there C A) (fun _ h => h) dc dt fits
    refine ⟨p, fun e => (q e).trans ⟨?_, ?_⟩⟩
    · rintro (h | h)
      · rcases (mt e).1 h with h | ⟨c, hc, hv, hk, _⟩
        · exact .inl h
        · exact .inr ⟨c, hc, hv, hk⟩
      · exact .inr h
    · rintro (h | h)
      · exact .inl ((mt e).2 (.inl h))
      · exact .inr h
  intro C'
  induction C' with
  | nil => intro l _ _ d _; exact ⟨d, fun e => by simp⟩
  | cons c C' ih =>
    intro l sub dc' d fits
    have ⟨h1, h2⟩ := List.pairwise_cons.1 dc'
    rw [List.foldl_cons]
    cases hv : c.2 with
    | none =>
      obtain ⟨p, q⟩ := ih l (fun x h => sub x (List.mem_cons_of_mem _ h)) h2 d fun e he x hx => fits e he x (List.mem_cons_of_mem _ hx)
      refine ⟨p, fun e => (q e).trans ⟨fun h => h.imp_right fun ⟨x, hx, h⟩ => ⟨x, List.mem_cons_of_mem _ hx, h⟩, fun h => h.imp_right fun ⟨x, hx, h⟩ => ?_⟩⟩
      rcases List.mem_cons.1 hx with ex | hx
      · rw [ex, hv] at h; cases h.1
      · exact ⟨x, hx, h⟩
    | some v =>
      simp only
      cases ha : l.any (c.1 == ·.1) with
      | true =>
        obtain ⟨p, q⟩ := ih l (fun x h => sub x (List.mem_cons_of_mem _ h)) h2 d fun e he x hx => fits e he x (List.mem_cons_of_mem _ hx)
        simp only [ite_true]
        refine ⟨p, fun e => (q e).trans ⟨fun h => h.imp_right fun ⟨x, hx, h⟩ => ⟨x, List.mem_cons_of_mem _ hx, h⟩, fun h => ?_⟩⟩
        rcases h with h | ⟨x, hx, hxv, hxk⟩
        · exact .inl h
        · rcases List.mem_cons.1 hx with ex | hx
          · rw [ex] at hxv hxk
            obtain ⟨y, hy, yk⟩ := List.any_eq_true.1 ha
            obtain ⟨a, b⟩ := fits y hy c (List.mem_cons_self ..) yk
            have : e = y := Prod.ext (hxk.symm.trans b) (Option.some.inj (hxv.symm.trans a))
            exact .inl (this ▸ hy)
          · exact .inr ⟨x, hx, hxv, hxk⟩
      | false =>
        simp only [Bool.false_eq_true, ite_false]
        have dl : Distinct (l ++ [(c.1, v)]) := by
          refine List.pairwise_append.2 ⟨d, List.pairwise_singleton .., fun a ha' b hb => ?_⟩
          rw [List.mem_singleton.1 hb]
          exact BEq.symm_false (by simpa using List.any_eq_false.1 ha a ha')
        obtain ⟨p, q⟩ := ih (l ++ [(c.1, v)]) (fun x h => sub x (List.mem_cons_of_mem _ h)) h2 dl fun e he x hx q => by
          rcases List.mem_append.1 he with he | he
          · exact fits e he x (List.mem_cons_of_mem _ hx) q
          · rw [List.mem_singleton.1 he] at q
            have := h1 x hx; rw [BEq.symm q] at this; cases this
        refine ⟨p, fun e => (q e).trans ⟨?_, ?_⟩⟩
        · rintro (h | ⟨x, hx, h⟩)
          · rcases List.mem_append.1 h with h | h
            · exact .inl h
            · rw [List.mem_singleton.1 h]; exact .inr ⟨c, List.mem_cons_self .., hv, rfl⟩
          · exact .inr ⟨x, List.mem_cons_of_mem _ hx, h⟩
        · rintro (h | ⟨x, hx, hxv, hxk⟩)
          · exact .inl (List.mem_append_left _ h)
          · rcases List.mem_cons.1 hx with ex | hx
            · refine .inl (List.mem_append_right _ (List.mem_singleton.2 ?_))
              rw [ex] at hxv hxk
              rw [hv] at hxv; exact Prod.ext hxk.symm (Option.some.inj hxv).symm
            · exact .inr ⟨x, hx, hxv, hxk⟩
end

/-! ### Slots -/

omit [BEq K] in
theorem slotOf_canon (n : Nat) {l : List (K × V)} (h : n = 0 ∨ l.length < 4) : canon digit n l = slotOf l := by
  match l with
  | [] => cases n <;> rfl
  | [e] => cases n <;> rfl
  | a :: b :: l =>
    cases n with
    | zero => rfl
    | succ n =>
      have : (a :: b :: l).length < 4 := h.resolve_left (Nat.succ_ne_zero n)
      simp only [canon, this, ite_true, slotOf]

omit [BEq K] in
theorem listOf_slotOf (l : List (K × V)) : listOf (slotOf l) = some l := by
  match l with
  | [] => rfl
  | [e] => rfl
  | _ :: _ :: _ => rfl

omit [BEq K] in
theorem canon_big (n : Nat) {l : List (K × V)} (h : 4 ≤ l.length) : canon digit (n + 1) l = .entries fun i => canon digit n (l.filter fun e => digit n e.1 = i) := by
  match l with
  | [] => simp at h
  | [_] => simp at h
  | a :: b :: l =>
    have : ¬ (a :: b :: l).length < 4 := by omega
    simp only [canon, this, ite_false]

omit [BEq K] in
theorem listOf_canon (n : Nat) (l : List (K × V)) : listOf (canon digit n l) = if n = 0 ∨ l.length < 4 then some l else none := by
  split
  · next h => rw [slotOf_canon digit n h, listOf_slotOf]
  · next h =>
    match n, h with
    | 0, h => simp at h
    | n + 1, h =>
      have : 4 ≤ l.length := by simp at h; exact h
      rw [canon_big digit n this]; rfl

variable {digit} in
/-- What the changes with one digit say of the keys with it. -/
theorem Says.part {C : List (K × Option V)} {A B : List (K × V)} (s : Says turn C A B) {n i : Nat} (same : ∀ a b, (a == b) = true → digit n a = digit n b) :
    Says turn (C.filter fun c => digit n c.1 = i) (A.filter fun e => digit n e.1 = i) (B.filter fun e => digit n e.1 = i) where
  distinct := ⟨s.distinct.1.filter _, s.distinct.2.1.filter _, s.distinct.2.2.filter _⟩
  kept e h := by
    simp only [List.mem_filter, decide_eq_true_eq]
    by_cases d : digit n e.1 = i
    · have : change C e.1 = none := change_none.2 fun c hc => by
        cases q : c.1 == e.1 with
        | false => rfl
        | true =>
          have := change_none.1 h c (List.mem_filter.2 ⟨hc, by rw [same _ _ q]; exact decide_eq_true d⟩)
          rw [q] at this; exact this
      simp only [d, and_true]; exact s.kept e this
    · simp [d]
  new c hc v hv := by
    obtain ⟨hc, d⟩ := List.mem_filter.1 hc
    exact List.mem_filter.2 ⟨s.new c hc v hv, d⟩
  gone c hc hv b hb := s.gone c (List.mem_filter.1 hc).1 hv b (List.mem_filter.1 hb).1
  sorted := s.sorted.filter _

/-- The keys that there are with these changes are those of `B`. -/
theorem members [EquivBEq K] {C : List (K × Option V)} {A B : List (K × V)} (s : Says turn C A B) : ∀ x, x ∈ merge C A ↔ x ∈ B := by
  obtain ⟨_, m⟩ := mem_merge s.distinct.2.2 s.distinct.1
  intro e
  rw [m]
  constructor
  · rintro (⟨ha, hn⟩ | ⟨c, hc, hv, hk⟩)
    · exact (s.kept e hn).1 ha
    · have := s.new c hc e.2 hv; rwa [hk] at this
  · intro hb
    cases hn : change C e.1 with
    | none => exact .inl ⟨(s.kept e hn).2 hb, rfl⟩
    | some c =>
      obtain ⟨hc, q⟩ := change_some hn
      cases hv : c.2 with
      | none => rw [s.gone c hc hv e hb] at q; cases q
      | some v =>
        have := the_one s.distinct.2.1 (s.new c hc v hv) hb q
        exact .inr ⟨c, hc, by rw [hv, ← this], by rw [← this]⟩

/-- With these changes a list of keys is `B`, once it's in order. -/
theorem merged [EquivBEq K] {C : List (K × Option V)} {A B : List (K × V)} (s : Says turn C A B) : byTurn turn (merge C A) = B ∧ (merge C A).length = B.length := by
  have nd := (mem_merge s.distinct.2.2 s.distinct.1).1.nodup
  have same := members turn s
  refine ⟨byTurn_is turn nd same s.sorted, ?_⟩
  exact (List.perm_ext_iff_of_nodup nd s.distinct.2.1.nodup).2 same |>.length_eq

theorem filterMap_id {α : Type} {f : α → Option α} : ∀ {l : List α}, (∀ a ∈ l, f a = some a) → l.filterMap f = l
  | [], _ => rfl
  | a :: l, h => by rw [List.filterMap_cons, h a (List.mem_cons_self ..)]; exact congrArg _ (filterMap_id fun b hb => h b (List.mem_cons_of_mem _ hb))

/-- With no changes nothing is another one, but the order of the turns. -/
theorem Says.none [EquivBEq K] {A B : List (K × V)} (s : Says turn [] A B) (inorder : A.Pairwise fun a b => turn a.1 < turn b.1) : A = B :=
  sorted_ext turn inorder s.sorted fun e => s.kept e (by simp [change])

theorem same_flat {α β : Type} {f g : α → List β} : ∀ {l : List α}, (∀ a ∈ l, f a = g a) → l.flatMap f = l.flatMap g
  | [], _ => rfl
  | a :: l, h => by rw [List.flatMap_cons, List.flatMap_cons, h a (List.mem_cons_self ..), same_flat fun b hb => h b (List.mem_cons_of_mem _ hb)]

omit [BEq K] in
/-- The keys by their digits, one digit after the other, are as many as there are. -/
theorem by_digits_length {n : Nat} (hd : ∀ m k, digit m k < 32) : ∀ B : List (K × V), ((List.range 32).flatMap fun i => B.filter fun e => digit n e.1 = i).length = B.length
  | [] => by
    have : ∀ l : List Nat, (l.flatMap fun i => ([] : List (K × V)).filter fun e => digit n e.1 = i) = [] := fun l => by induction l <;> simp_all
    rw [this]
  | b :: B => by
    have count : ∀ (m : Nat), ((List.range m).flatMap fun i => (b :: B).filter fun e => digit n e.1 = i).length =
        ((List.range m).flatMap fun i => B.filter fun e => digit n e.1 = i).length + if digit n b.1 < m then 1 else 0 := by
      intro m
      induction m with
      | zero => simp
      | succ m ihm =>
        rw [List.range_succ, List.flatMap_append, List.flatMap_append, List.length_append, List.length_append, ihm]
        simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.filter_cons]
        by_cases e : digit n b.1 = m
        · subst e; simp; omega
        · by_cases l : digit n b.1 < m
          · simp [e, l, Nat.lt_succ_of_lt l]; omega
          · simp [e, l, show ¬ digit n b.1 < m + 1 by omega]
    rw [count 32, by_digits_length hd B, List.length_cons, ite_yes (hd n b.1)]

omit [BEq K] in
/-- Four keys or more under a node: it doesn't have few. -/
theorem few_none {n : Nat} (hd : ∀ m k, digit m k < 32) {B : List (K × V)} (h : 4 ≤ B.length) : few (fun i => canon digit n (B.filter fun e => digit n e.1 = i)) = none := by
  simp only [few]
  split
  · next c =>
    exfalso
    rw [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at c
    obtain ⟨c1, c2⟩ := c
    -- then the slots have all the keys of `B`, which are more
    have each : ∀ i ∈ List.range 32, (listOf (canon digit n (B.filter fun e => digit n e.1 = i))).getD [] = B.filter fun e => digit n e.1 = i := by
      intro i hi
      have := c1 i hi
      rw [listOf_canon] at this ⊢
      split at this
      · next h => rw [ite_yes h]; rfl
      · cases this
    rw [same_flat each, by_digits_length digit hd] at c2
    omega
  · rfl

omit [BEq K] in
/-- And with less than four it has, and these are its keys, each once. -/
theorem few_some {n : Nat} (hd : ∀ m k, digit m k < 32) {B : List (K × V)} (h : B.length < 4) (d : B.Nodup) :
    ∃ l, few (fun i => canon digit n (B.filter fun e => digit n e.1 = i)) = some l ∧ l.Nodup ∧ ∀ e, e ∈ l ↔ e ∈ B := by
  have small : ∀ i, listOf (canon digit n (B.filter fun e => digit n e.1 = i)) = some (B.filter fun e => digit n e.1 = i) := fun i => by
    rw [listOf_canon, ite_yes (.inr (Nat.lt_of_le_of_lt (List.length_filter_le ..) h))]
  have e : ((List.range 32).flatMap fun i => (listOf (canon digit n (B.filter fun e => digit n e.1 = i))).getD []) = (List.range 32).flatMap fun i => B.filter fun e => digit n e.1 = i :=
    same_flat fun i _ => by rw [small]; rfl
  have many : ∀ l : List Nat, l.Nodup → (l.flatMap fun i => B.filter fun e => digit n e.1 = i).Nodup := by
    intro l
    induction l with
    | nil => exact fun _ => List.Pairwise.nil
    | cons i l ih =>
      intro hl
      have ⟨h1, h2⟩ := List.nodup_cons.1 hl
      rw [List.flatMap_cons]
      refine List.nodup_append.2 ⟨d.filter _, ih h2, fun a ha b hb ab => ?_⟩
      obtain ⟨j, hj, hb⟩ := List.mem_flatMap.1 hb
      have x := (List.mem_filter.1 ha).2
      have y := (List.mem_filter.1 hb).2
      rw [decide_eq_true_eq] at x y
      rw [← ab, x] at y
      exact h1 (y ▸ hj)
  refine ⟨(List.range 32).flatMap fun i => B.filter fun e => digit n e.1 = i, ?_, many _ List.nodup_range, fun x => ?_⟩
  · simp only [few]
    rw [e, ite_yes]
    rw [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq]
    exact ⟨fun i _ => by rw [small]; rfl, by rw [by_digits_length digit hd]; exact h⟩
  · rw [List.mem_flatMap]
    constructor
    · rintro ⟨i, _, h⟩; exact (List.mem_filter.1 h).1
    · intro h; exact ⟨digit n x.1, List.mem_range.2 (hd n x.1), List.mem_filter.2 ⟨h, by simp⟩⟩

/-- What `Says` is of changes that are all new keys, from nothing. -/
theorem Says.fresh [EquivBEq K] {l B : List (K × V)} (d : Distinct l) (dB : Distinct B) (same : ∀ e, e ∈ l ↔ e ∈ B) (s : B.Pairwise fun a b => turn a.1 < turn b.1) :
    Says turn (asNew l) [] B where
  distinct := ⟨List.Pairwise.nil, dB, List.pairwise_map.2 d⟩
  kept e h := by
    refine ⟨fun h => absurd h List.not_mem_nil, fun hb => ?_⟩
    have := change_none.1 h _ (List.mem_map.2 ⟨e, (same e).2 hb, rfl⟩)
    rw [BEq.refl] at this; cases this
  new c hc v hv := by
    obtain ⟨e, he, rfl⟩ := List.mem_map.1 hc
    cases hv; exact (same e).1 he
  gone c hc hv := by obtain ⟨e, _, rfl⟩ := List.mem_map.1 hc; cases hv
  sorted := s

theorem same_members [EquivBEq K] {A B : List (K × V)} (dA : Distinct A) (dB : Distinct B) (h : ∀ e, e ∈ A ↔ e ∈ B) : A.length = B.length :=
  ((List.perm_ext_iff_of_nodup dA.nodup dB.nodup).2 h).length_eq

/-- A slot that no change goes to. -/
theorem unchanged [EquivBEq K] (same : ∀ n a b, (a == b) = true → digit n a = digit n b) : ∀ (n : Nat) (A B : List (K × V)),
    Says turn [] A B → InOrder digit turn n [] A → canon digit n A = canon digit n B := by
  intro n
  induction n with
  | zero => intro A B s ord; rw [s.none turn (ord rfl)]
  | succ n ih =>
    intro A B s ord
    by_cases small : A.length < 4
    · rw [s.none turn (ord.1 small rfl)]
    · have len : A.length = B.length := same_members s.distinct.1 s.distinct.2.1 fun e => s.kept e (by simp [change])
      rw [canon_big digit n (by omega), canon_big digit n (by omega)]
      congr 1
      funext i
      exact ih _ _ (s.part (n := n) (i := i) turn (same n)) (ord.2 (by omega) i)

/-- **Theorem.** The slot of a map that has the keys `A` there, with the changes `C`, is the one of a map that has the keys `B`: each key once, in the order of the turns (`made_anew`). -/
theorem exch_is [EquivBEq K] (hd : ∀ m k, digit m k < 32) (same : ∀ n a b, (a == b) = true → digit n a = digit n b) : ∀ (n : Nat) (C : List (K × Option V)) (A B : List (K × V)),
    Says turn C A B → InOrder digit turn n C A → exch digit turn n C (canon digit n A) = canon digit n B := by
  intro n
  induction n with
  | zero =>
    intro C A B s _
    obtain ⟨m, _⟩ := merged turn s
    simp only [exch, listOf_canon, true_or, ite_true, m]
    exact (slotOf_canon digit 0 (.inl rfl)).symm
  | succ n ih =>
    intro C A B s ord
    by_cases small : A.length < 4
    · obtain ⟨m, len⟩ := merged turn s
      have l : listOf (canon digit (n + 1) A) = some A := by rw [listOf_canon, ite_yes (.inr small)]
      simp only [exch, l]
      by_cases few : (merge C A).length < 4
      · rw [ite_yes few, m, slotOf_canon digit (n + 1) (.inr (len ▸ few))]
      · rw [ite_no few, canon_big digit n (by omega)]
        congr 1
        funext i
        obtain ⟨dm, _⟩ := mem_merge s.distinct.2.2 s.distinct.1
        have sm : ∀ e, e ∈ merge C A ↔ e ∈ B := members turn s
        have fr := Says.part (n := n) (i := i) turn (Says.fresh turn dm s.distinct.2.1 sm s.sorted) (same n)
        have nothing : canon digit n (([] : List (K × V)).filter fun e => digit n e.1 = i) = .null := by cases n <;> rfl
        split
        · next h =>
          have := ih _ _ _ fr (by cases n with | zero => intro _; exact List.Pairwise.nil | succ n => exact ⟨fun _ _ => List.Pairwise.nil, fun h => by simp at h⟩)
          rwa [nothing] at this
        · next h =>
          have none_there : (B.filter fun e => digit n e.1 = i) = [] := by
            rw [List.filter_eq_nil_iff]
            intro e he d
            refine h (List.any_eq_true.2 ⟨(e.1, some e.2), List.mem_map.2 ⟨e, (sm e).2 he, rfl⟩, d⟩)
          rw [none_there]; cases n <;> rfl
    · have big : 4 ≤ A.length := by omega
      have made : (fun i => if C.any (fun c => digit n c.1 = i) then exch digit turn n (C.filter fun c => digit n c.1 = i) (canon digit n (A.filter fun e => digit n e.1 = i))
          else canon digit n (A.filter fun e => digit n e.1 = i)) = fun i => canon digit n (B.filter fun e => digit n e.1 = i) := by
        funext i
        have part := s.part (n := n) (i := i) turn (same n)
        split
        · exact ih _ _ _ part (ord.2 big i)
        · next h =>
          have none_there : (C.filter fun c => digit n c.1 = i) = [] := by
            rw [List.filter_eq_nil_iff]
            intro c hc d
            exact h (List.any_eq_true.2 ⟨c, hc, d⟩)
          have o := ord.2 big i
          rw [none_there] at part o
          exact unchanged digit turn same n _ _ part o
      rw [canon_big digit n big]
      simp only [exch, listOf, made]
      by_cases fewB : B.length < 4
      · obtain ⟨l, hl, nd, mem⟩ := few_some digit hd (n := n) fewB s.distinct.2.1.nodup
        rw [hl]
        have there_is : there C l = l := by
          have : ∀ e ∈ l, (match change C e.1 with | some c => c.2.map fun v => (c.1, v) | none => some e) = some e := by
            intro e he
            have hb := (mem e).1 he
            split
            · next c hc =>
              obtain ⟨c1, q⟩ := change_some hc
              cases hv : c.2 with
              | none => rw [s.gone c c1 hv e hb] at q; cases q
              | some v => exact congrArg some (the_one s.distinct.2.1 (s.new c c1 v hv) hb q)
            · rfl
          exact (filterMap_id this)
        simp only
        rw [there_is, byTurn_is turn nd mem s.sorted, slotOf_canon digit (n + 1) (.inr fewB)]
      · rw [few_none digit hd (n := n) (by omega), canon_big digit n (by omega)]

/-- **Theorem.** And the whole map, whose first node is one of slots however few keys there are (`root_by_digits`): the slots that a change goes to are made, the others are the old ones. -/
theorem root_exch_is [EquivBEq K] (hd : ∀ m k, digit m k < 32) (same : ∀ n a b, (a == b) = true → digit n a = digit n b) (n : Nat) (C : List (K × Option V)) (A B : List (K × V))
    (s : Says turn C A B) (ord : ∀ i, InOrder digit turn n (C.filter fun c => digit n c.1 = i) (A.filter fun e => digit n e.1 = i)) (i : Nat) :
    (if C.any (fun c => digit n c.1 = i) then exch digit turn n (C.filter fun c => digit n c.1 = i) (canon digit n (A.filter fun e => digit n e.1 = i)) else canon digit n (A.filter fun e => digit n e.1 = i))
      = canon digit n (B.filter fun e => digit n e.1 = i) := by
  have part := s.part (n := n) (i := i) turn (same n)
  split
  · exact exch_is digit turn hd same n _ _ _ part (ord i)
  · next h =>
    have none_there : (C.filter fun c => digit n c.1 = i) = [] := by
      rw [List.filter_eq_nil_iff]
      intro c hc d
      exact h (List.any_eq_true.2 ⟨c, hc, d⟩)
    have o := ord i
    rw [none_there] at part o
    exact unchanged digit turn same n _ _ part o

end

/-- The list in the first slot of a node. -/
def firstList : Slot K V → Option (List (K × V))
  | .entries s => listOf (s 0)
  | _ => none

/-- **Control: a list that no change goes to, in another order.** Two files have the same keys, of which 0 and 1 share a list, and come to these two the other way round. With no change named
the new map keeps the old order there. So `InOrder` has to be asked for: it's `overtaken` in the code, and `lists_at_the_top`. With one of the two named it's right. -/
theorem bug_not_in_order :
    let digit (_ k : Nat) := if k < 2 then 0 else k
    let turn (k : Nat) := if k < 2 then 1 - k else k
    let old := canon digit 5 [(0, 7), (1, 8), (2, 0), (3, 0), (4, 0)]
    firstList (canon digit 5 [(1, 8), (0, 7), (2, 0), (3, 0), (4, 0)]) = some [(1, 8), (0, 7)]
    ∧ firstList (exch digit turn 5 [] old) = some [(0, 7), (1, 8)]
    ∧ firstList (exch digit turn 5 [(0, some 7)] old) = some [(1, 8), (0, 7)] := by
  refine ⟨?_, ?_, ?_⟩ <;> decide

/-- **Control: each symbol once by its first entry** makes another table. The symbols 0 and 1 have the same digits, and the first one has another entry after the second one's. -/
theorem bug_by_the_first_entry : let add (k : Nat) : Op Nat Nat := ⟨k, fun v => v.getD 0 + 1, true⟩
    run (fun _ _ => 0) 5 [add 0, add 1, add 0] = .collision [(1, 1), (0, 2)] ∧ run (fun _ _ => 0) 5 [ins (0, 2), ins (1, 1)] = .collision [(0, 2), (1, 1)] := ⟨rfl, rfl⟩

/-! ## Beside Lean's own

`Lean.PersistentHashMap.insert` and `alter` are `partial`, so nothing can be proved of them. They're run here beside the model, whenever Lean reads this file: steps by chance with keys
whose hashes have few digits in common, or many, and nine or more of them with the same hash, so that each depth is reached. -/

structure Key where
  id : Nat
  hash : UInt64
  /-- (What `==` doesn't see.) -/
  tag : Nat
instance : BEq Key := ⟨fun a b => a.id == b.id⟩
instance : Hashable Key := ⟨Key.hash⟩
/-- The root goes by `digitOf 5`, and the last nodes, which are seven deep, by none. -/
def digitOf (n : Nat) (k : Key) : Nat := (k.hash.toNat >>> (5 * (5 - n))) % 32

open Lean PersistentHashMap in
partial def isSame (x : Entry Key Nat (Node Key Nat)) (y : Slot Key Nat) : Bool := match x, y with
  | .null, .null => true
  | .entry k v, .entry k' v' => k.id == k'.id && k.tag == k'.tag && v == v'
  | .ref (.collision ks vs _), .collision l => ks.size == l.length && ((ks.toList.zip vs.toList).zip l).all fun ((k, v), (k', v')) => k.id == k'.id && k.tag == k'.tag && v == v'
  | .ref (.entries es), .entries s => es.size == 32 && (List.range 32).all fun i => isSame es[i]! (s i)
  | _, _ => false

def next (r : UInt64) : UInt64 := let r := r ^^^ (r <<< 13); let r := r ^^^ (r >>> 7); r ^^^ (r <<< 17)

/-- The key `id`; its hash goes by `like`: how many digits it has in common with others. -/
def keyOf (like id tag : Nat) : Key :=
  let r := next (next (UInt64.ofNat (id * 7919 + 104729)))
  { id, tag, hash := if id % 3 = 0 then 0x5a5a5a5a else (0x5a5a5a5a : UInt64) ^^^ (r <<< UInt64.ofNat (5 * like)) }

def tried (seed len : Nat) : Bool := Id.run do
  let mut r := next (UInt64.ofNat (seed * 2654435761 + 88172645463325252))
  let like := seed % 8
  let mut m : Lean.PersistentHashMap Key Nat := {}
  let mut s : Nat → Slot Key Nat := fun _ => .null
  for i in List.range len do
    r := next r
    let k := keyOf like ((r >>> 8).toNat % 40) i
    let o : Op Key Nat := if r % 2 = 0 then { key := k, new := fun _ => i, alters := false } else { key := k, new := fun v => v.getD 0 * 3 + i, alters := true }
    m := if o.alters then m.alter k fun v => some (o.new v) else m.insert k (o.new none)
    s := upd s (digitOf 5 o.key) (step digitOf 5 o (s (digitOf 5 o.key)))
  match m.root with
  | .entries es => return es.size == 32 && (List.range 32).all fun i => isSame es[i]! (s i)
  | _ => return false

#eval show IO Unit from do
  let bad := (List.range 400).filter fun seed => !tried seed (10 + seed % 90)
  unless bad.isEmpty do throw (IO.userError s!"Lean's own map is another one: {bad}")
  IO.println "400 runs of Lean's own `insert` and `alter` make what the model says"

#print axioms run_eq
#print axioms by_digits
#print axioms root_by_digits
#print axioms made_anew
#print axioms order_of_alters
#print axioms value
#print axioms exch_is
#print axioms root_exch_is
#print axioms bug_not_in_order
end Nodes
