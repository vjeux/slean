/-!
# The kernel reads an imported constant's terms by the rows of its file (`slean-kernel-lean/src/codec.rs`, spec 014 FR95, spec 017 FR83)

The kernel has its own store of terms. A constant's type, and its value once a check unfolds it, are read into that store: from Lean's objects, or, of a file whose objects are made as somebody
reads them, from the rows that they'd be made of, so that nobody makes them for the kernel alone. The walk is one function for both (`codec::new_expr`); what differs is where a node comes
from (`Form`), and that's all that this file says about the two: **by rows the kernel gets the very ids that it would get by the objects** (`by_rows_as_by_objects`), whatever it knew before, in
whichever order the two ways take turns.

* `read_is_right`: what a walk gives for a term stands for what the object there is. What's known of terms (`State.known`) goes by where an object is, or will be: so both ways find what either
  has read.
* `a_stop_does_no_harm`: a row that can't be read stops the walk, and what's known by then is right. So the kernel goes on with the objects, and reading that one ends the process with the file's
  name, as before.
* `each_step_is_nearer`: the walk by rows ends, whatever is in the file: a row refers to earlier ones, or it can't be read.
* `Controls`: with another place than the object's own, a term gets what's known of another one.

Names, levels and terms are one kind of tree here: a node has something of its own (which kind it is, a binder's info, a number, a text, which object of metadata), and parts. The order of the
parts is that in which the walk asks for them; the parts of a level or a name that a term has stand between those of the term.

## What it takes for granted, and who sees to that

* **An object of a region is made of its row** (`Made`): `slean_term::objects` says for each row which constructor it is and what each field is, one function for whoever makes objects of a file;
  `Region::address_of_expr` and its kin say where the object of a part lies, by the same sum as `Rows::expr`, which writes the field. The anonymous name and the level zero are scalars: a field
  has the scalar, and the walk by rows notes them at the place that their rows would have, where nothing lies and nobody else looks (`Made.field`; `Layout` of `proofs/PagesMadeWhenRead.lean`: no
  two of a region's things have a byte in common).
* **What a region's objects are stays so**: they're never freed and nobody writes there (spec 003 FR33), so what's known of an address holds for good, and the memo holds none of them.
* **A row refers to earlier ones, of its own table by the reader's check, and of the tables before it by their order** (`Rows.earlier`): `any_bytes_do_no_harm` of `proofs/rows-of-a-file`.
* **The store gives one id for one term, and it stands for that for good** (`Step.made`, `once`): `proofs/interner`.
* **A row whose object can't be made isn't read, either**: a variable's index past Lean's range (`ByRow::node` asks `term_data::expr_bvar`, as whoever makes the object), a level deeper than Lean's,
  a name whose number is from 2^64 on (a file with one has no region, but whether it has one is said by its head, which somebody may have made up).

That the kernel's walk by the objects gives Lean's term, kind by kind, isn't proved here: `each_kind_of_term_is_in_a_store_what_lean_has` asks it, and `the_kernel_reads_by_rows_what_leans_file_has` and
`every_kind_of_term_is_leans` ask it of the rows.

| here | in the code | as read |
|---|---|---|
| `Step.begins`, `Step.handed`, `Step.stops` | `ports/slean-kernel-lean/src/codec.rs` `new_expr` | `2fe086ff` |
| `Step.known`, `Step.below`, `Step.made` | `ports/slean-kernel-lean/src/codec.rs` `finish` | `da68999b` |
| the same: a node with its parts' ids | `ports/slean-kernel-lean/src/codec.rs` `node` | `49da3984` |
| the walk of a level | `ports/slean-kernel-lean/src/codec.rs` `level` | `0d448caf` |
| the walk of a name, by the rows | `ports/slean-kernel-lean/src/names.rs` `name_id_by_row` | `dbe979da` |
| `State.known`: a name's | `ports/slean-kernel-lean/src/nbe_bridge.rs` `MemoNames::remember_at` | `8dd1cc8b` |
| the same: a level's | `ports/slean-kernel-lean/src/nbe_bridge.rs` `Reader::memo_level` | `54d78456` |
| the same: a term's | `ports/slean-kernel-lean/src/nbe_bridge.rs` `Reader::memo_expr` | `745a5e05` |
| which way it reads, and that it goes on with the objects where it stops | `ports/slean-kernel-lean/src/nbe_bridge.rs` `Dec::expr` | `7650c62c` |
| `byRows` | `engines/slean-pages/src/by_row.rs` `ByRow::of` | `7277a428` |
| the same: a term's node | `engines/slean-pages/src/by_row.rs` `ByRow::node` | `8a2ef5dc` |
| the same: a level's | `engines/slean-pages/src/by_row.rs` `ByRow::level_node` | `4ccfef60` |
| the same: the levels of a constant | `engines/slean-pages/src/by_row.rs` `ByRow::levels_of` | `4974a18b` |
| the same: a name's | `engines/slean-pages/src/by_row.rs` `ByRow::name` | `f1e235c8` |
| `place`: a term's | `engines/slean-pages/src/region.rs` `Region::address_of_expr` | `06421025` |
| the same: a name's | `engines/slean-pages/src/region.rs` `Region::address_of_name` | `bc7632e3` |
| the same: a level's | `engines/slean-pages/src/region.rs` `Region::address_of_level` | `936efd9b` |
| the row of an address | `engines/slean-pages/src/region.rs` `Region::expr_at_address` | `825dddda` |
| `field`: a term's | `engines/slean-pages/src/plan.rs` `Plan::expr` | `c2ee1e6a` |
| the same: a name's | `engines/slean-pages/src/plan.rs` `Plan::name` | `4117cf35` |
| the same: a level's | `engines/slean-pages/src/plan.rs` `Plan::level` | `83a28548` |
| `Made.made`: a term's object | `engines/slean-term/src/objects.rs` `expr` | `24098633` |
| the same: a level's | `engines/slean-term/src/objects.rs` `level` | `d7faf805` |
| the same: a name's | `engines/slean-term/src/objects.rs` `name` | `7a4b428d` |
-/

namespace ReadByRows

/-- A term, a level or a name: what's in its node itself (its kind, a binder's info, a number, a text, which object of metadata), and its parts. -/
inductive Tree (Own : Type) where
  | node (own : Own) (parts : List (Tree Own))

variable {Own Addr Id H : Type}

/-! ## What's read -/

/-- What a walk reads: the node of each, with its parts in the order in which they're asked for, `none` where it can't be read; and where its object is,
or will be. What's known of one goes by that. -/
structure Form (Own Addr H : Type) where
  node : H → Option (Own × List H)
  place : H → Addr

/-- What the form `f` says of a node is what the object there is. -/
def Form.Honest (f : Form Own Addr H) (says : Addr → Tree Own) : Prop :=
  ∀ h o ps, f.node h = some (o, ps) → says (f.place h) = .node o (ps.map fun p => says (f.place p))

/-- The objects, each with what's in it and with its fields. -/
abbrev Heap (Own Addr : Type) := Addr → Option (Own × List Addr)

/-- What hangs from each object. -/
def Heap.Says (heap : Heap Own Addr) (says : Addr → Tree Own) : Prop := ∀ a o ps, heap a = some (o, ps) → says a = .node o (ps.map says)

/-- Read by the objects. -/
def objects (heap : Heap Own Addr) : Form Own Addr Addr := ⟨heap, id⟩

/-- A file's rows, all tables in one order: each refers to earlier ones. `none` for one that can't be read. -/
structure Rows (Own : Type) where
  row : Nat → Option (Own × List Nat)
  earlier : ∀ r o ps, row r = some (o, ps) → ∀ p ∈ ps, p < r

/-- Read by the rows. `place`: where the object of each row is, or will be. -/
def byRows (rows : Rows Own) (place : Nat → Addr) : Form Own Addr Nat := ⟨rows.row, place⟩

/-- What a region's objects are. `field r`: what an object has for its part `r`. -/
structure Made (rows : Rows Own) (place field : Nat → Addr) (heap : Heap Own Addr) : Prop where
  /-- Each is made of its row. -/
  made : ∀ r o ps, rows.row r = some (o, ps) → heap (place r) = some (o, ps.map field)
  /-- A field is where the part's object lies; or the part is a scalar, the anonymous name or the level zero. Then nothing lies at its place, which is no
  other one's, and what's known of that place is the scalar. -/
  field : ∀ r, field r = place r ∨ ∃ o, heap (field r) = some (o, []) ∧ heap (place r) = some (o, [])

theorem objects_honest {heap : Heap Own Addr} {says : Addr → Tree Own} (h : heap.Says says) : (objects heap).Honest says := h

theorem rows_honest {rows : Rows Own} {place field : Nat → Addr} {heap : Heap Own Addr} {says : Addr → Tree Own} (made : Made rows place field heap)
    (h : heap.Says says) : (byRows rows place).Honest says := by
  intro r o ps e
  have same : ∀ p, says (field p) = says (place p) := fun p => by
    rcases made.field p with e | ⟨o, e, e'⟩
    · rw [e]
    · rw [h _ _ _ e, h _ _ _ e']
  simpa [byRows, Function.comp_def, same] using h _ _ _ (made.made r o ps e)

/-! ## The walk -/

/-- One that's begun: its parts that aren't done yet, and what those are there that are. -/
structure Open (Own H Id : Type) where
  h : H
  own : Own
  left : List H
  done : List Id

/-- Where the walk is. -/
inductive At (H Id : Type) where
  /-- It comes to `h`, which isn't known. -/
  | comes (h : H)
  /-- It goes on with the last one that's begun. -/
  | goesOn
  /-- What it came to last is `i` there: for the one that waits for it, or that's the answer. -/
  | has (i : Id)
  /-- Something can't be read. -/
  | stops

/-- What each id of the store stands for; which are known; those that are begun, the last one first; and where it is. -/
structure State (Own Addr H Id : Type) where
  store : Id → Option (Tree Own)
  known : Addr → Option Id
  begun : List (Open Own H Id)
  at_ : At H Id

/-- The store `t` has all that `s` has. -/
def Later (s t : Id → Option (Tree Own)) : Prop := ∀ i x, s i = some x → t i = some x

def set [DecidableEq Addr] (k : Addr → Option Id) (a : Addr) (i : Id) : Addr → Option Id := fun x => if x = a then some i else k x

inductive Step [DecidableEq Addr] (f : Form Own Addr H) : State Own Addr H Id → State Own Addr H Id → Prop where
  /-- Its node is read. -/
  | begins {s k b h o ps} (e : f.node h = some (o, ps)) : Step f ⟨s, k, b, .comes h⟩ ⟨s, k, ⟨h, o, ps, []⟩ :: b, .goesOn⟩
  /-- The next part is known. -/
  | known {s k b h o p ps d i} (e : k (f.place p) = some i) : Step f ⟨s, k, ⟨h, o, p :: ps, d⟩ :: b, .goesOn⟩ ⟨s, k, ⟨h, o, ps, d ++ [i]⟩ :: b, .goesOn⟩
  /-- It isn't, or nobody has asked: so it comes first. -/
  | below {s k b h o p ps d} : Step f ⟨s, k, ⟨h, o, p :: ps, d⟩ :: b, .goesOn⟩ ⟨s, k, ⟨h, o, p :: ps, d⟩ :: b, .comes p⟩
  /-- All are done: the store gives an id for the node with theirs, and that's known from now on (or it isn't noted). -/
  | made {s t k k' b h o d i} (later : Later s t) (gives : ∀ ts, d.map s = ts.map some → t i = some (.node o ts))
      (note : k' = k ∨ k' = set k (f.place h) i) : Step f ⟨s, k, ⟨h, o, [], d⟩ :: b, .goesOn⟩ ⟨t, k', b, .has i⟩
  /-- The part that the last one waited for is done. -/
  | handed {s k b h o p ps d i} : Step f ⟨s, k, ⟨h, o, p :: ps, d⟩ :: b, .has i⟩ ⟨s, k, ⟨h, o, ps, d ++ [i]⟩ :: b, .goesOn⟩
  /-- Something of what it's at can't be read: its row, a text that the row refers to. -/
  | stops {s k b a} : Step f ⟨s, k, b, a⟩ ⟨s, k, b, .stops⟩

inductive Runs [DecidableEq Addr] (f : Form Own Addr H) : State Own Addr H Id → State Own Addr H Id → Prop where
  | start {a} : Runs f a a
  | step {a b c} (h : Runs f a b) (h' : Step f b c) : Runs f a c

/-! ## It's right -/

/-- What's known of an address is what the object there is. -/
def Knows (says : Addr → Tree Own) (s : Id → Option (Tree Own)) (k : Addr → Option Id) : Prop := ∀ a i, k a = some i → s i = some (says a)

/-- Those that are begun wait for one another, and the last one for `h`. -/
def Waits (root : H) : List (Open Own H Id) → H → Prop
  | [], h => h = root
  | x :: b, h => (∃ ps, x.left = h :: ps) ∧ Waits root b x.h

/-- What's done of one that's begun is right. -/
def Half (f : Form Own Addr H) (says : Addr → Tree Own) (s : Id → Option (Tree Own)) (x : Open Own H Id) : Prop :=
  ∃ ps, f.node x.h = some (x.own, ps ++ x.left) ∧ x.done.map s = ps.map fun p => some (says (f.place p))

def Right (f : Form Own Addr H) (says : Addr → Tree Own) (root : H) (a : State Own Addr H Id) : Prop :=
  Knows says a.store a.known ∧ (∀ x ∈ a.begun, Half f says a.store x) ∧
  match a.at_ with
  | .comes h => Waits root a.begun h
  | .goesOn => ∃ x b, a.begun = x :: b ∧ Waits root b x.h
  | .has i => ∃ h, Waits root a.begun h ∧ a.store i = some (says (f.place h))
  | .stops => True

theorem Half.later {f : Form Own Addr H} {says : Addr → Tree Own} {s t : Id → Option (Tree Own)} {x : Open Own H Id} (l : Later s t)
    (h : Half f says s x) : Half f says t x := by
  obtain ⟨ps, e, d⟩ := h
  refine ⟨ps, e, ?_⟩
  rw [← d]
  refine List.map_congr_left fun i hi => ?_
  have : s i ∈ x.done.map s := List.mem_map_of_mem hi
  rw [d] at this
  obtain ⟨p, _, hp⟩ := List.mem_map.1 this
  rw [← hp, l _ _ hp.symm]

theorem Half.next {f : Form Own Addr H} {says : Addr → Tree Own} {s : Id → Option (Tree Own)} {h : H} {o : Own} {p : H} {ps : List H} {d : List Id} {i : Id}
    (g : Half f says s ⟨h, o, p :: ps, d⟩) (e : s i = some (says (f.place p))) : Half f says s ⟨h, o, ps, d ++ [i]⟩ := by
  obtain ⟨qs, hn, hd⟩ := g
  exact ⟨qs ++ [p], by simpa using hn, by simp_all⟩

theorem Step.right [DecidableEq Addr] {f : Form Own Addr H} {says : Addr → Tree Own} (honest : f.Honest says) {root : H} {a b : State Own Addr H Id}
    (g : Right f says root a) (st : Step f a b) : Right f says root b := by
  obtain ⟨hk, hb, ha⟩ := g
  cases st with
  | begins e =>
    refine ⟨hk, ?_, _, _, rfl, ha⟩
    intro x hx
    rcases List.mem_cons.1 hx with rfl | hx
    · exact ⟨[], by simpa using e, rfl⟩
    · exact hb x hx
  | known e =>
    obtain ⟨x, b, eq, w⟩ := ha
    cases eq
    refine ⟨hk, ?_, _, _, rfl, w⟩
    intro x hx
    rcases List.mem_cons.1 hx with rfl | hx
    · exact (hb _ (List.mem_cons_self ..)).next (hk _ _ e)
    · exact hb x (List.mem_cons_of_mem _ hx)
  | below =>
    obtain ⟨x, b, eq, w⟩ := ha
    cases eq
    exact ⟨hk, hb, ⟨_, rfl⟩, w⟩
  | @made s t k k' b h o d i later gives note =>
    obtain ⟨x, b, eq, w⟩ := ha
    cases eq
    obtain ⟨ps, hn, hd⟩ := hb _ (List.mem_cons_self ..)
    have is : t i = some (says (f.place h)) := by
      rw [honest h o ps (by simpa using hn)]
      exact gives _ (by simpa [Function.comp_def] using hd)
    refine ⟨?_, fun x hx => (hb x (List.mem_cons_of_mem _ hx)).later later, h, w, is⟩
    intro a j e
    rcases note with rfl | rfl
    · exact later _ _ (hk a j e)
    · simp only [set] at e
      split at e
      · rename_i ha
        cases e
        rw [ha]
        exact is
      · exact later _ _ (hk a j e)
  | handed =>
    obtain ⟨h', ⟨⟨ps', eq⟩, w⟩, is⟩ := ha
    cases eq
    refine ⟨hk, ?_, _, _, rfl, w⟩
    intro x hx
    rcases List.mem_cons.1 hx with rfl | hx
    · exact (hb _ (List.mem_cons_self ..)).next is
    · exact hb x (List.mem_cons_of_mem _ hx)
  | stops => exact ⟨hk, hb, trivial⟩

theorem Runs.right [DecidableEq Addr] {f : Form Own Addr H} {says : Addr → Tree Own} (honest : f.Honest says) {root : H} {a b : State Own Addr H Id}
    (g : Right f says root a) (st : Runs f a b) : Right f says root b := by
  induction st with
  | start => exact g
  | step _ h ih => exact h.right honest ih

/-- **A walk gives the id of what it was asked for**, whichever way it reads: from what's known, if that's right, to an id that stands for what the object at
its place is; and what's known then is right again. -/
theorem read_is_right [DecidableEq Addr] {f : Form Own Addr H} {says : Addr → Tree Own} (honest : f.Honest says) {root : H} {s t : Id → Option (Tree Own)}
    {k k' : Addr → Option Id} {i : Id} (g : Knows says s k) (st : Runs f ⟨s, k, [], .comes root⟩ ⟨t, k', [], .has i⟩) :
    t i = some (says (f.place root)) ∧ Knows says t k' := by
  obtain ⟨hk, _, h, rfl, is⟩ := st.right honest (root := root) ⟨g, by simp, rfl⟩
  exact ⟨is, hk⟩

/-- **Where it stops, nothing is lost**: what's known by then is right. So whoever goes on with the objects, or begins again with anything else, has what
`read_is_right` asks for. -/
theorem a_stop_does_no_harm [DecidableEq Addr] {f : Form Own Addr H} {says : Addr → Tree Own} (honest : f.Honest says) {root : H} {s : Id → Option (Tree Own)}
    {k : Addr → Option Id} {b : State Own Addr H Id} (g : Knows says s k) (st : Runs f ⟨s, k, [], .comes root⟩ b) : Knows says b.store b.known :=
  (st.right honest (root := root) ⟨g, by simp, rfl⟩).1

/-- **By rows it's the id that the objects have.** `r` was read by the rows, and at some later time somebody reads its object, with whatever is known then: the
two ids are one, in a store that has one for each term. -/
theorem by_rows_as_by_objects [DecidableEq Addr] {rows : Rows Own} {place field : Nat → Addr} {heap : Heap Own Addr} {says : Addr → Tree Own}
    (made : Made rows place field heap)
    (h : heap.Says says) {r : Nat} {s t u v : Id → Option (Tree Own)} {k k' l l' : Addr → Option Id} {i j : Id} (gk : Knows says s k) (gl : Knows says u l)
    (one : Runs (byRows rows place) ⟨s, k, [], .comes r⟩ ⟨t, k', [], .has i⟩) (later : Later t v)
    (two : Runs (objects heap) ⟨u, l, [], .comes (place r)⟩ ⟨v, l', [], .has j⟩)
    (once : ∀ i j x, v i = some x → v j = some x → i = j) : i = j := by
  have hi := (read_is_right (rows_honest made h) gk one).1
  have hj := (read_is_right (objects_honest h) gl two).1
  exact once i j _ (later _ _ hi) hj

/-! ## It ends

Whatever is known, and whatever the store gives. A walk by the objects ends for the same reason: an object is made after its fields. -/

/-- What's to be done for row `r`, if nothing below it is known. -/
def Rows.work (rows : Rows Own) (r : Nat) : Nat :=
  match h : rows.row r with
  | none => 1
  | some (_, ps) => 2 + (ps.attach.map fun ⟨p, _⟩ => rows.work p + 2).sum
termination_by r
decreasing_by exact rows.earlier r _ ps h p (by assumption)

/-- And for these parts of one. -/
def Rows.works (rows : Rows Own) (ps : List Nat) : Nat := (ps.map fun p => rows.work p + 2).sum

theorem Rows.work_eq {rows : Rows Own} {r : Nat} {o : Own} {ps : List Nat} (h : rows.row r = some (o, ps)) : rows.work r = 2 + rows.works ps := by
  rw [Rows.work]
  split
  · simp_all
  · rename_i h'
    rw [h] at h'
    cases h'
    simp [Rows.works]

/-- What's left of those that wait: the part that each waits for is below. -/
def Rows.waiting (rows : Rows Own) : List (Open Own Nat Id) → Nat
  | [] => 0
  | x :: b => 2 + rows.works x.left.tail + rows.waiting b

/-- What's left. -/
def Rows.left (rows : Rows Own) (a : State Own Addr Nat Id) : Nat :=
  match a.at_, a.begun with
  | .comes h, b => 1 + rows.work h + rows.waiting b
  | .goesOn, x :: b => 1 + rows.works x.left + 1 + rows.waiting b
  | .goesOn, [] => 1
  | .has _, b => 1 + rows.waiting b
  | .stops, _ => 0

/-- **Each step brings it nearer to its end.** (The last kind of step is one that ends it.) -/
theorem each_step_is_nearer [DecidableEq Addr] {rows : Rows Own} {place : Nat → Addr} {a b : State Own Addr Nat Id} (st : Step (byRows rows place) a b)
    (goes : ∀ s k l, a ≠ ⟨s, k, l, .stops⟩) : rows.left b < rows.left a := by
  cases st with
  | begins e =>
    have := Rows.work_eq (rows := rows) e
    simp only [Rows.left]
    omega
  | known e =>
    simp only [Rows.left, Rows.works, List.map_cons, List.sum_cons]
    omega
  | below =>
    simp only [Rows.left, Rows.waiting, Rows.works, List.map_cons, List.sum_cons, List.tail_cons]
    omega
  | made later gives note =>
    simp only [Rows.left, Rows.works, List.map_nil, List.sum_nil]
    omega
  | handed =>
    simp only [Rows.left, Rows.waiting, List.tail_cons]
    omega
  | @stops s k l at_ =>
    cases at_ with
    | comes h => simp only [Rows.left]; omega
    | goesOn => cases l <;> simp only [Rows.left] <;> omega
    | has i => simp only [Rows.left]; omega
    | stops => exact absurd rfl (goes s k l)

/-! ## The other way round it would go wrong

What's known has to go by where the object is, for it's asked about by both ways; and a row has to be what its object is made of. -/

namespace Controls

/-- Two rows, `a` and `b`, whose objects lie at 10 and 11, and a store that has `a` as 0 and `b` as 1. -/
def rows : Rows String where
  row r := if r = 0 then some ("a", []) else if r = 1 then some ("b", []) else none
  earlier r o ps e p hp := by
    split at e
    · simp_all
    · split at e <;> simp_all
def store : Nat → Option (Tree String) := fun | 0 => some (.node "a" []) | 1 => some (.node "b" []) | _ => none
def heap : Heap String Nat := fun | 10 => some ("a", []) | 11 => some ("b", []) | _ => none

/-- With the rows' own numbers in place of the objects' addresses, row 1 is noted at 1; and with one file's row 1 at the place of the other's, whoever asks
about `b` gets what's known of `a`. -/
theorem a_wrong_place : Runs (byRows rows fun _ => 10) ⟨store, fun x => if x = 10 then some 0 else none, [⟨1, "c", [1], []⟩], .goesOn⟩
    ⟨store, fun x => if x = 10 then some 0 else none, [⟨1, "c", [], [0]⟩], .goesOn⟩ := by
  exact .step .start (.known (by simp [byRows]))

/-- But at its own it isn't known. -/
theorem its_own_place (i : Nat) : ¬ Step (byRows rows fun r => 10 + r) ⟨store, fun x => if x = 10 then some 0 else none, [⟨1, "c", [1], []⟩], .goesOn⟩
    ⟨store, fun x => if x = 10 then some 0 else none, [⟨1, "c", [], [i]⟩], .goesOn⟩ := by
  intro st
  cases st with
  | known e => simp [byRows] at e

end Controls

end ReadByRows

#print axioms ReadByRows.read_is_right
#print axioms ReadByRows.a_stop_does_no_harm
#print axioms ReadByRows.by_rows_as_by_objects
#print axioms ReadByRows.each_step_is_nearer
#print axioms ReadByRows.Controls.its_own_place
