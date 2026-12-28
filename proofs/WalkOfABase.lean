/-!
# What the walk of a shared import passes over (spec 044 FR19)

Modules that run beside each other in one process share the import that they have in common. Before the first one goes on with
it, a walk through the extensions' states looks for what no session may share: a reference cell, a promise, a task that hasn't
ended, a thunk without a value, an external object. A state that reaches one is made anew for each session.

The walk goes through each object once, however many states lead to it, and marks those that lead to such a thing. `none_is_missed`: a state that
isn't marked leads to none, whatever the walks of the states before it have read. `marked_with_reason`: and one that's marked does lead to one, or to a cycle, so
none is made anew for nothing. `answers_stay`: what's said of a state stays so while the next ones are walked. `walk_ends`: with finitely many objects, each walk ends.
That's for any objects, and cycles included.

Three quarters of the objects that the walk went through were made by the reader of a pack (`PackMat`): expressions, names,
entries. They lie in memory that
holds nothing else (`alloc::persistent`), and the walk passes over them by their address, without reading them. This file proves
for any objects, cycles included, that it finds the same states as if it went through them: what the reader makes holds only
what it made before, or a number, and it makes no cell, promise, waiting task, external object, or thunk without its value. (Entries that are built later
go into an array that lies outside, empty until then: what it holds in the end is the reader's as well.)

A constant's type, its value and a recursor's rules have only an address each until somebody reads them (spec 017 FR83,
`PagesMadeWhenRead.lean`). That address lies in a mapping of a file in memory, so the walk passes over it as over a mapped
`.olean` file, and no page is made for its sake. What would be there is `Made`, too: a name, a level or an expression, which hold
rows before their own in the pack, and numbers and metadata that the reader has made.

Not here: that nothing changes while the walk looks (the session that made the import waits for it, and what the reader made is
never written again: spec 003 FR33), and what a mapped `.olean` file holds, which was passed over before. `SLEAN_DEBUG=recheck`
walks both ways and compares, and looks at every object of that memory for its kind.

| here | in the code | as read |
|---|---|---|
| `its`, `next` | `engines/lean-obj/src/finish.rs` `step` | `79910b5d` |
| `Walk.turn`, `Walk.Goes`: the walk of one state | `engines/lean-obj/src/finish.rs` `Walk::finds` | `a2ed379a` |
| `Walks`: that of all, one after the other | `ports/slean-lean/src/env/session_base.rs` `slots_to_refresh` | `22d39d41` |
| `past`: which are passed over | `ports/slean-lean/src/env/session_base.rs` `facts` | `e58e3e68` |
| `past`: by the address | `engines/slean-rt-core/src/alloc.rs` `was_made_persistent` | `16eabecf` |
| `past`: that memory has only what `f` made | `engines/slean-rt-core/src/alloc.rs` `objects_from` | `8c40866a` |
| the same: a segment says whose it is | `engines/slean-rt-core/src/alloc.rs` `new_region` | `517d5428` |
| `Made`: the reader runs in it | `ports/slean-lean/src/env/pack_read.rs` `PackMat::with` | `f47c5453` |
| `Made`: each kind of value | `ports/slean-lean/src/env/pack_read.rs` `Builder::value` | `c1464bab` |
| `Made`: what a value holds | `ports/slean-lean/src/env/pack_read.rs` `Builder::obj` | `420e7805` |
| `Made`: a module's parts | `ports/slean-lean/src/env/pack_read.rs` `PackMat::parts_of_range` | `53a49a76` |
| `Made`: a constant | `ports/slean-lean/src/env/pack_read.rs` `Builder::constant` | `db4b6000` |
| `Made`: the list of a module's parts | `ports/slean-lean/src/env/pack_read.rs` `extend_kept` | `fb05d932` |
| `Made`: a module's trees of names | `ports/slean-lean/src/env/pack_read.rs` `Builder::tree` | `b851764d` |
| the same: each node after all below it | `engines/slean-base/src/const_trie.rs` `tree_of` | `dd20ac79` |
| the same: a node holds the name, the constant and those below it | `ports/slean-lean/src/env/pack_read.rs` `ByRows::make` | `5c0a21f2` |
| the same: its object | `engines/slean-rt/src/containers/const_trie.rs` `trie_of` | `702e96f0` |
| the same: its object | `engines/slean-rt/src/containers/const_trie.rs` `trie_mk` | `83c8c8ff` |
| `Made`: a text | `ports/slean-lean/src/env/pack_read.rs` `Builder::str` | `192e8dfd` |
| `Made`: a large number | `ports/slean-lean/src/env/pack_read.rs` `Builder::big_nat` | `04790aea` |
| `Made`: a name | `ports/slean-lean/src/env/pack_read.rs` `Builder::build_name` | `589340bc` |
| `Made`: a level | `ports/slean-lean/src/env/pack_read.rs` `Builder::level` | `fc047a94` |
| `Made`: a list of levels | `ports/slean-lean/src/env/pack_read.rs` `Builder::level_list` | `3f0e7e88` |
| `Made`: a piece of a text | `ports/slean-lean/src/env/pack_read.rs` `Builder::substring` | `a2a47869` |
| `Made`: a place in a source | `ports/slean-lean/src/env/pack_read.rs` `Builder::source_info` | `70e75bff` |
| `Made`: syntax | `ports/slean-lean/src/env/pack_read.rs` `Builder::syntax` | `a6d69abd` |
| `Made`: an expression's metadata | `ports/slean-lean/src/env/pack_read.rs` `Builder::mdata` | `72bdd18d` |
| `Made`: an expression, what it holds before it | `ports/slean-lean/src/env/pack_read.rs` `Builder::expr` | `e0859564` |
| `Made`: what an expression holds | `engines/slean-term/src/objects.rs` `expr` | `24098633` |
| the same of a level | `engines/slean-term/src/objects.rs` `level` | `d7faf805` |
| the same of a name | `engines/slean-term/src/objects.rs` `name` | `7a4b428d` |
| `Made`: the expressions that one holds | `ports/slean-lean/src/env/pack_read.rs` `Heap::expr` | `f246a0c6` |
| `Made`: its numbers | `ports/slean-lean/src/env/pack_read.rs` `Heap::number` | `40508bbd` |
| `Made`: a constructor of these | `ports/slean-lean/src/env/pack_read.rs` `Heap::make` | `6566d3ba` |
| the same: where it's allocated | `engines/lean-obj/src/obj.rs` `Obj::of_ctor` | `989e5c12` |
| `Made`: a constant's terms, or their addresses | `ports/slean-lean/src/env/pack_read.rs` `OfConstant::expr` | `8aaee456` |
| `Made`: a constant's object | `ports/slean-leanobj/src/decl.rs` `constant_obj` | `5436353b` |
| `Made`: entries, now or later | `ports/slean-lean/src/env/pack_read.rs` `Builder::entries` | `8522d728` |
| `Made`: those that come later | `ports/slean-lean/src/env/pack_read.rs` `Builder::elements` | `a37f4e03` |
-/

namespace WalkOfABase

variable {Ob : Type}

structure Heap (Ob : Type) where
  /-- What the walk goes on to from an object: what it holds, a thunk's value, a finished task's value. -/
  next : Ob → List Ob
  /-- No session may share it. -/
  its : Ob → Prop

/-- The walk comes from `r` to `o`, not entering what is `past`. -/
inductive Reaches (h : Heap Ob) (past : Ob → Prop) : Ob → Ob → Prop where
  | here {o} (e : ¬ past o) : Reaches h past o o
  | on {r c o} (e : ¬ past r) (m : c ∈ h.next r) (w : Reaches h past c o) : Reaches h past r o

/-- What the reader of a pack makes, each object out of such as were there before. -/
inductive Made (h : Heap Ob) : Ob → Prop where
  | of {o} (kind : ¬ h.its o) (holds : ∀ c, c ∈ h.next o → Made h c) : Made h o

/-- From what the reader made, one comes to nothing else. -/
theorem made_holds_made {h : Heap Ob} {past : Ob → Prop} {r o : Ob} (w : Reaches h past r o) (m : Made h r) : Made h o := by
  induction w with
  | here => exact m
  | on _ c _ ih =>
    cases m with
    | of _ holds => exact ih (holds _ c)

/-- What is found is there, whatever is passed over. -/
theorem finds_nothing_else {h : Heap Ob} {past : Ob → Prop} {r o : Ob} (w : Reaches h past r o) :
    Reaches h (fun _ => False) r o := by
  induction w with
  | here => exact .here id
  | on _ c _ ih => exact .on id c ih

/-- **Theorem.** If only what the reader made is passed over, the walk finds in each state what it would find if it entered
everything. -/
theorem passing_over_changes_no_answer {h : Heap Ob} {past : Ob → Prop} (made : ∀ o, past o → Made h o) (r o : Ob) (k : h.its o) :
    Reaches h past r o ↔ Reaches h (fun _ => False) r o := by
  refine ⟨finds_nothing_else, fun w => ?_⟩
  have not_past {a : Ob} (w : Reaches h (fun _ => False) a o) : ¬ past a := fun p => by
    cases made_holds_made w (made a p) with
    | of kind _ => exact kind k
  induction w with
  | here => exact .here (not_past (.here id))
  | on _ c w ih => exact .on (not_past (.on id c w)) c (ih k not_past)

/-- From `a`, one comes to `b` in one step or more. -/
inductive Comes (h : Heap Ob) : Ob → Ob → Prop where
  | one {a b} (m : b ∈ h.next a) : Comes h a b
  | on {a b c} (m : b ∈ h.next a) (w : Comes h b c) : Comes h a c

theorem Comes.then {h : Heap Ob} {a b c : Ob} (w : Comes h a b) (m : c ∈ h.next b) : Comes h a c := by
  induction w with
  | one k => exact .on k (.one m)
  | on k _ ih => exact .on k (ih m)

/-- **Theorem.** What the reader made lies on no cycle. (A state that leads to one is the walk's to find, too: it misses none.) -/
theorem made_on_no_cycle {h : Heap Ob} {o : Ob} (m : Made h o) : ¬ Comes h o o := by
  induction m with
  | of _ _ ih =>
    intro w
    cases w with
    | one k => exact ih _ k (.one k)
    | on k w => exact ih _ k (w.then k)

/-! ## The walk itself -/

inductive Visit (Ob : Type) where
  | enter (o : Ob)
  | leave (o : Ob)

/-- What's kept from one state's walk to the next (`seen`, `open_`, `found`), and what's left of this one. -/
structure Walk (Ob : Type) where
  seen : Ob → Bool := fun _ => false
  open_ : Ob → Bool := fun _ => false
  found : Ob → Bool := fun _ => false
  todo : List (Visit Ob) := []

section
variable [DecidableEq Ob] (h : Heap Ob) [DecidablePred h.its] (past : Ob → Prop) [DecidablePred past]

/-- One round of the loop in `mutable_in`. (`past`: scalars, too.) -/
def Walk.turn (w : Walk Ob) : Option (Walk Ob) := match w.todo with
  | [] => none
  | .enter o :: rest =>
    if past o ∨ w.seen o then some { w with todo := rest }
    else if h.its o then some { w with seen := fun x => x = o || w.seen x, found := fun x => x = o || w.found x, todo := rest }
    else some { w with seen := fun x => x = o || w.seen x, open_ := fun x => x = o || w.open_ x, todo := ((h.next o).map .enter).reverse ++ .leave o :: rest }
  | .leave o :: rest =>
    let open_ := fun x => x ≠ o && w.open_ x
    let w := { w with open_, todo := rest }
    if (h.next o).any fun n => w.found n || open_ n then some { w with found := fun x => x = o || w.found x } else some w

/-- From `w` it gets to `w'`. -/
inductive Walk.Goes : Walk Ob → Walk Ob → Prop where
  | here (w) : Walk.Goes w w
  | on {a b c} (t : a.turn h past = some b) (g : Walk.Goes b c) : Walk.Goes a c

/-- All states, one after the other, each from its root. -/
inductive Walks : List Ob → Walk Ob → Prop where
  | none : Walks [] {}
  | one {rs w w'} (r : Ob) (before : Walks rs w) (g : Walk.Goes h past { w with todo := [.enter r] } w') (over : w'.todo = []) : Walks (r :: rs) w'

end

variable {h : Heap Ob} {past : Ob → Prop} {w w' : Walk Ob}

/-- Who's left in the list, the last one to come first. -/
def leaves : List (Visit Ob) → List Ob
  | [] => []
  | .enter _ :: l => leaves l
  | .leave o :: l => o :: leaves l

/-- An object that's done, and leads to nothing that no session may share. -/
def Walk.clean (w : Walk Ob) (o : Ob) : Prop := w.seen o = true ∧ w.open_ o = false ∧ w.found o = false

/-- Each one that's left holds only what's past, what was seen, or what is entered before it's left. -/
def Waits (h : Heap Ob) (past : Ob → Prop) (seen : Ob → Bool) : List (Visit Ob) → List Ob → Prop
  | [], _ => True
  | .enter o :: l, above => Waits h past seen l (o :: above)
  | .leave o :: l, above => (∀ n ∈ h.next o, past n ∨ seen n = true ∨ n ∈ above) ∧ Waits h past seen l above

structure Fine (h : Heap Ob) (past : Ob → Prop) (w : Walk Ob) : Prop where
  /-- What's done and not found may be shared, and holds nothing else than that. -/
  clean : ∀ o, w.clean o → ¬ h.its o ∧ ∀ n ∈ h.next o, past n ∨ w.clean n
  waits : Waits h past w.seen w.todo []
  isOpen : ∀ o, w.open_ o = true ↔ o ∈ leaves w.todo
  once : (leaves w.todo).Nodup
  ofOpen : ∀ o, w.open_ o = true → w.seen o = true ∧ w.found o = false ∧ ¬ h.its o
  ofFound : ∀ o, w.found o = true → w.seen o = true

theorem Waits.more {s s' : Ob → Bool} (k : ∀ o, s o = true → s' o = true) : ∀ (l : List (Visit Ob)) {a b : List Ob},
    (∀ x ∈ a, x ∈ b ∨ past x ∨ s' x = true) → Waits h past s l a → Waits h past s' l b
  | [], _, _, _, _ => trivial
  | .enter o :: l, _, _, ab, g => Waits.more k l (fun x hx => (List.mem_cons.mp hx).elim (fun e => .inl (e ▸ List.mem_cons_self ..))
      fun hx => (ab x hx).elim (fun h => .inl (List.mem_cons_of_mem _ h)) .inr) (show Waits h past s l (o :: _) from g)
  | .leave _ :: l, _, _, ab, g => ⟨fun n hn => (g.1 n hn).elim .inl fun q => q.elim (fun q => .inr (.inl (k n q))) fun q =>
      (ab n q).elim (fun q => .inr (.inr q)) fun q => q.elim .inl fun q => .inr (.inl q), Waits.more k l ab g.2⟩

theorem leaves_enters (l : List Ob) (rest : List (Visit Ob)) : leaves ((l.map .enter).reverse ++ rest) = leaves rest := by
  induction l generalizing rest with
  | nil => rfl
  | cons a l ih => rw [List.map_cons, List.reverse_cons, List.append_assoc, ih]; rfl

theorem waits_enters {s : Ob → Bool} (l : List Ob) : ∀ (rest : List (Visit Ob)) (above : List Ob), Waits h past s rest (l ++ above) →
    Waits h past s ((l.map .enter).reverse ++ rest) above := by
  induction l with
  | nil => exact fun _ _ g => g
  | cons a l ih =>
    intro rest above g
    rw [List.map_cons, List.reverse_cons, List.append_assoc]
    exact ih ([Visit.enter a] ++ rest) above (show Waits h past s rest (a :: (l ++ above)) from g)

variable [DecidableEq Ob] [DecidablePred h.its] [DecidablePred past]

/-- What a round does. -/
theorem turn_is (t : w.turn h past = some w') :
    (∃ o rest, w.todo = .enter o :: rest ∧ (past o ∨ w.seen o = true) ∧ w' = { w with todo := rest }) ∨
    (∃ o rest, w.todo = .enter o :: rest ∧ ¬ past o ∧ w.seen o = false ∧ h.its o ∧
      w' = { w with seen := fun x => x = o || w.seen x, found := fun x => x = o || w.found x, todo := rest }) ∨
    (∃ o rest, w.todo = .enter o :: rest ∧ ¬ past o ∧ w.seen o = false ∧ ¬ h.its o ∧
      w' = { w with seen := fun x => x = o || w.seen x, open_ := fun x => x = o || w.open_ x, todo := ((h.next o).map .enter).reverse ++ .leave o :: rest }) ∨
    (∃ o rest, w.todo = .leave o :: rest ∧ (∃ n ∈ h.next o, w.found n = true ∨ (n ≠ o ∧ w.open_ n = true)) ∧
      w' = { w with open_ := fun x => x ≠ o && w.open_ x, found := fun x => x = o || w.found x, todo := rest }) ∨
    ∃ o rest, w.todo = .leave o :: rest ∧ (∀ n ∈ h.next o, w.found n = false ∧ (n = o ∨ w.open_ n = false)) ∧
      w' = { w with open_ := fun x => x ≠ o && w.open_ x, todo := rest } := by
  unfold Walk.turn at t
  split at t
  · cases t
  · next o rest e =>
    split at t
    · next c => cases t; exact .inl ⟨o, rest, e, c, rfl⟩
    · next c =>
      have c1 : ¬ past o := fun q => c (.inl q)
      have c2 : w.seen o = false := Bool.eq_false_iff.mpr fun q => c (.inr q)
      split at t
      · next i => cases t; exact .inr (.inl ⟨o, rest, e, c1, c2, i, rfl⟩)
      · next i => cases t; exact .inr (.inr (.inl ⟨o, rest, e, c1, c2, i, rfl⟩))
  · next o rest e =>
    dsimp only at t
    split at t
    · next c =>
      cases t
      obtain ⟨n, hn, q⟩ := List.any_eq_true.mp c
      refine .inr (.inr (.inr (.inl ⟨o, rest, e, ⟨n, hn, ?_⟩, rfl⟩)))
      simpa using q
    · next c =>
      cases t
      refine .inr (.inr (.inr (.inr ⟨o, rest, e, fun n hn => ?_, rfl⟩)))
      have q := fun k => c (List.any_eq_true.mpr ⟨n, hn, k⟩)
      cases f : w.found n
      · refine ⟨rfl, ?_⟩
        by_cases e : n = o
        · exact .inl e
        · right; cases p : w.open_ n
          · rfl
          · exact absurd (by simp [f, e, p]) q
      · exact absurd (by simp [f]) q

/-- Nothing that's done changes any more. -/
theorem turn_keeps (g : Fine h past w) (t : w.turn h past = some w') {o : Ob} :
    (w.seen o = true → w'.seen o = true) ∧ (w.clean o → w'.clean o) ∧ (w.found o = true → w'.found o = true) := by
  rcases turn_is t with ⟨x, rest, e, c, rfl⟩ | ⟨x, rest, e, c1, c2, i, rfl⟩ | ⟨x, rest, e, c1, c2, i, rfl⟩ | ⟨x, rest, e, c, rfl⟩ | ⟨x, rest, e, c, rfl⟩
  · exact ⟨id, id, id⟩
  · refine ⟨fun q => by simp [q], fun ⟨a, b, c⟩ => ?_, fun q => by simp [q]⟩
    have n : o ≠ x := fun q => by rw [q, c2] at a; cases a
    exact ⟨by simp [a], b, by simp [n, c]⟩
  · refine ⟨fun q => by simp [q], fun ⟨a, b, c⟩ => ?_, id⟩
    have n : o ≠ x := fun q => by rw [q, c2] at a; cases a
    exact ⟨by simp [a], by simp [n, b], c⟩
  · refine ⟨id, fun ⟨a, b, c⟩ => ?_, fun q => by simp [q]⟩
    have n : o ≠ x := fun q => by
      have := (g.isOpen x).mpr (by rw [e]; exact List.mem_cons_self ..)
      rw [q, this] at b; cases b
    exact ⟨a, by simp [b], by simp [n, c]⟩
  · exact ⟨id, fun ⟨a, b, c⟩ => ⟨a, by simp [b], c⟩, id⟩

theorem Fine.turn (g : Fine h past w) (t : w.turn h past = some w') : Fine h past w' := by
  have k := fun o => turn_keeps g t (o := o)
  rcases turn_is t with ⟨x, rest, e, c, rfl⟩ | ⟨x, rest, e, c1, c2, i, rfl⟩ | ⟨x, rest, e, c1, c2, i, rfl⟩ | ⟨x, rest, e, c, rfl⟩ | ⟨x, rest, e, c, rfl⟩
  · have wt := g.waits; rw [e] at wt
    exact ⟨g.clean, Waits.more (fun _ => id) rest (fun y hy => by cases List.mem_singleton.mp hy; exact .inr c) (show Waits h past w.seen rest [x] from wt),
      fun o => by rw [g.isOpen, e]; exact Iff.rfl, by have := g.once; rw [e] at this; exact this, g.ofOpen, g.ofFound⟩
  · have wt := g.waits; rw [e] at wt
    refine ⟨fun o hc => ?_, Waits.more (fun o q => by simp [q]) rest (fun y hy => by cases List.mem_singleton.mp hy; exact .inr (.inr (by simp))) (show Waits h past w.seen rest [x] from wt),
      fun o => by rw [show (_ : Bool) = w.open_ o from rfl, g.isOpen, e]; exact Iff.rfl, by have := g.once; rw [e] at this; exact this, fun o ho => ?_, fun o ho => ?_⟩
    · have n : o ≠ x := fun q => by have := hc.2.2; simp [q] at this
      have c : w.clean o := ⟨by simpa [n] using hc.1, hc.2.1, by simpa [n] using hc.2.2⟩
      exact ⟨(g.clean o c).1, fun y hy => ((g.clean o c).2 y hy).imp id (k y).2.1⟩
    · have ⟨a, b, c⟩ := g.ofOpen o ho
      have n : o ≠ x := fun q => by rw [q, c2] at a; cases a
      exact ⟨by simp [a], by simp [n, b], c⟩
    · by_cases n : o = x
      · simp [n]
      · simp [g.ofFound o (by simpa [n] using ho)]
  · have wt := g.waits; rw [e] at wt
    have wt : Waits h past w.seen rest [x] := wt
    have np : w.open_ x = false := Bool.eq_false_iff.mpr fun q => by rw [(g.ofOpen x q).1] at c2; cases c2
    have nl : x ∉ leaves rest := fun q => by rw [(g.isOpen x).mpr (by rw [e]; exact q)] at np; cases np
    refine ⟨fun o hc => ?_, waits_enters (h.next x) _ [] ⟨fun n hn => .inr (.inr (List.mem_append_left _ hn)), ?_⟩, fun o => ?_, ?_, fun o ho => ?_, fun o ho => by simp [g.ofFound o ho]⟩
    · have n : o ≠ x := fun q => by have := hc.2.1; simp [q] at this
      have c : w.clean o := ⟨by simpa [n] using hc.1, by simpa [n] using hc.2.1, hc.2.2⟩
      exact ⟨(g.clean o c).1, fun y hy => ((g.clean o c).2 y hy).imp id (k y).2.1⟩
    · exact Waits.more (fun o q => by simp [q]) rest (fun y hy => by cases List.mem_singleton.mp hy; exact .inr (.inr (by simp))) wt
    · rw [leaves_enters]
      show (decide (o = x) || w.open_ o) = true ↔ o ∈ x :: leaves rest
      have := g.isOpen o; rw [e] at this
      have this : w.open_ o = true ↔ o ∈ leaves rest := this
      simp [this]
    · rw [leaves_enters]
      have := g.once; rw [e] at this
      exact List.nodup_cons.mpr ⟨nl, this⟩
    · by_cases n : o = x
      · subst n; exact ⟨by simp, Bool.eq_false_iff.mpr fun q => (by rw [g.ofFound _ q] at c2; cases c2), i⟩
      · have ⟨a, b, c⟩ := g.ofOpen o (by simpa [n] using ho)
        exact ⟨by simp [a], b, c⟩
  all_goals
    have wt := g.waits; rw [e] at wt
    have wt : (∀ n ∈ h.next x, past n ∨ w.seen n = true ∨ n ∈ []) ∧ Waits h past w.seen rest [] := wt
    have op : w.open_ x = true := (g.isOpen x).mpr (by rw [e]; exact List.mem_cons_self ..)
    have ⟨sx, fx, ix⟩ := g.ofOpen x op
    have on := g.once; rw [e] at on
    have ⟨nl, on⟩ : x ∉ leaves rest ∧ (leaves rest).Nodup := List.nodup_cons.mp on
    have io : ∀ o, (decide (o ≠ x) && w.open_ o) = true ↔ o ∈ leaves rest := fun o => by
      have := g.isOpen o; rw [e] at this
      have this : w.open_ o = true ↔ o ∈ x :: leaves rest := this
      by_cases n : o = x
      · subst n; simp [nl]
      · simp [n, this]
  · refine ⟨fun o hc => ?_, wt.2, io, on, fun o ho => ?_, fun o ho => ?_⟩
    · have n : o ≠ x := fun q => by have := hc.2.2; simp [q] at this
      have c : w.clean o := ⟨hc.1, by simpa [n] using hc.2.1, by simpa [n] using hc.2.2⟩
      exact ⟨(g.clean o c).1, fun y hy => ((g.clean o c).2 y hy).imp id (k y).2.1⟩
    · have n : o ≠ x := fun q => by simp [q] at ho
      have ⟨a, b, c⟩ := g.ofOpen o (by simpa [n] using ho)
      exact ⟨a, by simp [n, b], c⟩
    · by_cases n : o = x
      · rw [n]; exact sx
      · exact g.ofFound o (by simpa [n] using ho)
  · refine ⟨fun o hc => ?_, wt.2, io, on, fun o ho => ?_, g.ofFound⟩
    · by_cases n : o = x
      · subst n
        refine ⟨ix, fun y hy => ?_⟩
        rcases wt.1 y hy with p | p | p
        · exact .inl p
        · have ⟨f, q⟩ := c y hy
          exact .inr ⟨p, by rcases q with q | q <;> simp [q], f⟩
        · cases p
      · have c' : w.clean o := ⟨hc.1, by simpa [n] using hc.2.1, hc.2.2⟩
        exact ⟨(g.clean o c').1, fun y hy => ((g.clean o c').2 y hy).imp id (k y).2.1⟩
    · have n : o ≠ x := fun q => by simp [q] at ho
      exact g.ofOpen o (by simpa [n] using ho)

theorem Fine.goes (g : Fine h past w) (t : w.Goes h past w') : Fine h past w' ∧ ∀ o,
    (w.clean o → w'.clean o) ∧ (w.found o = true → w'.found o = true) ∧ (past o ∨ w.seen o = true ∨ .enter o ∈ w.todo → past o ∨ w'.seen o = true ∨ .enter o ∈ w'.todo) := by
  induction t with
  | here => exact ⟨g, fun _ => ⟨id, id, id⟩⟩
  | @on a b c t _ ih =>
    have ⟨g', k'⟩ := ih (g.turn t)
    refine ⟨g', fun o => ⟨fun q => (k' o).1 ((turn_keeps g t).2.1 q), fun q => (k' o).2.1 ((turn_keeps g t).2.2 q), fun q => (k' o).2.2 ?_⟩⟩
    rcases q with q | q | q
    · exact .inl q
    · exact .inr (.inl ((turn_keeps g t).1 q))
    · rcases turn_is t with ⟨x, rest, e, c, rfl⟩ | ⟨x, rest, e, c1, c2, i, rfl⟩ | ⟨x, rest, e, c1, c2, i, rfl⟩ | ⟨x, rest, e, c, rfl⟩ | ⟨x, rest, e, c, rfl⟩ <;> rw [e] at q <;>
        rcases List.mem_cons.mp q with q | q
      · cases q; exact c.imp id .inl
      · exact .inr (.inr q)
      · cases q; exact .inr (.inl (by simp))
      · exact .inr (.inr q)
      · cases q; exact .inr (.inl (by simp))
      · exact .inr (.inr (List.mem_append_right _ (List.mem_cons_of_mem _ q)))
      · cases q
      · exact .inr (.inr q)
      · cases q
      · exact .inr (.inr q)

omit [DecidableEq Ob] [DecidablePred h.its] [DecidablePred past] in
theorem Fine.begins (g : Fine h past w) (e : w.todo = []) (r : Ob) : Fine h past { w with todo := [.enter r] } := by
  have o := g.isOpen; rw [e] at o
  exact ⟨g.clean, trivial, o, .nil, g.ofOpen, g.ofFound⟩

/-- Where nothing is left the states that were walked are done, or past. -/
theorem Walks.fine {rs : List Ob} (t : Walks h past rs w) : Fine h past w ∧ w.todo = [] ∧ ∀ r ∈ rs, past r ∨ w.seen r = true := by
  induction t with
  | none =>
    have f : Fine h past ({} : Walk Ob) := ⟨fun _ c => (by cases c.1), trivial, fun _ => ⟨fun c => (by cases c), fun c => (by cases c)⟩, List.nodup_nil, fun _ c => (by cases c), fun _ c => (by cases c)⟩
    exact ⟨f, rfl, fun _ q => (by cases q)⟩
  | one r _ t over ih =>
    have ⟨g, e, all⟩ := ih
    have ⟨g', k⟩ := (g.begins e r).goes t
    refine ⟨g', over, fun x hx => ?_⟩
    have := (k x).2.2 (by
      rcases List.mem_cons.mp hx with q | q
      · subst q; exact .inr (.inr (List.mem_singleton.mpr rfl))
      · exact (all x q).imp id .inl)
    rw [over] at this
    simpa using this

/-- **Theorem.** What the walks don't mark leads to nothing that no session may share, whatever was read by the walks before it. -/
theorem none_is_missed {rs : List Ob} (t : Walks h past rs w) {r : Ob} (hr : r ∈ rs) (no : w.found r = false) {o : Ob} (p : Reaches h past r o) : ¬ h.its o := by
  have ⟨g, e, all⟩ := t.fine
  have shut : ∀ x, w.open_ x = false := fun x => Bool.eq_false_iff.mpr fun q => by have := (g.isOpen x).mp q; rw [e] at this; cases this
  have from_ : ∀ {r o}, Reaches h past r o → w.clean r → ¬ h.its o := by
    intro r o p
    induction p with
    | here _ => exact fun c => (g.clean _ c).1
    | on _ m p ih =>
      intro c
      rcases (g.clean _ c).2 _ m with q | q
      · cases p with
        | here e => exact absurd q e
        | on e => exact absurd q e
      · exact ih q
  rcases all r hr with q | q
  · cases p with
    | here e => exact absurd q e
    | on e => exact absurd q e
  · exact from_ p ⟨q, shut r, no⟩

/-- And what a walk says at its end the later ones don't change. -/
theorem answers_stay {rs : List Ob} (t : Walks h past rs w) {r r' : Ob} (hr : r ∈ rs) (g : Walk.Goes h past { w with todo := [.enter r'] } w') (np : ¬ past r) : w'.found r = w.found r := by
  have ⟨f, e, all⟩ := t.fine
  have ⟨_, k⟩ := (f.begins e r').goes g
  have shut : w.open_ r = false := Bool.eq_false_iff.mpr fun q => by have := (f.isOpen r).mp q; rw [e] at this; cases this
  cases q : w.found r with
  | true => exact (k r).2.1 q
  | false => exact ((k r).1 ⟨(all r hr).resolve_left np, shut, q⟩).2.2

/-- What's entered, or left, is held by the one that's left next. -/
def Line (h : Heap Ob) : List (Visit Ob) → Prop
  | [] => True
  | .enter o :: l | .leave o :: l => (∀ p ∈ (leaves l).head?, o ∈ h.next p) ∧ Line h l

omit [DecidableEq Ob] [DecidablePred h.its] in
theorem Line.comes : ∀ (l : List (Visit Ob)), Line h l → ∀ p ∈ (leaves l).head?, ∀ n ∈ leaves l, n = p ∨ Comes h n p
  | [], _, _, hp, _, _ => by cases hp
  | .enter _ :: l, g, p, hp, n, hn => Line.comes l g.2 p hp n hn
  | .leave o :: l, g, p, hp, n, hn => by
    cases hp
    rcases List.mem_cons.mp hn with e | hn
    · exact .inl e
    · cases q : (leaves l).head? with
      | none => rw [List.head?_eq_none_iff.mp q] at hn; cases hn
      | some b =>
        have m := g.1 b q
        rcases Line.comes l g.2 b q n hn with e | c
        · subst e; exact .inr (.one m)
        · exact .inr (c.then m)

omit [DecidableEq Ob] [DecidablePred h.its] in
theorem line_enters {o : Ob} {rest : List (Visit Ob)} (g : Line h (.leave o :: rest)) : ∀ l : List Ob, (∀ n ∈ l, n ∈ h.next o) →
    Line h ((l.map .enter).reverse ++ .leave o :: rest) := by
  have all : ∀ (l : List Ob) (r : List (Visit Ob)), (leaves r).head? = some o → Line h r → (∀ n ∈ l, n ∈ h.next o) → Line h ((l.map .enter).reverse ++ r) := by
    intro l
    induction l with
    | nil => exact fun _ _ g _ => g
    | cons a l ih =>
      intro r hr g m
      rw [List.map_cons, List.reverse_cons, List.append_assoc]
      exact ih (.enter a :: r) hr ⟨fun p hp => by rw [hr] at hp; cases hp; exact m a (List.mem_cons_self ..), g⟩ fun n hn => m n (List.mem_cons_of_mem _ hn)
  exact fun l m => all l _ rfl g m

/-- It leads to something that no session may share, or to a cycle. -/
def Bad (h : Heap Ob) (o : Ob) : Prop := ∃ x, (o = x ∨ Comes h o x) ∧ (h.its x ∨ Comes h x x)

omit [DecidableEq Ob] [DecidablePred h.its] in
theorem Bad.held {o n : Ob} (m : n ∈ h.next o) : Bad h n → Bad h o := fun ⟨x, c, b⟩ =>
  ⟨x, .inr (c.elim (fun e => e ▸ .one m) fun c => .on m c), b⟩

theorem turn_bad (g : Fine h past w) (l : Line h w.todo) (b : ∀ o, w.found o = true → Bad h o) (t : w.turn h past = some w') : Line h w'.todo ∧ ∀ o, w'.found o = true → Bad h o := by
  rcases turn_is t with ⟨x, rest, e, c, rfl⟩ | ⟨x, rest, e, c1, c2, i, rfl⟩ | ⟨x, rest, e, c1, c2, i, rfl⟩ | ⟨x, rest, e, ⟨n, hn, c⟩, rfl⟩ | ⟨x, rest, e, c, rfl⟩ <;> rw [e] at l
  · exact ⟨l.2, b⟩
  · refine ⟨l.2, fun o ho => ?_⟩
    by_cases q : o = x
    · exact ⟨x, .inl q, .inl i⟩
    · exact b o (by simpa [q] using ho)
  · exact ⟨line_enters l _ fun _ => id, b⟩
  · refine ⟨l.2, fun o ho => ?_⟩
    by_cases q : o = x
    · subst q
      rcases c with c | ⟨_, c⟩
      · exact (b n c).held hn
      · have m := (g.isOpen n).mp c
        rw [e] at m
        rcases Line.comes _ l o rfl n m with q | q
        · exact ⟨o, .inl rfl, .inr (.one (q ▸ hn))⟩
        · exact ⟨n, .inr (.one hn), .inr (q.then hn)⟩
    · exact b o (by simpa [q] using ho)
  · exact ⟨l.2, b⟩

/-- **Theorem.** What's marked does lead to something that no session may share, or to a cycle: no state is made anew for nothing. -/
theorem marked_with_reason {rs : List Ob} (t : Walks h past rs w) : ∀ {o}, w.found o = true → Bad h o := by
  induction t with
  | none => exact fun c => by cases c
  | @one rs a b r before t over ih =>
    have ⟨f, e, _⟩ := before.fine
    have all : ∀ {a b : Walk Ob}, a.Goes h past b → Fine h past a → Line h a.todo → (∀ o, a.found o = true → Bad h o) → ∀ o, b.found o = true → Bad h o := by
      intro a b t
      induction t with
      | here => exact fun _ _ b => b
      | on t _ ih => exact fun g l b => have ⟨l', b'⟩ := turn_bad g l b t; ih (g.turn t) l' b'
    exact fun {o} => all t (f.begins e r) ⟨fun p hp => (by cases hp), trivial⟩ (fun o ho => ih ho) o

/-- **Theorem.** Every walk ends, where there are finitely many objects. (`all`: those that there are.) -/
theorem walk_ends (all : List Ob) (closed : ∀ o ∈ all, ∀ n ∈ h.next o, n ∈ all) : ∀ w : Walk Ob, (∀ v ∈ w.todo, ∃ o ∈ all, v = .enter o ∨ v = .leave o) →
    ∃ w', w.Goes h past w' ∧ w'.todo = [] := by
  have go : ∀ (k n : Nat) (w : Walk Ob), (all.filter fun o => !w.seen o).length = k → w.todo.length = n → (∀ v ∈ w.todo, ∃ o ∈ all, v = .enter o ∨ v = .leave o) →
      ∃ w', w.Goes h past w' ∧ w'.todo = [] := by
    intro k
    induction k using Nat.strongRecOn with
    | ind k ihk =>
      intro n
      induction n with
      | zero => exact fun w _ e _ => ⟨w, .here w, List.length_eq_zero_iff.mp e⟩
      | succ n ihn =>
        intro w hk hn hv
        cases e : w.turn h past with
        | none =>
          unfold Walk.turn at e
          split at e
          · next q => exact ⟨w, .here w, q⟩
          · split at e
            · cases e
            · split at e <;> cases e
          · dsimp only at e; split at e <;> cases e
        | some w1 =>
          have rec1 : (∃ w', w1.Goes h past w' ∧ w'.todo = []) → ∃ w', w.Goes h past w' ∧ w'.todo = [] := fun ⟨w', g, q⟩ => ⟨w', .on e g, q⟩
          refine rec1 ?_
          -- an object that's entered for the first time: there's one fewer
          have less : ∀ x ∈ all, w.seen x = false → (all.filter fun o => !(o = x || w.seen o)).length < k := fun x hx sx => by
            rw [← hk]
            have : (all.filter fun o => !(o = x || w.seen o)) = (all.filter fun o => !w.seen o).filter fun o => !decide (o = x) := by
              rw [List.filter_filter]; congr 1; funext o; cases w.seen o <;> simp
            rw [this]
            exact List.length_filter_lt_length_iff_exists.mpr ⟨x, List.mem_filter.mpr ⟨hx, by simp [sx]⟩, by simp⟩
          rcases turn_is e with ⟨x, rest, q, c, rfl⟩ | ⟨x, rest, q, c1, c2, i, rfl⟩ | ⟨x, rest, q, c1, c2, i, rfl⟩ | ⟨x, rest, q, c, rfl⟩ | ⟨x, rest, q, c, rfl⟩ <;> rw [q] at hv hn
          · exact ihn _ hk (Nat.succ.inj hn) fun v hv' => hv v (List.mem_cons_of_mem _ hv')
          · have ⟨o, ho, p⟩ := hv _ (List.mem_cons_self ..)
            have p : x = o := by rcases p with p | p <;> cases p; rfl
            exact ihk _ (less x (p ▸ ho) c2) _ _ rfl rfl fun v hv' => hv v (List.mem_cons_of_mem _ hv')
          · have ⟨o, ho, p⟩ := hv _ (List.mem_cons_self ..)
            have p : x = o := by rcases p with p | p <;> cases p; rfl
            have hx : x ∈ all := p ▸ ho
            refine ihk _ (less x hx c2) _ _ rfl rfl fun v hv' => ?_
            rcases List.mem_append.mp hv' with m | m
            · obtain ⟨y, hy, rfl⟩ := List.mem_map.mp (List.mem_reverse.mp m)
              exact ⟨y, closed x hx y hy, .inl rfl⟩
            · rcases List.mem_cons.mp m with m | m
              · exact ⟨x, hx, .inr m⟩
              · exact hv v (List.mem_cons_of_mem _ m)
          · exact ihn _ hk (Nat.succ.inj hn) fun v hv' => hv v (List.mem_cons_of_mem _ hv')
          · exact ihn _ hk (Nat.succ.inj hn) fun v hv' => hv v (List.mem_cons_of_mem _ hv')
  exact fun w => go _ _ w rfl rfl

/-- **Control.** It has to be the reader's: here a state holds `1`, which is passed over and holds the cell `2`. -/
theorem bug_passing_over_what_holds_a_cell :
    ∃ (h : Heap Nat) (past : Nat → Prop), h.its 2 ∧ Reaches h (fun _ => False) 0 2 ∧ ¬ Reaches h past 0 2 := by
  refine ⟨⟨fun | 0 => [1] | 1 => [2] | _ => [], (· = 2)⟩, (· = 1), rfl, ?_, fun w => ?_⟩
  · exact .on id (.head _) (.on id (.head _) (.here id))
  cases w with
  | on _ c w =>
    cases c with
    | head => cases w with | on e => exact e rfl
    | tail _ c => cases c

#print axioms passing_over_changes_no_answer
#print axioms made_on_no_cycle
#print axioms none_is_missed
#print axioms answers_stay
#print axioms marked_with_reason
#print axioms walk_ends
#print axioms bug_passing_over_what_holds_a_cell

end WalkOfABase
