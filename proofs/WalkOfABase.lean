/-!
# What the walk of a shared import passes over (spec 044 FR19)

Modules that run beside each other in one process share the import that they have in common. Before the first one goes on with
it, a walk through the extensions' states looks for what no session may share: a reference cell, a promise, a task that hasn't
ended, an external object. A state that reaches one is made anew for each session.

Three quarters of the objects that the walk went through were made by the reader of a pack (`PackMat`): expressions, names,
entries. They lie in memory that
holds nothing else (`alloc::persistent`), and the walk passes over them by their address, without reading them. This file proves
for any objects, cycles included, that it finds the same states as if it went through them: what the reader makes holds only
what it made before, or a number, and it makes no cell, promise, waiting task or external object. (Entries that are built later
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
| `its`, `next` | `ports/slean-lean/src/env/session_base.rs` `step` | `7f462684` |
| `Reaches`: the walk | `ports/slean-lean/src/env/session_base.rs` `mutable_in` | `2dd6ccbc` |
| `past`: which are passed over | `ports/slean-lean/src/env/session_base.rs` `facts` | `2376829c` |
| `past`: by the address | `engines/slean-rt-core/src/alloc.rs` `was_made_persistent` | `16eabecf` |
| `past`: that memory has only what `f` made | `engines/slean-rt-core/src/alloc.rs` `objects_from` | `8c40866a` |
| the same: a segment says whose it is | `engines/slean-rt-core/src/alloc.rs` `new_region` | `7213e934` |
| `Made`: the reader runs in it | `ports/slean-lean/src/env/pack_read.rs` `PackMat::with` | `f47c5453` |
| `Made`: each kind of value | `ports/slean-lean/src/env/pack_read.rs` `Builder::value` | `6802c00d` |
| `Made`: what a value holds | `ports/slean-lean/src/env/pack_read.rs` `Builder::obj` | `420e7805` |
| `Made`: a module's parts | `ports/slean-lean/src/env/pack_read.rs` `PackMat::parts_of_range` | `4bf67208` |
| `Made`: a constant | `ports/slean-lean/src/env/pack_read.rs` `Builder::constant` | `db4b6000` |
| `Made`: the list of a module's parts | `ports/slean-lean/src/env/pack_read.rs` `extend_kept` | `9b45ef6e` |
| `Made`: a module's trees of names | `ports/slean-lean/src/env/module_data.rs` `setup_tries` | `1acd531f` |
| `Made`: a module's trees of names | `ports/slean-lean/src/env/const_trie.rs` `of_arrays` | `6c5debbd` |
| `Made`: a module's trees of names | `ports/slean-lean/src/env/const_trie.rs` `of_names` | `792ea16f` |
| `Made`: a module's trees of names | `ports/slean-lean/src/env/const_trie.rs` `Builder::to_trie` | `8fb0ac6f` |
| `Made`: a module's trees of names | `ports/slean-lean/src/env/const_trie.rs` `trie_mk` | `3a636cd5` |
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
| `Made`: entries, now or later | `ports/slean-lean/src/env/pack_read.rs` `Builder::entries` | `0a5275fd` |
| `Made`: those that come later | `ports/slean-lean/src/env/pack_read.rs` `Builder::elements` | `a37f4e03` |
-/

namespace WalkOfABase

variable {Ob : Type}

structure Heap (Ob : Type) where
  /-- What the walk goes on to from an object: what it holds, a thunk's value or closure, a finished task's value. -/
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
#print axioms bug_passing_over_what_holds_a_cell

end WalkOfABase
