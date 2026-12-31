/-!
# A module's file, written in pieces (spec 017 FR1, FR85)

Lean's compactor (`src/runtime/compact.cpp`) goes through a module's objects, each after all that it holds, whose first field comes first. It
writes an object unless one with the same bytes is there already, and an object that it has been at before it doesn't enter again. The bytes of the
file are those of what's written, one behind the other.

This file proves that the same comes out
* whatever the walk remembers of the objects that it has been at (`walk_writes`): what it forgets is gone through again, and gives nothing new;
* where the next elements of an array are cut into pieces, each gone through by itself, by whoever, and what the pieces found is put together in
  their order (`in_pieces`): so of two pieces that come to one object, or to two equal ones, the first in that order has it, whoever was there first in
  time;
* in however many rounds of pieces, the one thread before, between and after them (`rounds`): after a round the file and what's remembered are such
  as the one walk could have left them;
* where an array's elements are gone through before the array itself (`elements_first`);
* where a list's elements are gone through one after the other, and its cells come behind all of them, the last one first (`cells_last`).

`together_keeps` says which piece keeps what, and `place_in_piece` where it lies: so each piece can be written by itself, once it's known how much
the ones before it keep.

## What it takes for granted, and who sees to that

* **An object is what it says and what it holds** (`Val`), and two are equal just when their bytes are. In the file a word that says what's held is
  an address, and of two equal values there's one address: so bytes are compared, with a value's place for each word (`there_before`: `stands`).
  Only a big number says where it lies itself, and that word is left out of every comparison and hash (`put.rs`: `OWN`). A hash only says where to
  look: what's found is compared.
* **The objects don't change while the file is written**, and none leads back to itself (`Heap.below`): they're values of Lean's. (A cell or a task can, and there's no file then, but an
  error: a walk that goes ever deeper asks whether it's in one object twice, `Round`, in a piece, too, and a piece with an error is left to the one thread.) What can change, a cell or a
  promise, or runs code when it's read, is `None` for a piece (`Shared::plain`), and so is an object of which somebody has to hear on the one thread
  (`is_told_of`). The piece stops there. A map that's made when somebody first reads it (lean-obj's `later`) is made before anybody has its fields, once, whoever comes first
  (`own_fields`), and the others wait for that: so all find the same two, and it's written as the ordinary map that it is to Lean (`own_tag`).
* **A round ends at the first piece that stopped**, for whatever reason: something only the one thread may read, an error, or as much memory as the
  pieces may hold together. Of that piece the elements count that it came to the end of (`alone`), and nothing of those behind it (`in_pieces`:
  `truncate`). So `pieces.flatten` is the array's next elements without a gap, and the one thread goes on behind them. What the piece remembers
  isn't taken over: some of it is of the element that it didn't come to the end of.
* **What a piece finds in the file it doesn't write**: it looks there for an object unless that holds one of the piece's own, for then it isn't there:
  all that a value of the file holds is there, too (`holds_are_there`).
* **What a walk remembers is its own to choose** (`keeps`): an object that nobody else holds isn't remembered (`held_once`). Were it held twice all the
  same, it would be gone through twice, and nothing changes.
* **Where an array is cut, some of its elements are done, and the array itself comes after all of them** (`elements_first`).
* **A module's files that are laid out of its own file's rows** (`Encoder`, `Back`) are such a walk's, and no graph of these objects is there: an object is a
  row, or a list or a field of one, and what's remembered are the rows, each with its object's place. Each function goes through what an object holds in the
  order of its fields, and then puts the object behind that (`Compactor::add`), which looks for an equal one as in any walk; a list's by `cells_last`. A row
  refers to earlier ones alone (`Heap.below`): whoever reads it checks that.

How much memory the pieces hold is no matter of what comes out, and isn't proved: it's counted, and a test has the bound.

| here | in the code | as read |
|---|---|---|
| `Walk`, `elements_first` | `engines/slean-olean/src/writer.rs` `walk` | `950dd4ad` |
| `add` | `engines/slean-olean/src/writer.rs` `Compactor::add` | `3df94445` |
| `Goes` | `engines/slean-olean/src/writer.rs` `Compactor::compact` | `89c52a30` |
| `Walk`: a name's | `engines/slean-olean/src/encode.rs` `Encoder::hashed_name` | `f7369680` |
| the same: a level's | `engines/slean-olean/src/encode.rs` `Encoder::level` | `f7aeefff` |
| the same: what's a level's | `engines/slean-olean/src/encode.rs` `Encoder::level_of` | `82d43c8c` |
| the same: an expression's | `engines/slean-olean/src/encode.rs` `Encoder::expr` | `489b19e7` |
| the same: which of an expression's come when | `engines/slean-olean/src/encode.rs` `kid` | `89b22af9` |
| the same: what's an expression's without others in it | `engines/slean-olean/src/encode.rs` `Encoder::leaf` | `27164dd1` |
| the same: what's another one's | `engines/slean-olean/src/encode.rs` `Encoder::above` | `7b06460a` |
| the same: metadata's | `engines/slean-olean/src/encode.rs` `Encoder::mdata` | `77daf8c0` |
| the same: a syntax's | `engines/slean-olean/src/encode.rs` `Encoder::syntax` | `907b6f42` |
| the same: one's without arguments | `engines/slean-olean/src/encode.rs` `Encoder::syntax_leaf` | `a6b77fb5` |
| the same: a constant's | `engines/slean-olean/src/encode.rs` `Encoder::constant` | `755b080a` |
| `cells_last` | `engines/slean-olean/src/encode.rs` `Encoder::list` | `ee1f12b1` |
| the same: what's remembered of a list | `engines/slean-olean/src/encode.rs` `Encoder::names` | `f00a2172` |
| the same | `engines/slean-olean/src/encode.rs` `Encoder::levels` | `4cf20102` |
| `Walk`: a value's | `engines/slean-pack/src/adapter.rs` `Back::value` | `d759d7da` |
| the same: a `ModuleData`'s | `engines/slean-pack/src/adapter.rs` `Back::part_object` | `c7fb6201` |
| `pieces`: which run is whose, and which count | `engines/slean-olean/src/writer/pieces.rs` `Compactor::in_pieces` | `d11d0208` |
| `Piece`: its walk | `engines/slean-olean/src/writer/pieces.rs` `alone` | `e56cea87` |
| `Piece`: `add` | `engines/slean-olean/src/writer/pieces.rs` `Walk::write` | `a70cc888` |
| `kept`: which two can be equal | `engines/slean-olean/src/writer/pieces.rs` `in_two` | `023bcbc9` |
| `kept`: which are | `engines/slean-olean/src/writer/pieces.rs` `there_before` | `b982b298` |
| `together_keeps`, `place_in_piece` | `engines/slean-olean/src/writer/pieces.rs` `Compactor::put_behind` | `01e93a56` |
| `bytes`: `put` | `engines/slean-olean/src/writer/put.rs` `put` | `95eee0cb` |
| `bytes`: `put`, its own place | `engines/slean-olean/src/writer/put.rs` `lies_at` | `451e33f0` |
| the words that say what's held | `engines/slean-olean/src/writer/put.rs` `held` | `00811703` |
| two values are equal | `engines/slean-olean/src/writer/put.rs` `is_same` | `58df1d30` |
| what's left to the one thread | `engines/slean-olean-abi/src/live.rs` `SeenByAll::plain` | `b93a9a7f` |
| `Heap.says`, `Heap.holds` | `engines/slean-olean-abi/src/live.rs` `plain_node` | `f3458b69` |
-/

namespace FileInPieces

/-- What's written of an object: its kind and its words that are no address (`L`), and what it holds. Where Lean writes two equal objects apart (a
cell; a big number, by `CompactedRegion.save`), the object's own address is part of `L`. -/
inductive Val (L : Type) where
  | mk (says : L) (holds : List (Val L))

open Classical in
/-- `v` is written, unless it's there. -/
noncomputable def add (file : List (Val L)) (v : Val L) : List (Val L) := if v ∈ file then file else file ++ [v]

noncomputable def adds (file : List (Val L)) (vs : List (Val L)) : List (Val L) := vs.foldl add file

@[simp] theorem adds_nil (file : List (Val L)) : adds file [] = file := rfl
@[simp] theorem adds_cons (file : List (Val L)) (v : Val L) (vs) : adds file (v :: vs) = adds (add file v) vs := rfl
theorem adds_append (file : List (Val L)) (vs ws) : adds file (vs ++ ws) = adds (adds file vs) ws := by simp [adds]

theorem add_old {file : List (Val L)} {v : Val L} (m : v ∈ file) : add file v = file := by simp [add, m]
theorem add_new {file : List (Val L)} {v : Val L} (m : v ∉ file) : add file v = file ++ [v] := by simp [add, m]

theorem mem_add {file : List (Val L)} {v w : Val L} : w ∈ add file v ↔ w ∈ file ∨ w = v := by
  by_cases m : v ∈ file
  · rw [add_old m]; exact ⟨.inl, fun | .inl h => h | .inr h => h ▸ m⟩
  · rw [add_new m]; simp

theorem mem_adds {file vs : List (Val L)} {w : Val L} : w ∈ adds file vs ↔ w ∈ file ∨ w ∈ vs := by
  induction vs generalizing file with
  | nil => simp
  | cons v vs ih => simp [ih, mem_add, or_assoc]

/-- Nothing is written of what's there. -/
theorem adds_known {file vs : List (Val L)} (h : ∀ v ∈ vs, v ∈ file) : adds file vs = file := by
  induction vs with
  | nil => rfl
  | cons v vs ih => rw [adds_cons, add_old (h v (.head _))]; exact ih fun w m => h w (.tail _ m)

/-! ## The objects and the walk -/

/-- The objects in memory: none leads back to itself. -/
structure Heap (L Ob : Type) where
  says : Ob → L
  holds : Ob → List Ob
  height : Ob → Nat
  below : ∀ o c, c ∈ holds o → height c < height o

/-- What's written of the object `o`. -/
def Heap.val (h : Heap L Ob) (o : Ob) : Val L := .mk (h.says o) ((h.holds o).attach.map fun c => h.val c.1)
termination_by h.height o
decreasing_by exact h.below _ _ c.2

/-- All that `o` leads to, and `o`, each after what it holds: every way to an object is gone. -/
def Heap.post (h : Heap L Ob) (o : Ob) : List (Val L) := ((h.holds o).attach.flatMap fun c => h.post c.1) ++ [h.val o]
termination_by h.height o
decreasing_by exact h.below _ _ c.2

def Heap.posts (h : Heap L Ob) : List Ob → List (Val L)
  | [] => []
  | o :: os => h.post o ++ h.posts os

variable {L Ob : Type} (h : Heap L Ob)

theorem Heap.posts_append (os os' : List Ob) : h.posts (os ++ os') = h.posts os ++ h.posts os' := by
  induction os with
  | nil => rfl
  | cons o os ih => simp [Heap.posts, ih]

theorem Heap.posts_eq (os : List Ob) : h.posts os = os.flatMap h.post := by
  induction os with
  | nil => rfl
  | cons o os ih => simp [Heap.posts, ih]

theorem Heap.post_eq (o : Ob) : h.post o = h.posts (h.holds o) ++ [h.val o] := by
  rw [Heap.post, h.posts_eq]
  congr 1
  conv => rhs; rw [← List.attach_map_subtype_val (h.holds o)]
  rw [List.flatMap_map]

/-- What a walk has: the file so far, and the objects that it remembers. -/
structure State (L Ob : Type) where
  file : List (Val L)
  known : List Ob

/-- **The walk**, from the objects `os` on, one after the other. `keeps` says which objects it remembers (it may go by whatever it likes, also by what
has been so far: `State`): one that it doesn't remember is entered again. `Walk s os s'`: it begins with `s`, and ends with `s'`. -/
inductive Walk (keeps : State L Ob → Ob → Prop) : State L Ob → List Ob → State L Ob → Prop where
  | done {s} : Walk keeps s [] s
  /-- It has been there. -/
  | again {s o os s'} : o ∈ s.known → Walk keeps s os s' → Walk keeps s (o :: os) s'
  | enters {s o os s₁ s'} (known : List Ob) : Walk keeps s (h.holds o) s₁ →
      (known = s₁.known ∨ keeps s₁ o ∧ known = o :: s₁.known) → Walk keeps ⟨add s₁.file (h.val o), known⟩ os s' → Walk keeps s (o :: os) s'

/-- All that a remembered object leads to is in the file. -/
def Right (s : State L Ob) : Prop := ∀ o ∈ s.known, ∀ v ∈ h.post o, v ∈ s.file

/-- **Theorem.** Whatever the walk remembers, it writes the values of all that the objects lead to, each where it comes for the first time. -/
theorem walk_writes {keeps : State L Ob → Ob → Prop} {s s' : State L Ob} {os : List Ob} (w : Walk h keeps s os s') (r : Right h s) :
    s'.file = adds s.file (h.posts os) ∧ Right h s' := by
  induction w with
  | done => exact ⟨rfl, r⟩
  | again m _ ih =>
    obtain ⟨e, r'⟩ := ih r
    exact ⟨by rw [e, Heap.posts, adds_append, adds_known (r _ m)], r'⟩
  | @enters s o os s₁ s' known _ k _ ih ih' =>
    obtain ⟨e₁, r₁⟩ := ih r
    have all : ∀ v ∈ h.post o, v ∈ add s₁.file (h.val o) := fun v m => by
      rw [h.post_eq] at m
      rw [mem_add, e₁, mem_adds]
      rcases List.mem_append.1 m with m | m
      · exact .inl (.inr m)
      · exact .inr (List.mem_singleton.1 m)
    have old : Right h ⟨add s₁.file (h.val o), s₁.known⟩ := fun o' m v m' => mem_add.2 (.inl (r₁ o' m v m'))
    have new : Right h ⟨add s₁.file (h.val o), known⟩ := by
      rcases k with rfl | ⟨_, rfl⟩
      · exact old
      · intro o' m; rcases List.mem_cons.1 m with rfl | m
        · exact all
        · exact old o' m
    obtain ⟨e, r'⟩ := ih' new
    refine ⟨?_, r'⟩
    rw [e, Heap.posts, adds_append, h.post_eq, adds_append, e₁]; rfl

/-- So two walks that remember other objects write the same file. -/
theorem same_whatever_is_remembered {keeps keeps' : State L Ob → Ob → Prop} {file : List (Val L)} {os : List Ob} {s s' : State L Ob}
    (w : Walk h keeps ⟨file, []⟩ os s) (w' : Walk h keeps' ⟨file, []⟩ os s') : s.file = s'.file := by
  rw [(walk_writes h w nofun).1, (walk_writes h w' nofun).1]

/-- **Theorem.** What `o` holds may be gone through before `o` itself is entered (an array's elements, of which some are done already). -/
theorem elements_first (file : List (Val L)) (o : Ob) (os : List Ob) :
    adds file (h.posts (h.holds o ++ o :: os)) = adds file (h.posts (o :: os)) := by
  rw [h.posts_append, Heap.posts, adds_append, adds_append, adds_append, h.post_eq, adds_append, adds_append]
  congr 2
  exact adds_known fun v m => mem_adds.2 (.inr m)

/-- A list from its first cell on: its elements, and its cells. An element that's no object is none here (`x = []`), nor is the empty list at the end. -/
inductive Cells : Ob → List Ob → List Ob → Prop where
  | last {c x} : h.holds c = x → Cells c x [c]
  | cell {c x d xs cs} : h.holds c = x ++ [d] → Cells d xs cs → Cells c (x ++ xs) (c :: cs)

/-- **Theorem.** Of a list all elements come first, in their order, and then its cells, the last one first. -/
theorem cells_last {c : Ob} {xs cs : List Ob} (l : Cells h c xs cs) : h.post c = h.posts xs ++ (cs.map h.val).reverse := by
  induction l with
  | last e => rw [h.post_eq, e]; rfl
  | cell e _ ih =>
    rw [h.post_eq, e, h.posts_append, Heap.posts, Heap.posts, List.append_nil, ih, h.posts_append]
    simp

/-! ## In pieces, round after round -/

theorem adds_grows (file vs : List (Val L)) : ∃ more, adds file vs = file ++ more := by
  induction vs generalizing file with
  | nil => exact ⟨[], by simp⟩
  | cons v vs ih =>
    obtain ⟨more, e⟩ := ih (add file v)
    by_cases m : v ∈ file
    · exact ⟨more, by rw [adds_cons, e, add_old m]⟩
    · exact ⟨v :: more, by rw [adds_cons, e, add_new m]; simp⟩

theorem add_once {file : List (Val L)} {v : Val L} (d : file.Nodup) : (add file v).Nodup := by
  by_cases m : v ∈ file
  · rwa [add_old m]
  · rw [add_new m]; exact List.nodup_append.2 ⟨d, by simp, fun a ha b hb => by simp at hb; exact hb ▸ fun e => m (e ▸ ha)⟩

theorem adds_once {file vs : List (Val L)} (d : file.Nodup) : (adds file vs).Nodup := by
  induction vs generalizing file with
  | nil => exact d
  | cons v vs ih => exact ih (add_once d)

/-- What's written of values that come one after the other, each more than once, is written of each one's first. -/
theorem adds_adds (file own vs : List (Val L)) : adds file (adds own vs) = adds (adds file own) vs := by
  induction vs generalizing own with
  | nil => rfl
  | cons v vs ih =>
    rw [adds_cons, ih, adds_cons]
    congr 1
    by_cases m : v ∈ own
    · rw [add_old m, add_old (mem_adds.2 (.inr m))]
    · rw [add_new m, adds_append]; rfl

/-- **One piece**: a walk by itself through `os`, that begins with the file and with what the file remembers as they were before the round (`s`),
remembers what it likes, and leaves both as they are. It hands over what it wrote, `found`, and what it remembers, or some of it. (One that
stops hands over what it wrote until the last element that it came to the end of: `os` is as far as that.) -/
def Piece (s : State L Ob) (os : List Ob) (found : List (Val L)) (known : List Ob) : Prop :=
  ∃ (keeps : State L Ob → Ob → Prop) (e : State L Ob), Walk h keeps s os e ∧ e.file = s.file ++ found ∧ ∀ o ∈ known, o ∈ e.known

/-- Each of the pieces by itself, and what they hand over, in the same order. -/
inductive Pieces (s : State L Ob) : List (List Ob) → List (List (Val L)) → List (List Ob) → Prop where
  | nil : Pieces s [] [] []
  | cons {os found known pieces finds knows} : Piece h s os found known → Pieces s pieces finds knows →
      Pieces s (os :: pieces) (found :: finds) (known :: knows)

/-- The pieces' finds, put together in the pieces' order. -/
noncomputable def together (file : List (Val L)) (finds : List (List (Val L))) : List (Val L) := finds.foldl adds file

theorem in_together {finds : List (List (Val L))} : ∀ {file : List (Val L)} {v : Val L}, v ∈ together file finds ↔ v ∈ file ∨ ∃ f ∈ finds, v ∈ f := by
  induction finds with
  | nil => simp [together]
  | cons f fs ih => intro file v; show v ∈ together (adds file f) fs ↔ _; rw [ih, mem_adds]; simp [or_assoc]

theorem adds_found {file more found vs : List (Val L)} (e : adds file vs = file ++ found) (sub : ∀ v ∈ file, v ∈ more) : adds more found = adds more vs := by
  have a : adds more (file ++ found) = adds more found := by rw [adds_append, adds_known sub]
  rw [← a, ← e, adds_adds, adds_known sub]

/-- **Theorem.** The walk has come as far as `s`, and the objects of `pieces` are next. Each piece is gone through by itself. Put together in their
order, what they hand over makes the file that the walk writes if it goes on alone; and with what the pieces remember it's a state to go on
from, for the walk or for the next round. -/
theorem in_pieces {s : State L Ob} {pieces : List (List Ob)} (r : Right h s) {finds : List (List (Val L))} {knows : List (List Ob)}
    (each : Pieces h s pieces finds knows) :
    together s.file finds = adds s.file (h.posts pieces.flatten) ∧ Right h ⟨together s.file finds, s.known ++ knows.flatten⟩ := by
  constructor
  · suffices ∀ more, (∀ v ∈ s.file, v ∈ more) → together more finds = adds more (h.posts pieces.flatten) from this _ fun _ m => m
    intro more sub
    induction each generalizing more with
    | nil => rfl
    | @cons os found known pieces finds knows e _ ih =>
      obtain ⟨_, e, w, f, _⟩ := e
      have one : adds more found = adds more (h.posts os) := adds_found (by rw [← (walk_writes h w r).1, f]) sub
      show together (adds more found) finds = adds more (h.posts (os ++ pieces.flatten))
      rw [h.posts_append, adds_append, one]
      exact ih _ fun v m => mem_adds.2 (.inl (sub v m))
  · intro o m v p
    rw [in_together]
    rcases List.mem_append.1 m with m | m
    · exact .inl (r o m v p)
    · suffices v ∈ s.file ∨ ∃ f ∈ finds, v ∈ f from this
      induction each with
      | nil => simp at m
      | @cons os found known pieces finds knows e _ ih =>
        rcases List.mem_append.1 (List.flatten_cons ▸ m) with m | m
        · obtain ⟨_, e, w, f, k⟩ := e
          have := (walk_writes h w r).2 o (k o m) v p
          rw [f] at this
          exact (List.mem_append.1 this).imp_right fun m => ⟨found, .head _, m⟩
        · exact (ih (List.mem_append.2 (.inr m)) m).imp_right fun ⟨f, a, b⟩ => ⟨f, .tail _ a, b⟩

/-- **How an array is gone through**: some of its elements by the one thread, some in a round of pieces, some by the one thread again, and so on. -/
inductive Goes : State L Ob → List Ob → State L Ob → Prop where
  | done {s} : Goes s [] s
  | alone {keeps : State L Ob → Ob → Prop} {s os s₁ os' s'} : Walk h keeps s os s₁ → Goes s₁ os' s' → Goes s (os ++ os') s'
  | round {s pieces finds knows os' s'} : Pieces h s pieces finds knows → Goes ⟨together s.file finds, s.known ++ knows.flatten⟩ os' s' →
      Goes s (pieces.flatten ++ os') s'

/-- **Theorem.** Whatever is gone through by whom, in however many rounds and pieces: it's the file that one walk writes. -/
theorem rounds {keeps : State L Ob → Ob → Prop} {s s₁ s' : State L Ob} {os : List Ob} (r : Right h s) (g : Goes h s os s')
    (one : Walk h keeps s os s₁) : s'.file = s₁.file := by
  rw [(walk_writes h one r).1]
  clear one
  induction g with
  | done => rfl
  | alone w _ ih => rw [ih (walk_writes h w r).2, (walk_writes h w r).1, h.posts_append, adds_append]
  | round p _ ih => rw [ih (in_pieces h r p).2, (in_pieces h r p).1, h.posts_append, adds_append]

/-- **Theorem.** All that a value of the file holds is in the file, too: so a piece needn't look there for one that holds something of its own. -/
theorem holds_are_there {keeps : State L Ob → Ob → Prop} {s : State L Ob} {os : List Ob} (w : Walk h keeps ⟨[], []⟩ os s) {says : L}
    {holds : List (Val L)} (m : .mk says holds ∈ s.file) : ∀ v ∈ holds, v ∈ s.file := by
  rw [(walk_writes h w nofun).1] at m ⊢
  intro v k
  rw [mem_adds] at m ⊢
  refine .inr ?_
  have m := m.resolve_left (by simp)
  clear w
  have last : ∀ o, h.val o ∈ h.post o := fun o => by rw [h.post_eq]; simp
  have one : ∀ n o, h.height o < n → .mk says holds ∈ h.post o → v ∈ h.post o := by
    intro n
    induction n with
    | zero => intro _ l; exact absurd l (Nat.not_lt_zero _)
    | succ n ih =>
      intro o l m
      rw [h.post_eq, h.posts_eq] at m ⊢
      rcases List.mem_append.1 m with m | m
      · obtain ⟨c, a, b⟩ := List.mem_flatMap.1 m
        exact List.mem_append.2 (.inl (List.mem_flatMap.2 ⟨c, a, ih c (Nat.lt_of_lt_of_le (h.below o c a) (Nat.le_of_lt_succ l)) b⟩))
      · have e := List.mem_singleton.1 m
        rw [Heap.val] at e
        obtain ⟨_, rfl⟩ := Val.mk.inj e
        obtain ⟨c, _, rfl⟩ := List.mem_map.1 k
        exact List.mem_append.2 (.inl (List.mem_flatMap.2 ⟨c.1, c.2, last _⟩))
  rw [h.posts_eq] at m ⊢
  obtain ⟨o, a, b⟩ := List.mem_flatMap.1 m
  exact List.mem_flatMap.2 ⟨o, a, one _ o (Nat.lt_succ_self _) b⟩

/-- What a piece hands over has nothing twice. -/
theorem found_once {s : State L Ob} {os : List Ob} {found : List (Val L)} {known : List Ob} (r : Right h s) (d : s.file.Nodup)
    (p : Piece h s os found known) : found.Nodup := by
  obtain ⟨_, e, w, f, _⟩ := p
  have := adds_once (vs := h.posts os) d
  rw [← (walk_writes h w r).1, f] at this
  exact (List.nodup_append.1 this).2.1

/-! ## Who keeps what, and where it lies -/

open Classical in
/-- What each piece keeps: what no piece before it has, nor the file. -/
noncomputable def kept (before : List (Val L)) : List (List (Val L)) → List (List (Val L))
  | [] => []
  | found :: finds => found.filter (· ∉ before) :: kept (before ++ found) finds

theorem adds_eq {file vs : List (Val L)} (d : vs.Nodup) : ∀ {before : List (Val L)}, (∀ v ∈ vs, v ∈ before ↔ v ∈ file) →
    adds file vs = file ++ (open Classical in vs.filter (· ∉ before)) := by
  induction vs generalizing file with
  | nil => intros; simp
  | cons v vs ih =>
    intro before same
    obtain ⟨n, d⟩ := List.nodup_cons.1 d
    have same' : ∀ w ∈ vs, w ∈ before ↔ w ∈ add file v := fun w m => by
      rw [mem_add, same w (.tail _ m)]
      exact ⟨.inl, fun | .inl k => k | .inr k => absurd (k ▸ m) n⟩
    rw [adds_cons, ih d same']
    by_cases m : v ∈ file
    · rw [add_old m, List.filter_cons_of_neg (by simp [(same v (.head _)).2 m])]
    · rw [add_new m, List.filter_cons_of_pos (by simp [mt (same v (.head _)).1 m])]; simp

/-- **Theorem.** The file put together is the one that was there, and then what each piece keeps, one piece behind the other, each in its own order. (A
piece hands over no value twice.) -/
theorem together_keeps {file : List (Val L)} {finds : List (List (Val L))} (once : ∀ f ∈ finds, f.Nodup) :
    together file finds = file ++ (kept file finds).flatten := by
  suffices ∀ before, (∀ v, v ∈ before ↔ v ∈ file) → together file finds = file ++ (kept before finds).flatten from this _ fun _ => .rfl
  intro before same
  induction finds generalizing file before with
  | nil => simp [together, kept]
  | cons found finds ih =>
    have e := adds_eq (once found (.head _)) (before := before) fun v _ => same v
    have next : ∀ v, v ∈ before ++ found ↔ v ∈ adds file found := fun v => by rw [mem_adds, List.mem_append, same]
    show together (adds file found) finds = _
    rw [ih (fun f m => once f (.tail _ m)) _ next, e]; simp [kept]

variable [DecidableEq (Val L)]

/-- Where `v` lies in the file: behind all that's before it. -/
def place (size : Val L → Nat) (file : List (Val L)) (v : Val L) : Nat := ((file.takeWhile (· ≠ v)).map size).sum

/-- **Theorem.** What a piece keeps lies behind the file before it (`file`: with what the pieces before it keep), where it would lie in the piece alone. -/
theorem place_in_piece (size : Val L → Nat) (file mine rest : List (Val L)) (v : Val L) (n : v ∉ file) (m : v ∈ mine) :
    place size (file ++ mine ++ rest) v = (file.map size).sum + place size mine v := by
  have stops : ∀ l : List (Val L), v ∈ l → ∀ r, (l ++ r).takeWhile (· ≠ v) = l.takeWhile (· ≠ v) := fun l => by
    induction l with
    | nil => nofun
    | cons w l ih =>
      intro m r
      by_cases e : w = v
      · simp [e]
      · rcases List.mem_cons.1 m with rfl | m
        · exact absurd rfl e
        · simpa [e] using ih m r
  unfold place
  rw [stops (file ++ mine) (List.mem_append.2 (.inr m)) rest, List.takeWhile_append_of_pos fun w m => by simpa using fun e : w = v => n (e ▸ m)]
  simp

/-- **The file's bytes follow from the list alone**: of each value the words that it says, its own place, and the places of what it holds. -/
def bytes (size : Val L → Nat) (put : L → Nat → List Nat → List UInt8) (file : List (Val L)) : List UInt8 :=
  file.flatMap fun v => match v with | .mk says holds => put says (place size file v) (holds.map (place size file))

/-- So a file that a round of pieces is put together with has the bytes of the one that one walk writes. -/
theorem same_bytes {keeps : State L Ob → Ob → Prop} {s s' : State L Ob} {pieces : List (List Ob)} (r : Right h s) (d : s.file.Nodup)
    (one : Walk h keeps s pieces.flatten s') {finds : List (List (Val L))} {knows : List (List Ob)} (each : Pieces h s pieces finds knows)
    (size put) : bytes size put s'.file = bytes size put (s.file ++ (kept s.file finds).flatten) := by
  have once : ∀ f ∈ finds, f.Nodup := by
    clear one
    induction each with
    | nil => simp
    | cons p _ ih =>
      intro f m
      rcases List.mem_cons.1 m with rfl | m
      · exact found_once h r d p
      · exact ih f m
  rw [(walk_writes h one r).1, ← (in_pieces h r each).1, together_keeps once]

/-! ## Controls: what it rests on -/

/-- In another order the pieces give another file. -/
theorem bug_another_order : ∃ a b : List (Val Nat), together [] [a, b] ≠ together [] [b, a] := by
  refine ⟨[.mk 0 []], [.mk 1 []], ?_⟩
  simp [together, adds, add]

/-- A walk that takes an object for known, whose values aren't in the file, leaves some out. -/
theorem bug_known_too_early : ∃ (h : Heap Nat Nat) (s s' : State Nat Nat), Walk h (fun _ _ => True) s [0] s' ∧ s'.file ≠ adds s.file (h.posts [0]) := by
  let h : Heap Nat Nat := ⟨id, fun _ => [], fun _ => 0, nofun⟩
  refine ⟨h, ⟨[], [0]⟩, ⟨[], [0]⟩, .again (.head _) .done, ?_⟩
  simp [Heap.posts, h.post_eq, adds, add, h]

end FileInPieces

#print axioms FileInPieces.walk_writes
#print axioms FileInPieces.same_whatever_is_remembered
#print axioms FileInPieces.elements_first
#print axioms FileInPieces.cells_last
#print axioms FileInPieces.in_pieces
#print axioms FileInPieces.rounds
#print axioms FileInPieces.holds_are_there
#print axioms FileInPieces.together_keeps
#print axioms FileInPieces.place_in_piece
#print axioms FileInPieces.same_bytes
#print axioms FileInPieces.bug_another_order
#print axioms FileInPieces.bug_known_too_early
