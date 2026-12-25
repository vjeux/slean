/-!
# A session's own copies of the extension states that it shares (spec 044 FR52)

Modules that make the same import share its environment in one process, the states of its extensions too: some 220 objects, whose
counts every copy of the array that holds them writes. A command makes such a copy. So a session that takes a shared import gets an
array of its own, with a copy of each state that is a constructor object whose references are counted: the same tag, scalars and
fields, at an address that nobody else has.

This file proves of a heap with any objects, cycles included, for any number of sessions and any choice of what is copied:

* a copy is the same value: whatever a program looks at, and however deep, it sees what it saw (`a_copy_is_the_same`,
  `the_states_are_the_same`), and so does everybody who holds the originals (`nobody_else_sees_it`);
* an object that is in the arrays of two sessions is one that neither copied (`only_what_nobody_copied_is_in_both`): copies of one
  session's array and of another's write no count in common but those of states that are arrays or closures, say.

Not here: the counts of the fields. A copy takes one reference to each and is one new object, which are steps of
`SessionRefcount.lean` (`gsInc`, `gsAllocSt`). What compares addresses: Lean's `ptrEq` may only answer "the same value" faster. And
two sessions that copy at the same time: here one's copies end before the other's begin. Their steps only read the shared objects
and take addresses that are free, so that it holds in any order.

| here | in the code | as read |
|---|---|---|
| `own` | `engines/lean-obj/src/obj.rs` `Obj::own_copy` | `bdbf578b` |
| `own`: the copy | `engines/lean-obj/src/obj.rs` `Obj::copy_ctor` | `26738e6a` |
| `own`: the copy | `engines/lean-obj/src/obj.rs` `Obj::copy_ctor_map` | `1a0d92d4` |
| `ownAll` | `ports/slean-lean/src/env/session_base.rs` `refreshed_states` | `d20c8578` |
| who holds what: the session's environment | `ports/slean-lean/src/env/session_base.rs` `refreshed` | `53f9da71` |
-/

namespace OwnStates

inductive Val where
  | scalar (n : Nat)
  | ptr (a : Nat)

/-- An object: a constructor's, or another kind (an array, a closure, …), which is never copied. -/
structure Cell where
  isCtor : Bool
  tag : Nat
  scalars : List Nat
  fields : List Val

/-- The objects by their addresses. `next` and all above are free. -/
structure Heap where
  cell : Nat → Option Cell
  next : Nat

/-- Nothing lies at `next` or above, and no object points there. -/
def Heap.Closed (h : Heap) : Prop :=
  (∀ a, h.next ≤ a → h.cell a = none) ∧ ∀ a c, h.cell a = some c → ∀ b, Val.ptr b ∈ c.fields → b < h.next

/-- `v` is a scalar or points to where an object may lie. -/
def Heap.Has (h : Heap) : Val → Prop
  | .scalar _ => True
  | .ptr a => a < h.next

/-- What a program sees of a value that looks `d` objects deep. -/
inductive Tree where
  | scalar (n : Nat)
  | deeper
  | nothing
  | object (isCtor : Bool) (tag : Nat) (scalars : List Nat) (fields : List Tree)

def look (h : Heap) : Nat → Val → Tree
  | _, .scalar n => .scalar n
  | 0, .ptr _ => .deeper
  | d + 1, .ptr a =>
    match h.cell a with
    | none => .nothing
    | some c => .object c.isCtor c.tag c.scalars (c.fields.map (look h d))

/-- `h` with the object `c` at a free address. -/
def Heap.and (h : Heap) (c : Cell) : Heap :=
  { cell := fun a => if a = h.next then some c else h.cell a, next := h.next + 1 }

/-- Whether a session copies what is at `a`: a constructor object that it `wants` a copy of. In the code: one whose references are
counted when the session takes the import, which may change (an object can stop being counted), so each session has a `wants`. -/
def Heap.copied (h : Heap) (wants : Nat → Bool) (a : Nat) : Prop := ∃ c, h.cell a = some c ∧ c.isCtor = true ∧ wants a = true

/-- The state that a session gets for `v`. -/
def own (wants : Nat → Bool) (h : Heap) : Val → Heap × Val
  | .scalar n => (h, .scalar n)
  | .ptr a =>
    match h.cell a with
    | none => (h, .ptr a)
    | some c => if c.isCtor = true ∧ wants a = true then (h.and c, .ptr h.next) else (h, .ptr a)

/-- The states of an array, one after another. -/
def ownAll (wants : Nat → Bool) (h : Heap) : List Val → Heap × List Val
  | [] => (h, [])
  | v :: vs => ((ownAll wants (own wants h v).1 vs).1, (own wants h v).2 :: (ownAll wants (own wants h v).1 vs).2)

variable {wants : Nat → Bool}

/-- One of the two is so. -/
theorem own_cases (h : Heap) (v : Val) :
    (∃ a c, v = .ptr a ∧ h.cell a = some c ∧ h.copied wants a ∧ own wants h v = (h.and c, .ptr h.next)) ∨
      (own wants h v = (h, v) ∧ ∀ a, v = .ptr a → ¬ h.copied wants a) := by
  cases v with
  | scalar => exact .inr ⟨rfl, nofun⟩
  | ptr a =>
    cases o : h.cell a with
    | none => exact .inr ⟨by simp [own, o], fun _ e ⟨c, i, _⟩ => by cases e; rw [o] at i; cases i⟩
    | some c =>
      by_cases k : c.isCtor = true ∧ wants a = true
      · exact .inl ⟨a, c, rfl, o, ⟨c, o, k⟩, by simp [own, o, k]⟩
      · refine .inr ⟨by simp only [own, o, k, ite_false], fun _ e ⟨x, i, t⟩ => ?_⟩
        cases e; rw [o] at i; cases i; exact k t

/-- `h'` has all that `h` had. -/
def Keeps (h h' : Heap) : Prop := h.next ≤ h'.next ∧ ∀ a, a < h.next → h'.cell a = h.cell a

theorem Keeps.refl (h : Heap) : Keeps h h := ⟨Nat.le_refl _, fun _ _ => rfl⟩

theorem Keeps.trans {a b c : Heap} (x : Keeps a b) (y : Keeps b c) : Keeps a c :=
  ⟨Nat.le_trans x.1 y.1, fun i l => (y.2 i (Nat.lt_of_lt_of_le l x.1)).trans (x.2 i l)⟩

theorem Keeps.has {h h' : Heap} (k : Keeps h h') {v : Val} (i : h.Has v) : h'.Has v := by
  cases v with
  | scalar => trivial
  | ptr a => exact Nat.lt_of_lt_of_le i k.1

theorem Heap.Closed.fields {h : Heap} (c : h.Closed) {a : Nat} {x : Cell} (o : h.cell a = some x) {v : Val} (m : v ∈ x.fields) :
    h.Has v := by
  cases v with
  | scalar => trivial
  | ptr b => exact c.2 a x o b m

/-- Whoever has a value of `h` sees the same in `h'`. -/
theorem Keeps.look {h h' : Heap} (k : Keeps h h') (c : h.Closed) (d : Nat) {v : Val} (i : h.Has v) : look h' d v = look h d v := by
  induction d generalizing v with
  | zero => cases v <;> rfl
  | succ d ih =>
    cases v with
    | scalar => rfl
    | ptr a =>
      simp only [OwnStates.look, k.2 a i]
      cases o : h.cell a with
      | none => rfl
      | some x => simp only [List.map_congr_left fun w m => ih (c.fields o m)]

theorem Heap.Closed.and {h : Heap} (c : h.Closed) {x : Cell} (f : ∀ b, Val.ptr b ∈ x.fields → b < h.next) :
    (h.and x).Closed ∧ Keeps h (h.and x) := by
  refine ⟨⟨fun a l => ?_, fun a y e b m => ?_⟩, Nat.le_succ _, fun a l => ?_⟩
  · have l : h.next + 1 ≤ a := l
    simp only [Heap.and, Nat.ne_of_gt (Nat.lt_of_succ_le l), ite_false]
    exact c.1 a (Nat.le_of_succ_le l)
  · simp only [Heap.and] at e ⊢
    split at e
    · cases e; exact Nat.lt_succ_of_lt (f b m)
    · exact Nat.lt_succ_of_lt (c.2 a y e b m)
  · simp only [Heap.and, Nat.ne_of_lt l, ite_false]

/-- What a session's getting its own state for `v` does to the heap. -/
theorem own_keeps {h : Heap} (c : h.Closed) {v : Val} (i : h.Has v) :
    (own wants h v).1.Closed ∧ Keeps h (own wants h v).1 ∧ (own wants h v).1.Has (own wants h v).2 := by
  rcases own_cases (wants := wants) h v with ⟨a, x, rfl, o, _, e⟩ | ⟨e, _⟩ <;> rw [e]
  · have r := c.and fun b m => c.2 a x o b m
    exact ⟨r.1, r.2, Nat.lt_succ_self _⟩
  · exact ⟨c, .refl h, i⟩

/-- **Theorem.** A copy is the same value as the original, however deep one looks. -/
theorem a_copy_is_the_same {h : Heap} (c : h.Closed) {v : Val} (i : h.Has v) (d : Nat) :
    look (own wants h v).1 d (own wants h v).2 = look h d v := by
  have k := (own_keeps (wants := wants) c i).2.1
  rcases own_cases (wants := wants) h v with ⟨a, x, rfl, o, _, e⟩ | ⟨e, _⟩ <;> rw [e] at k ⊢
  cases d with
  | zero => rfl
  | succ d =>
    have e : (h.and x).cell h.next = some x := by simp [Heap.and]
    simp only [look, e, o, List.map_congr_left fun w m => k.look c d (c.fields o m)]

theorem ownAll_keeps {h : Heap} (c : h.Closed) {vs : List Val} (i : ∀ v, v ∈ vs → h.Has v) :
    (ownAll wants h vs).1.Closed ∧ Keeps h (ownAll wants h vs).1 := by
  induction vs generalizing h with
  | nil => exact ⟨c, .refl h⟩
  | cons v vs ih =>
    have k := own_keeps (wants := wants) c (i v (.head _))
    have r := ih k.1 fun w m => k.2.1.has (i w (.tail _ m))
    exact ⟨r.1, k.2.1.trans r.2⟩

/-- **Theorem.** The states of a session's own array are those of the shared one, each in its place. -/
theorem the_states_are_the_same {h : Heap} (c : h.Closed) {vs : List Val} (i : ∀ v, v ∈ vs → h.Has v) (d : Nat) :
    (ownAll wants h vs).2.map (look (ownAll wants h vs).1 d) = vs.map (look h d) := by
  induction vs generalizing h with
  | nil => rfl
  | cons v vs ih =>
    have k := own_keeps (wants := wants) c (i v (.head _))
    have more w (m : w ∈ vs) : (own wants h v).1.Has w := k.2.1.has (i w (.tail _ m))
    simp only [ownAll, List.map_cons]
    rw [(ownAll_keeps k.1 more).2.look k.1 d k.2.2, a_copy_is_the_same c (i v (.head _)), ih k.1 more,
      List.map_congr_left fun w m => k.2.1.look c d (i w (.tail _ m))]

/-- **Theorem.** Whoever holds a value of before sees no difference: the shared import, and the sessions that took it earlier. -/
theorem nobody_else_sees_it {h : Heap} (c : h.Closed) {vs : List Val} (i : ∀ v, v ∈ vs → h.Has v) (d : Nat) {w : Val}
    (o : h.Has w) : look (ownAll wants h vs).1 d w = look h d w :=
  (ownAll_keeps c i).2.look c d o

/-- What is in a session's own array: an object that wasn't there before, or one of the shared array's that isn't copied. -/
theorem in_own {h : Heap} (c : h.Closed) {vs : List Val} (i : ∀ v, v ∈ vs → h.Has v) {a : Nat}
    (m : Val.ptr a ∈ (ownAll wants h vs).2) :
    a < (ownAll wants h vs).1.next ∧ (h.next ≤ a ∨ Val.ptr a ∈ vs ∧ ¬ h.copied wants a) := by
  induction vs generalizing h with
  | nil => cases m
  | cons v vs ih =>
    have k := own_keeps (wants := wants) c (i v (.head _))
    have more w (m : w ∈ vs) : (own wants h v).1.Has w := k.2.1.has (i w (.tail _ m))
    simp only [ownAll, List.mem_cons] at m ⊢
    rcases m with m | m
    · refine ⟨(ownAll_keeps k.1 more).2.has (m ▸ k.2.2 : (own wants h v).1.Has (.ptr a)), ?_⟩
      rcases own_cases (wants := wants) h v with ⟨b, x, rfl, _, _, e⟩ | ⟨e, n⟩ <;> rw [e] at m
      · cases m; exact .inl (Nat.le_refl _)
      · exact .inr ⟨.inl m, n a m.symm⟩
    · have r := ih k.1 more m
      refine ⟨r.1, r.2.imp (Nat.le_trans k.2.1.1) fun ⟨l, n⟩ => ⟨.inr l, fun ⟨x, o, t⟩ => n ⟨x, ?_, t⟩⟩⟩
      rw [k.2.1.2 a (i _ (.tail _ l)), o]

/-- **Theorem.** Two sessions take the same import, one after the other, whatever is made in between (`between`): an object in the
arrays of both is one of the shared array's that neither of them copied. -/
theorem only_what_nobody_copied_is_in_both {wants₂ : Nat → Bool} {h h₂ : Heap} (c : h.Closed) (c₂ : h₂.Closed) {vs : List Val}
    (i : ∀ v, v ∈ vs → h.Has v) (between : Keeps (ownAll wants h vs).1 h₂) {a : Nat} (first : Val.ptr a ∈ (ownAll wants h vs).2)
    (second : Val.ptr a ∈ (ownAll wants₂ h₂ vs).2) : Val.ptr a ∈ vs ∧ ¬ h.copied wants a ∧ ¬ h₂.copied wants₂ a := by
  have i₂ v (m : v ∈ vs) : h₂.Has v := ((ownAll_keeps c i).2.trans between).has (i v m)
  have one := in_own c i first
  have two := in_own c₂ i₂ second
  have old : a < h₂.next := Nat.lt_of_lt_of_le one.1 between.1
  rcases two.2 with new | ⟨m, n₂⟩
  · exact absurd old (Nat.not_lt.2 new)
  · rcases one.2 with new | ⟨_, n⟩
    · exact absurd (show a < h.next from i _ m) (Nat.not_lt.2 new)
    · exact ⟨m, n, n₂⟩

#print axioms a_copy_is_the_same
#print axioms the_states_are_the_same
#print axioms nobody_else_sees_it
#print axioms only_what_nobody_copied_is_in_both

end OwnStates
