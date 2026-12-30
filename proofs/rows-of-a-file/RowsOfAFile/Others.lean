import RowsOfAFile.Expressions

/-!
# Everything else

What `Walk::value` gives is right: the object of the row that it says is the one that was asked for, whatever it's made of.
-/

namespace RowsOfAFile

open Out

section
variable {K : Beside} {I : Type} [DecidableEq I] {g : Graph I}

theorem note_other {s : Room K I} {i : I} {made : Ref} (h : s.Good g) (is : RefOk g s.reader K (.obj i) made) : s.Goes g { s with others := put s.others i (some made) } := by
  refine ⟨⟨h.store, h.sound, h.first, h.noted, h.data, h.names, h.levels, h.lists, h.mdatas, h.syntaxes, h.exprs, fun j r e => ?_⟩, .refl s⟩
  unfold put at e
  simp only at e
  split at e
  · next c => cases e; subst c; exact is
  · exact h.others j r e

/-- `Walk::known`. (A name or an expression that's one by its looks alone is none: it's gone through as any object is.) -/
theorem known_goes (typed : g.Typed) {rounds : Nat} {s s' : Room K I} {c : Child I} {made : Ref ⊕ (I × Node I)} (h : s.Good g) (e : known g rounds c s = some (ok (made, s'))) :
    s.Goes g s' ∧ (∀ r, made = .inl r → RefOk g s'.reader K c r) ∧ ∀ i n, made = .inr (i, n) → c = .obj i ∧ g.node i = ok n := by
  unfold known at e
  cases c with
  | scalar n => obtain ⟨rfl, rfl⟩ := W.pure_ok.mp e; exact ⟨.refl h, fun r e => by cases e; exact ⟨_, .scalar n, .scalar⟩, nofun⟩
  | obj i =>
    dsimp only at e
    step t s1 e1 at e
    obtain ⟨rfl, rfl⟩ := W.get_ok.mp e1
    cases k : s1.others i with
    | some r => simp only [k] at e; obtain ⟨rfl, rfl⟩ := W.pure_ok.mp e; exact ⟨.refl h, fun _ e => by cases e; exact h.others i r k, nofun⟩
    | none =>
      simp only [k] at e
      step node s2 e2 at e
      obtain ⟨k2, rfl⟩ := W.lift_ok.mp e2
      step aName s3 e3 at e
      have n3 : s2.Goes g s3 ∧ ∀ r, aName = some r → RefOk g s3.reader K (.obj i) r := by
        split at e3
        · split at e3
          · step n s4 e4 at e3
            obtain ⟨rfl, rfl⟩ := W.pure_ok.mp e3
            obtain ⟨g4, k4⟩ := name_goes typed h e4
            refine ⟨g4, fun r e => ?_⟩
            obtain ⟨n, rfl, rfl⟩ := Option.map_eq_some_iff.mp e
            obtain ⟨o, v, io, no_⟩ := k4 _ rfl
            exact ⟨o, io, .name no_⟩
          · obtain ⟨rfl, rfl⟩ := W.pure_ok.mp e3; exact ⟨.refl h, nofun⟩
        · obtain ⟨rfl, rfl⟩ := W.pure_ok.mp e3; exact ⟨.refl h, nofun⟩
      obtain ⟨g3, k3⟩ := n3
      step typed' s4 e4 at e
      have n4 : s3.Goes g s4 ∧ ∀ r, typed' = some r → RefOk g s4.reader K (.obj i) r := by
        cases aName with
        | some r => obtain ⟨rfl, rfl⟩ := W.pure_ok.mp e4; exact ⟨.refl g3.good, k3⟩
        | none => cases node with
          | ctor tag fields scalars =>
            dsimp only at e4
            split at e4
            · step n s5 e5 at e4
              obtain ⟨rfl, rfl⟩ := W.pure_ok.mp e4
              obtain ⟨g5, k5⟩ := expr_goes typed g3.good e5
              refine ⟨g5, fun r e => ?_⟩
              obtain ⟨n, rfl, rfl⟩ := Option.map_eq_some_iff.mp e
              obtain ⟨o, v, io, eo⟩ := k5 _ rfl
              exact ⟨o, io, .expr eo⟩
            · obtain ⟨rfl, rfl⟩ := W.pure_ok.mp e4; exact ⟨.refl g3.good, nofun⟩
          | _ => obtain ⟨rfl, rfl⟩ := W.pure_ok.mp e4; exact ⟨.refl g3.good, nofun⟩
      obtain ⟨g4, k4⟩ := n4
      cases typed' with
      | some r =>
        dsimp only at e
        step u s5 e5 at e
        have := W.change_ok.mp e5
        subst this
        obtain ⟨rfl, rfl⟩ := W.pure_ok.mp e
        have g5 := note_other (i := i) g4.good (k4 _ rfl)
        exact ⟨(g3.trans g4).trans g5, fun _ e => by cases e; exact (k4 _ rfl).mono g5.reader, nofun⟩
      | none => obtain ⟨rfl, rfl⟩ := W.pure_ok.mp e; exact ⟨g3.trans g4, nofun, fun j n e => by cases e; exact ⟨rfl, k2⟩⟩

omit [DecidableEq I] in
/-- What a value refers to is there. -/
theorem RefIs.has {s : Room K I} {r : Ref} {o : Obj} (i : RefIs K s.reader r o) : ∀ q ∈ r.refers, q.2 < (s.table q.1).length := by
  cases i with
  | scalar => simp [Ref.refers]
  | name n => simpa [Ref.refers] using n.has
  | level n => simpa [Ref.refers] using n.has
  | expr n => simpa [Ref.refers] using n.has
  | str t => simpa [Ref.refers] using Room.has t
  | ctor row => simpa [Ref.refers] using Room.has row
  | array row => simpa [Ref.refers] using Room.has row
  | sarray row => simpa [Ref.refers] using Room.has row
  | thunk row => simpa [Ref.refers] using Room.has row
  | task row => simpa [Ref.refers] using Room.has row
  | num row => simpa [Ref.refers] using Room.has row

omit [DecidableEq I] in
/-- A scalar among them is one of a word. -/
theorem RefIs.small {p : Reader} {c : Child I} {r : Ref} {o : Obj} (i : RefIs K p r o) (j : Is g c o) (t : c.Typed) : ∀ v, r = .scalar v → v < 2 ^ 63 := fun v e => by
  subst e; cases i; cases j; exact t

omit [DecidableEq I] in
/-- A value's row that's asked for by what refers to it. -/
theorem value_goes {s s' : Room K I} {kind tag : Nat} {scalars : Bytes} {refs : List Ref} {r : Nat} (h : s.Good g) (scalars_ : ∀ v, .scalar v ∈ refs → v < 2 ^ 63) (there : ∀ f ∈ refs, ∀ q ∈ f.refers, q.2 < (s.table q.1).length) (e : row 8 (.value kind tag scalars refs) s = some (ok (r, s'))) :
    s.Goes g s' ∧ s'.reader 8 r = some (.value kind tag scalars refs) :=
  row_goes (t := 8) h (by decide) (fresh_row (t := 8) (x := .value kind tag scalars refs) rfl scalars_ (by decide) (by
    simp only [RawRow.refers, List.mem_flatten, List.mem_map]
    rintro q ⟨_, ⟨f, hf, rfl⟩, hq⟩
    exact there f hf q hq)) e

omit [DecidableEq I] in
/-- **`Walk::value_of`: the row of an object whose parts have theirs.** -/
theorem valueOf_goes (typed : g.Typed) {s s' : Room K I} {i : I} {node : Node I} {refs : List Ref} {made : Ref} (h : s.Good g) (its : g.node i = ok node) (each : Each (fun c r => RefOk g s.reader K c r) node.children refs) (e : valueOf_ refs node s = some (ok (made, s'))) :
    s.Goes g s' ∧ RefOk g s'.reader K (.obj i) made := by
  obtain ⟨os, h1, h2⟩ := each.split
  have there := h2.all (P := fun f => ∀ q ∈ f.refers, q.2 < (s.table q.1).length) fun _ _ x => x.has
  have small : ∀ v, Ref.scalar v ∈ refs → v < 2 ^ 63 := fun v hv => by
    obtain ⟨j, hj⟩ := List.getElem?_of_mem hv
    have lt := (List.getElem?_eq_some_iff.mp hj).1
    rw [each.1] at lt
    have hc := List.getElem?_eq_getElem lt
    obtain ⟨o, io, ro⟩ := each.2 j _ _ hc hj
    exact ro.small io ((typed _ _ its).2 _ (List.getElem_mem lt)) v rfl
  -- its parts' objects, as whoever reads the rows then finds them
  have parts {q : Reader} (le : s.reader.Le q) := h2.mono fun _ _ x => x.mono le
  unfold valueOf_ at e
  split at e
  · next tag fields scalars =>
    obtain ⟨r, e1, rfl⟩ := W.map_ok.mp e
    obtain ⟨g1, k1⟩ := value_goes h small there e1
    exact ⟨g1, _, .ctor its h1.1 h1.2, .ctor k1 h2.1 (parts g1.reader).2⟩
  · next l =>
    obtain ⟨r, e1, rfl⟩ := W.map_ok.mp e
    obtain ⟨g1, k1⟩ := value_goes h small there e1
    exact ⟨g1, _, .array its h1.1 h1.2, .array k1 h2.1 (parts g1.reader).2⟩
  · next size data =>
    split at e
    · next small =>
      obtain ⟨r, e1, rfl⟩ := W.map_ok.mp e
      obtain ⟨g1, k1⟩ := value_goes h (by simp) (by simp) e1
      exact ⟨g1, _, .sarray its, .sarray k1 small⟩
    · cases (W.lift_ok.mp e).1
  · next b =>
    split at e
    · next tb =>
      obtain ⟨r, e1, rfl⟩ := W.map_ok.mp e
      obtain ⟨g1, k1⟩ := text_goes h tb e1
      exact ⟨g1, _, .str its, .str k1⟩
    · cases (W.lift_ok.mp e).1
  · next neg limbs =>
    obtain ⟨r, e1, rfl⟩ := W.map_ok.mp e
    obtain ⟨g1, k1⟩ := value_goes h (by simp) (by simp) e1
    exact ⟨g1, _, .num its, .num k1 (typed _ _ its).1⟩
  · next c =>
    obtain ⟨r, e1, rfl⟩ := W.map_ok.mp e
    match refs, os, h1, h2 with
    | [f], [o], h1, h2 =>
      obtain ⟨i1, -⟩ := Each.cons.mp h1
      obtain ⟨i2, -⟩ := Each.cons.mp h2
      obtain ⟨g1, k1⟩ := value_goes h small there e1
      exact ⟨g1, _, .thunk its i1, .thunk k1 (i2.mono g1.reader)⟩
    | _, [], h1, _ => cases h1.1
    | _, _ :: _ :: _, h1, _ => simp [Node.children] at h1; exact absurd h1.1 (by simp)
    | [], [_], _, h2 => cases h2.1
    | _ :: _ :: _, [_], _, h2 => exact absurd h2.1 (by simp)
  · next c =>
    obtain ⟨r, e1, rfl⟩ := W.map_ok.mp e
    match refs, os, h1, h2 with
    | [f], [o], h1, h2 =>
      obtain ⟨i1, -⟩ := Each.cons.mp h1
      obtain ⟨i2, -⟩ := Each.cons.mp h2
      obtain ⟨g1, k1⟩ := value_goes h small there e1
      exact ⟨g1, _, .task its i1, .task k1 (i2.mono g1.reader)⟩
    | _, [], h1, _ => cases h1.1
    | _, _ :: _ :: _, h1, _ => simp [Node.children] at h1; exact absurd h1.1 (by simp)
    | [], [_], _, h2 => cases h2.1
    | _ :: _ :: _, [_], _, h2 => exact absurd h2.1 (by simp)
  · cases (W.lift_ok.mp e).1

/-- An object whose parts are gone through. -/
structure OpenOther.Ok (g : Graph I) (K : Beside) (p : Reader) (a : OpenOther I) (refs : List Ref) : Prop where
  node : g.node a.id = ok a.node
  done : Each (fun c r => RefOk g p K c r) (a.node.children.take refs.length) refs

omit [DecidableEq I] in
theorem OpenOther.Ok.mono {p q : Reader} (le : p.Le q) {a : OpenOther I} {refs : List Ref} (h : a.Ok g K p refs) : a.Ok g K q refs := ⟨h.node, h.done.mono fun _ _ x => x.mono le⟩

/-- What's asked for next is the part of the one that's open last; `top` is the object that was asked for. -/
def OtherStack (g : Graph I) (K : Beside) (p : Reader) (top : Child I) : Child I → List (OpenOther I) → Prop
  | c, [] => c = top
  | c, a :: rest => a.Ok g K p a.refs ∧ a.node.children[a.refs.length]? = some c ∧ OtherStack g K p top (.obj a.id) rest

omit [DecidableEq I] in
theorem OtherStack.mono {p q : Reader} (le : p.Le q) {top c : Child I} {l : List (OpenOther I)} (h : OtherStack g K p top c l) : OtherStack g K q top c l := by
  induction l generalizing c with
  | nil => exact h
  | cons a l ih => exact ⟨h.1.mono le, h.2.1, ih h.2.2⟩

/-- Where the loop in `Walk::value` is. -/
def OtherAt (g : Graph I) (K : Beside) (p : Reader) (top : Child I) : Child I ⊕ Option Ref → List (OpenOther I) → Prop
  | .inl c, l => OtherStack g K p top c l
  | .inr (some r), l => ∃ c, RefOk g p K c r ∧ OtherStack g K p top c l
  | .inr none, a :: rest => a.Ok g K p a.refs ∧ a.refs = [] ∧ OtherStack g K p top (.obj a.id) rest
  | .inr none, [] => False

theorem valueLoop_goes (typed : g.Typed) {most rounds : Nat} {s s' : Room K I} {top : Child I} {now : Child I ⊕ Option Ref} {open_ : List (OpenOther I)} {made : Ref} (h : s.Good g) (at_ : OtherAt g K s.reader top now open_) (e : valueLoop g most rounds now open_ s = some (ok (made, s'))) :
    s.Goes g s' ∧ RefOk g s'.reader K top made := by
  induction rounds generalizing s now open_ with
  | zero => exact absurd e W.stuck_ok
  | succ rounds ih =>
    cases now with
    | inl c =>
      unfold valueLoop at e
      step x s1 e1 at e
      obtain ⟨g1, k1, k2⟩ := known_goes typed h e1
      have st : OtherStack g K s.reader top c open_ := at_
      cases x with
      | inl r =>
        dsimp only at e
        obtain ⟨g2, k⟩ := ih g1.good (now := .inr (some r)) (open_ := open_) ⟨c, k1 _ rfl, st.mono g1.reader⟩ e
        exact ⟨g1.trans g2, k⟩
      | inr x =>
        obtain ⟨i, node⟩ := x
        obtain ⟨rfl, its⟩ := k2 _ _ rfl
        dsimp only at e
        obtain ⟨g2, k⟩ := ih g1.good (now := .inr none) (open_ := ⟨i, node, []⟩ :: open_) ⟨⟨its, .nil⟩, rfl, st.mono g1.reader⟩ e
        exact ⟨g1.trans g2, k⟩
    | inr made' =>
      cases open_ with
      | nil =>
        unfold valueLoop at e
        cases made' with
        | none => exact at_.elim
        | some r =>
          obtain ⟨h1, rfl⟩ := W.pure_ok.mp e
          subst h1
          obtain ⟨c, h1, h2⟩ := at_
          cases h2
          exact ⟨.refl h, h1⟩
      | cons a rest =>
        unfold valueLoop at e
        dsimp only at e
        have k : a.Ok g K s.reader (a.refs ++ made'.toList) ∧ OtherStack g K s.reader top (.obj a.id) rest := by
          cases made' with
          | none =>
            obtain ⟨h1, h2, h3⟩ := at_
            simpa using ⟨h1, h3⟩
          | some r =>
            obtain ⟨c, h1, h2, h3, h4⟩ := at_
            exact ⟨⟨h2.node, h2.done.up h3 h1⟩, h4⟩
        obtain ⟨own, st⟩ := k
        cases hc : a.node.children[(a.refs ++ made'.toList).length]? with
        | some c =>
          simp only [hc] at e
          exact ih h (now := .inl c) (open_ := { a with refs := a.refs ++ made'.toList } :: rest) ⟨⟨own.node, own.done⟩, hc, st⟩ e
        | none =>
          simp only [hc] at e
          have whole : a.node.children.take (a.refs ++ made'.toList).length = a.node.children := List.take_of_length_le (List.getElem?_eq_none_iff.mp hc)
          have parts := own.done
          rw [whole] at parts
          step r s1 e1 at e
          obtain ⟨g1, k1⟩ := valueOf_goes typed h own.node parts e1
          step u s2 e2 at e
          have g2 : s1.Goes g s2 := by
            split at e2
            · obtain ⟨-, rfl⟩ := W.pure_ok.mp e2; exact .refl g1.good
            · have := W.change_ok.mp e2
              subst this
              exact note_other g1.good k1
          obtain ⟨g3, k3⟩ := ih g2.good (now := .inr (some r)) (open_ := rest) ⟨.obj a.id, k1.mono g2.reader, st.mono (g1.trans g2).reader⟩ e
          exact ⟨(g1.trans g2).trans g3, k3⟩

/-- **`Walk::value`: the object of the row that it says is the one that was asked for,** whatever it's made of. -/
theorem walk_goes (typed : g.Typed) {rounds : Nat} {s s' : Room K I} {c : Child I} {made : Ref} (h : s.Good g) (e : value g rounds c s = some (ok (made, s'))) : s.Goes g s' ∧ RefOk g s'.reader K c made :=
  valueLoop_goes typed h (now := .inl c) (open_ := []) rfl e

end

end RowsOfAFile
