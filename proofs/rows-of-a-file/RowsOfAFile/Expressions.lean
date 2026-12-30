import RowsOfAFile.ListsSyntax

/-!
# Expressions

What `Walk::expr` gives is right: the object of the row that it says is the one that was asked for.
-/

namespace RowsOfAFile

open Out

section
variable {K : Beside} {I : Type} [DecidableEq I] {g : Graph I}

theorem note_expr {s : Room K I} {i : I} {made : Nat} (h : s.Good g) (is : ExprOk g s.reader K (.obj i) made) : s.Goes g { s with exprs := put s.exprs i (some made) } := by
  refine ⟨⟨h.store, h.sound, h.first, h.noted, h.data, h.names, h.levels, h.lists, h.mdatas, h.syntaxes, fun j r e => ?_, h.others⟩, .refl s⟩
  unfold put at e
  simp only at e
  split at e
  · next c => cases e; subst c; exact is
  · exact h.exprs j r e
theorem note_none {s : Room K I} {i : I} (h : s.Good g) : s.Goes g { s with noExprs := put s.noExprs i true } :=
  ⟨⟨h.store, h.sound, h.first, h.noted, h.data, h.names, h.levels, h.lists, h.mdatas, h.syntaxes, h.exprs, h.others⟩, .refl s⟩

omit [DecidableEq I] in
theorem besides_expr {s s' : Room K I} {r w h' : Nat} {o : Obj} (h : s.Good g) (e : besides 4 r s = some (ok (w, s'))) (n : ExprIs K s.reader r o h') : s' = s ∧ w = h' := by
  obtain ⟨rfl, k⟩ := besides_is h (by simp) e
  obtain ⟨o', k⟩ := k.2.2 rfl
  exact ⟨rfl, (k.one n).2⟩

/-- Which of a term's fields are terms, how many it has, and which others there are. -/
theorem exprKids_is {tag n : Nat} {kids : List Nat} (h : exprKids tag = some (n, kids)) :
    (tag = 0 ∧ n = 1 ∧ kids = []) ∨ (tag = 1 ∧ n = 1 ∧ kids = []) ∨ (tag = 2 ∧ n = 1 ∧ kids = []) ∨ (tag = 3 ∧ n = 1 ∧ kids = []) ∨ (tag = 4 ∧ n = 2 ∧ kids = []) ∨ (tag = 5 ∧ n = 2 ∧ kids = [0, 1]) ∨ (tag = 6 ∧ n = 3 ∧ kids = [1, 2]) ∨ (tag = 7 ∧ n = 3 ∧ kids = [1, 2]) ∨
      (tag = 8 ∧ n = 4 ∧ kids = [1, 2, 3]) ∨ (tag = 9 ∧ n = 1 ∧ kids = []) ∨ (tag = 10 ∧ n = 2 ∧ kids = [1]) ∨ (tag = 11 ∧ n = 3 ∧ kids = [2]) := by
  unfold exprKids at h
  split at h <;> simp_all

/-- The object's own scalars: the word `data`, and behind it a byte for a binder, with the rest of its word or without. -/
theorem likeAnExpr_is {tag n : Nat} {scalars : Bytes} (h : isLikeAnExpr tag n scalars = true) : ∃ kids, exprKids tag = some (n, kids) ∧ ((¬(tag = 6 ∨ tag = 7 ∨ tag = 8) ∧ scalars.length = 8) ∨ ((tag = 6 ∨ tag = 7 ∨ tag = 8) ∧ (scalars.length = 9 ∨ scalars.length = 16))) := by
  unfold isLikeAnExpr at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨h1, h2⟩ := h
  obtain ⟨⟨a, b⟩, h3, h4⟩ := Option.map_eq_some_iff.mp h1
  simp only at h4; subst h4
  refine ⟨b, h3, ?_⟩
  split at h2
  · next c => exact .inr ⟨c, by simpa using h2⟩
  · next c => exact .inl ⟨c, by simpa using h2⟩

/-- An open expression: its object, what was made of its first field where that's a name or metadata, and its terms that are done. -/
structure OpenExpr.Ok (g : Graph I) (K : Beside) (p : Reader) (a : OpenExpr I) : Prop where
  node : g.node a.id = ok (.ctor a.tag a.fields a.scalars)
  like : isLikeAnExpr a.tag a.fields.length a.scalars = true
  name : a.tag = 6 ∨ a.tag = 7 ∨ a.tag = 8 ∨ a.tag = 11 → ∃ c, a.fields[0]? = some c ∧ NameOk g p K c a.first
  mdata : a.tag = 10 → ∃ c, a.fields[0]? = some c ∧ MDataOk g p K c a.first
  done : ∀ (j k e : Nat), (((exprKids a.tag).map Prod.snd).getD [])[j]? = some k → a.kids[j]? = some e → ∃ c, a.fields[k]? = some c ∧ ExprOk g p K c e
  few : a.kids.length ≤ (((exprKids a.tag).map Prod.snd).getD []).length

omit [DecidableEq I] in
theorem OpenExpr.Ok.mono {p q : Reader} (le : p.Le q) {a : OpenExpr I} (h : a.Ok g K p) : a.Ok g K q :=
  ⟨h.node, h.like, fun t => let ⟨c, h1, h2⟩ := h.name t; ⟨c, h1, h2.mono le⟩, fun t => let ⟨c, h1, h2⟩ := h.mdata t; ⟨c, h1, h2.mono le⟩, fun j k e h1 h2 => let ⟨c, h3, h4⟩ := h.done j k e h1 h2; ⟨c, h3, h4.mono le⟩, h.few⟩

/-- `Walk::open`. -/
theorem openExpr_goes (typed : g.Typed) {rounds : Nat} {s s' : Room K I} {i : I} {made : Option (OpenExpr I)} (h : s.Good g) (e : openExpr g rounds i s = some (ok (made, s'))) : s.Goes g s' ∧ ∀ a, made = some a → a.Ok g K s'.reader ∧ a.id = i ∧ a.kids = [] := by
  unfold openExpr at e
  step n s1 e1 at e
  obtain ⟨node, rfl⟩ := W.lift_ok.mp e1
  split at e
  · next tag fields scalars =>
    split at e
    · obtain ⟨rfl, rfl⟩ := W.pure_ok.mp e; exact ⟨.refl h, nofun⟩
    · next like =>
      have like : isLikeAnExpr tag fields.length scalars = true := by simpa using like
      step first s2 e2 at e
      obtain ⟨rfl, rfl⟩ := W.pure_ok.mp e
      have k : s1.Goes g s' ∧ ∀ f, first = some f → ((tag = 6 ∨ tag = 7 ∨ tag = 8 ∨ tag = 11) → ∃ c, fields[0]? = some c ∧ NameOk g s'.reader K c f) ∧ (tag = 10 → ∃ c, fields[0]? = some c ∧ MDataOk g s'.reader K c f) := by
        split at e2
        · next t =>
          cases hc : fields[0]? with
          | some c =>
            simp only [hc] at e2
            obtain ⟨g2, k2⟩ := name_goes typed h e2
            exact ⟨g2, fun f hf => ⟨fun _ => ⟨c, rfl, k2 f hf⟩, by omega⟩⟩
          | none => simp only [hc] at e2; cases (W.lift_ok.mp e2).1
        · next t =>
          split at e2
          · next t' =>
            cases hc : fields[0]? with
            | some c =>
              simp only [hc] at e2
              obtain ⟨g2, k2⟩ := mdata_goes typed h e2
              exact ⟨g2, fun f hf => ⟨by omega, fun _ => ⟨c, rfl, k2 f hf⟩⟩⟩
            | none => simp only [hc] at e2; cases (W.lift_ok.mp e2).1
          · next t' => obtain ⟨-, rfl⟩ := W.pure_ok.mp e2; exact ⟨.refl h, fun f _ => ⟨fun k => absurd k t, fun k => absurd k t'⟩⟩
      refine ⟨k.1, fun a ha => ?_⟩
      obtain ⟨f, rfl, rfl⟩ := Option.map_eq_some_iff.mp ha
      exact ⟨⟨node, like, (k.2 f rfl).1, (k.2 f rfl).2, by simp, Nat.zero_le _⟩, rfl, rfl⟩
  · obtain ⟨rfl, rfl⟩ := W.pure_ok.mp e; exact ⟨.refl h, nofun⟩

/-- The word of a term, its object's first eight bytes, and what stands behind it. -/
theorem scalars_are {scalars : Bytes} {w : Nat} (len : 8 ≤ scalars.length) (e : dataOf scalars = some w) : scalars = bytes 8 w ++ scalars.drop 8 := by
  unfold dataOf at e
  rw [ite_eq_left len] at e
  cases e
  rw [bytes_le (by rw [List.length_take]; omega), List.take_append_drop]

/-- A byte of a binder with nothing but zeros behind it is what's made of the number again. -/
theorem info_is {w : Nat} {x : UInt8} {rest : Bytes} (len : rest.length = 0 ∨ rest.length = 7) (zeros : rest.all (· = 0) = true) : wholeWords (bytes 8 w ++ x :: rest) = wholeWords (bytes 8 w ++ [x]) := by
  have zero : ∀ z ∈ rest, z = 0 := fun z hz => by simpa using List.all_eq_true.mp zeros z hz
  have rest_ : rest = List.replicate rest.length 0 := List.eq_replicate_iff.mpr ⟨rfl, zero⟩
  have eight : (bytes 8 w).length = 8 := length_bytes 8 w
  rcases len with l | l
  · rw [List.length_eq_zero_iff.mp l]
  · rw [rest_, l]
    unfold wholeWords
    simp [eight]

/-- What `Walk::view_of` says: which row, and Lean's word for it. `q` is any reader that has this row and all that was there. -/
def ViewIs (g : Graph I) (K : Beside) (s : Room K I) (a : OpenExpr I) (x : Expr) (w : Nat) : Prop :=
  (RawRow.expr x).Typed ∧ (∀ q ∈ x.refers, q.2 < (s.table q.1).length) ∧ ∀ (q : Reader) (r : Nat), s.reader.Le q → q 4 r = some (.expr x) → dataOf a.scalars = some w → ∃ o, Is g (.obj a.id) o ∧ ExprIs K q r o w

omit [DecidableEq I] in
/-- Terms with nothing but a word beside their fields. -/
theorem of_node {i : I} {tag : Nat} {fields : List (Child I)} {scalars : Bytes} {w : Nat} {os : List Obj} (node : g.node i = ok (.ctor tag fields scalars)) (len : scalars.length = 8) (e : dataOf scalars = some w) (each : Each (Is g) fields os) : Is g (.obj i) (.ctor tag os (bytes 8 w)) := by
  have := Is.ctor (l := os) node each.1 each.2
  rwa [wholeWords_of (by omega), ← dataOf_is len e] at this

/-- `Walk::view_of` of a number, a name, a level, a constant. -/
theorem viewOf_leaf (typed : g.Typed) {rounds : Nat} {s s' : Room K I} {a : OpenExpr I} {made : Option (Expr × Nat)} (h : s.Good g) (ok_ : a.Ok g K s.reader) (is : a.tag ≤ 4) (e : viewOf g rounds a s = some (ok (made, s'))) : s.Goes g s' ∧ ∀ x w, made = some (x, w) → ViewIs g K s' a x w := by
  have none_ : ∀ {t : Room K I}, s.Goes g t → (pure none : W K I (Option (Expr × Nat))) t = some (ok (made, s')) → s.Goes g s' ∧ ∀ x w, made = some (x, w) → ViewIs g K s' a x w := fun {t} gt e => by
    obtain ⟨rfl, rfl⟩ := W.pure_ok.mp e; exact ⟨gt, nofun⟩
  obtain ⟨id, tag, fields, scalars, first, kids⟩ := a
  obtain ⟨node, like, -, -, -, -⟩ := ok_
  simp only at node like is
  obtain ⟨ks, hk, len'⟩ := likeAnExpr_is like
  have len : scalars.length = 8 := by rcases len' with ⟨-, l⟩ | ⟨t, -⟩; exact l; omega
  clear len'
  have ty := (typed _ _ node).2
  rcases exprKids_is hk with ⟨rfl, l, -⟩ | ⟨rfl, l, -⟩ | ⟨rfl, l, -⟩ | ⟨rfl, l, -⟩ | ⟨rfl, l, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩
  · obtain ⟨c, rfl⟩ := List.length_eq_one_iff.mp l
    simp only [viewOf] at e
    step n s1 e1 at e
    obtain ⟨k1, rfl⟩ := W.lift_ok.mp e1
    cases n with
    | none => exact none_ (.refl h) e
    | some n =>
      dsimp only at e
      cases hw : K.bvar n with
      | none => simp only [hw] at e; exact none_ (.refl h) e
      | some w =>
        simp only [hw] at e
        obtain ⟨rfl, rfl⟩ := W.pure_ok.mp e
        obtain ⟨io, -⟩ := smallNat_is typed (ty _ (by simp [Node.children])) k1
        refine ⟨.refl h, fun x w' e => ?_⟩
        split at e
        · next lt => cases e; exact ⟨lt, by simp [Expr.refers], fun q r le row d => ⟨_, of_node node len d (Each.cons.mpr ⟨io, .nil⟩), .bvar row hw⟩⟩
        · cases e
  · obtain ⟨c, rfl⟩ := List.length_eq_one_iff.mp l
    simp only [viewOf] at e
    step n s1 e1 at e
    obtain ⟨g1, k1⟩ := name_goes typed h e1
    cases n with
    | none => exact none_ g1 e
    | some n =>
      dsimp only at e
      obtain ⟨o, v, io, no_⟩ := k1 _ rfl
      step w s2 e2 at e
      obtain ⟨rfl, rfl⟩ := besides_name g1.good e2 no_
      obtain ⟨rfl, rfl⟩ := W.pure_ok.mp e
      exact ⟨g1, fun x w' e => by cases e; exact ⟨trivial, by simpa [Expr.refers] using no_.has, fun q r le row d => ⟨_, of_node node len d (Each.cons.mpr ⟨io, .nil⟩), .fvar row (no_.mono le)⟩⟩⟩
  · obtain ⟨c, rfl⟩ := List.length_eq_one_iff.mp l
    simp only [viewOf] at e
    step n s1 e1 at e
    obtain ⟨g1, k1⟩ := name_goes typed h e1
    cases n with
    | none => exact none_ g1 e
    | some n =>
      dsimp only at e
      obtain ⟨o, v, io, no_⟩ := k1 _ rfl
      step w s2 e2 at e
      obtain ⟨rfl, rfl⟩ := besides_name g1.good e2 no_
      obtain ⟨rfl, rfl⟩ := W.pure_ok.mp e
      exact ⟨g1, fun x w' e => by cases e; exact ⟨trivial, by simpa [Expr.refers] using no_.has, fun q r le row d => ⟨_, of_node node len d (Each.cons.mpr ⟨io, .nil⟩), .mvar row (no_.mono le)⟩⟩⟩
  · obtain ⟨c, rfl⟩ := List.length_eq_one_iff.mp l
    simp only [viewOf] at e
    step n s1 e1 at e
    obtain ⟨g1, k1⟩ := level_goes typed h e1
    cases n with
    | none => exact none_ g1 e
    | some n =>
      dsimp only at e
      obtain ⟨o, v, io, lo⟩ := k1 _ rfl
      step w s2 e2 at e
      obtain ⟨rfl, rfl⟩ := besides_level g1.good e2 lo
      obtain ⟨rfl, rfl⟩ := W.pure_ok.mp e
      exact ⟨g1, fun x w' e => by cases e; exact ⟨trivial, by simpa [Expr.refers] using lo.has, fun q r le row d => ⟨_, of_node node len d (Each.cons.mpr ⟨io, .nil⟩), .sort row (lo.mono le)⟩⟩⟩
  · obtain ⟨c, d, rfl⟩ := two_of l
    simp only [viewOf] at e
    step n s1 e1 at e
    obtain ⟨g1, k1⟩ := name_goes typed h e1
    cases n with
    | none => exact none_ g1 e
    | some n =>
      dsimp only at e
      obtain ⟨o, v, io, no_⟩ := k1 _ rfl
      step ls s2 e2 at e
      obtain ⟨g2, k2⟩ := levels_goes typed g1.good e2
      cases ls with
      | none => exact none_ (g1.trans g2) e
      | some ls =>
        obtain ⟨ls, all⟩ := ls
        dsimp only at e
        obtain ⟨o', io', ls_⟩ := k2 _ rfl
        have no2 := no_.mono g2.reader
        step w s3 e3 at e
        obtain ⟨rfl, rfl⟩ := besides_name g2.good e3 no2
        obtain ⟨rfl, rfl⟩ := W.pure_ok.mp e
        have there : ls < (s'.table 3).length := by cases ls_ with | mk row _ => exact Room.has row
        exact ⟨g1.trans g2, fun x w' e => by cases e; exact ⟨trivial, by simpa [Expr.refers] using ⟨no2.has, there⟩, fun q r le row d => ⟨_, of_node node len d (Each.cons.mpr ⟨io, Each.cons.mpr ⟨io', .nil⟩⟩), .const row (no2.mono le) (ls_.mono le)⟩⟩⟩
  all_goals omega

omit [DecidableEq I] in
/-- The object of the `j`th of a term's terms that are done. -/
theorem OpenExpr.Ok.kid {p : Reader} {a : OpenExpr I} (h : a.Ok g K p) {ks : List Nat} {n : Nat} (hk : exprKids a.tag = some (n, ks)) {j k e : Nat} (h1 : ks[j]? = some k) (h2 : a.kids[j]? = some e) : ∃ c, a.fields[k]? = some c ∧ ExprOk g p K c e :=
  h.done j k e (by rw [hk]; exact h1) h2

omit [DecidableEq I] in
/-- A `let`'s flag, with the rest of its word or without. -/
theorem flag_byte {w : Nat} {b : Bytes} {x : Bool} (e : flag b = some x) : wholeWords (bytes 8 w ++ b) = wholeWords (bytes 8 w ++ [if x then 1 else 0]) := by
  unfold flag at e
  split at e
  · cases e
  · next y rest =>
    split at e
    · next k =>
      obtain ⟨le_, len, zeros⟩ := k
      cases e
      rw [info_is len zeros]
      have : y.toNat = 0 ∨ y.toNat = 1 := by omega
      rcases this with h | h
      · have : y = 0 := UInt8.toNat_inj.mp h
        subst this; rfl
      · have : y = 1 := UInt8.toNat_inj.mp h
        subst this; rfl
    · cases e

/-- A binder: a name, two terms, and a byte that says how it's written. -/
theorem binder {rounds : Nat} {s s' : Room K I} {id : I} {tag first : Nat} {fields : List (Child I)} {scalars : Bytes} {kids : List Nat} {made : Option (Expr × Nat)} {view : Nat → Nat → Nat → Nat → Expr} {word : Nat → Nat → Nat} (h : s.Good g)
    (node : g.node id = ok (.ctor tag fields scalars)) (hk : exprKids tag = some (fields.length, [1, 2])) (l : fields.length = 3) (whole : kids.length = 2) (len : (¬(tag = 6 ∨ tag = 7 ∨ tag = 8) ∧ scalars.length = 8) ∨ ((tag = 6 ∨ tag = 7 ∨ tag = 8) ∧ (scalars.length = 9 ∨ scalars.length = 16)))
    (name_ : ∃ c, fields[0]? = some c ∧ NameOk g s.reader K c first) (kid : ∀ {ks : List Nat} {n : Nat}, exprKids tag = some (n, ks) → ∀ {j k e : Nat}, ks[j]? = some k → kids[j]? = some e → ∃ c, fields[k]? = some c ∧ ExprOk g s.reader K c e)
    (refs : ∀ {n t b i : Nat}, (n < (s.table 0).length ∧ t < (s.table 4).length ∧ b < (s.table 4).length) → ∀ q ∈ (view n t b i).refers, q.2 < (s.table q.1).length)
    (is : ∀ (q : Reader) (r t b n : Nat) (x o1 o2 : Obj) (v w hv i : Nat), q 4 r = some (.expr (view n t b i)) → NameIs K q n x hv → ExprIs K q t o1 v → ExprIs K q b o2 w → ExprIs K q r (.ctor tag [x, o1, o2] (wholeWords (bytes 8 (word v w) ++ [UInt8.ofNat i]))) (word v w))
    (typed_ : ∀ n t b i : Nat, i < 4 → (RawRow.expr (view n t b i)).Typed) (e : viewOf g rounds ⟨id, tag, fields, scalars, first, kids⟩ s = some (ok (made, s')))
    (same : ∀ t b, kids = [t, b] → (viewOf g rounds ⟨id, tag, fields, scalars, first, kids⟩ : W K I (Option (Expr × Nat))) = (do
      let v ← besides 4 t
      let w ← besides 4 b
      match scalars.drop 8 with
      | info :: rest => pure (if info.toNat < 4 ∧ rest.all (· = 0) then some (view first t b info.toNat, word v w) else none)
      | [] => W.lift panics)) : s.Goes g s' ∧ ∀ x w, made = some (x, w) → ViewIs g K s' ⟨id, tag, fields, scalars, first, kids⟩ x w := by
  have len : scalars.length = 9 ∨ scalars.length = 16 := by
    rcases len with ⟨t, -⟩ | ⟨-, l⟩
    · exfalso; rcases exprKids_is hk with ⟨-, a, b⟩ | ⟨-, a, b⟩ | ⟨-, a, b⟩ | ⟨-, a, b⟩ | ⟨-, a, b⟩ | ⟨-, a, b⟩ | ⟨rfl, a, b⟩ | ⟨rfl, a, b⟩ | ⟨-, a, b⟩ | ⟨-, a, b⟩ | ⟨-, a, b⟩ | ⟨-, a, b⟩ <;> simp_all
    · exact l
  obtain ⟨c0, h0, o0, v0, i0, no_⟩ := name_
  obtain ⟨t', b', rfl⟩ := two_of whole
  rw [same t' b' rfl] at e
  match fields, l with
  | [n, t, b], _ =>
    cases h0
    obtain ⟨c1, h1, o1, v1, i1, e1⟩ := kid hk (j := 0) rfl rfl
    obtain ⟨c2, h2, o2, v2, i2, e2⟩ := kid hk (j := 1) rfl rfl
    cases h1; cases h2
    step v s1 k1 at e
    obtain ⟨rfl, rfl⟩ := besides_expr h k1 e1
    step w s2 k2 at e
    obtain ⟨rfl, rfl⟩ := besides_expr h k2 e2
    cases hd : scalars.drop 8 with
    | nil => have := congrArg List.length hd; rw [List.length_drop] at this; simp at this; omega
    | cons info rest =>
      simp only [hd] at e
      obtain ⟨rfl, rfl⟩ := W.pure_ok.mp e
      refine ⟨.refl h, fun x w' e => ?_⟩
      split at e
      · next k =>
        cases e
        have rl : rest.length = 0 ∨ rest.length = 7 := by have := congrArg List.length hd; rw [List.length_drop] at this; simp at this; omega
        refine ⟨typed_ _ _ _ _ k.1, refs ⟨no_.has, e1.has, e2.has⟩, fun q r le row d => ⟨_, ?_, is q r _ _ _ _ _ _ _ _ _ _ row (no_.mono le) (e1.mono le) (e2.mono le)⟩⟩
        have := Is.ctor (l := [o0, o1, o2]) node rfl (Each.cons.mpr ⟨i0, Each.cons.mpr ⟨i1, Each.cons.mpr ⟨i2, .nil⟩⟩⟩).2
        have d' : dataOf scalars = some (word v w) := d
        rw [scalars_are (by omega) d', hd, info_is rl k.2] at this
        rw [show UInt8.ofNat info.toNat = info by simp]
        exact this
      · cases e

/-- `Walk::view_of` of a term with terms in it. -/
theorem viewOf_node (typed : g.Typed) {rounds : Nat} {s s' : Room K I} {a : OpenExpr I} {made : Option (Expr × Nat)} (h : s.Good g) (ok_ : a.Ok g K s.reader) (whole : a.kids.length = (((exprKids a.tag).map Prod.snd).getD []).length) (is : a.tag = 5 ∨ a.tag = 6 ∨ a.tag = 7 ∨ a.tag = 8 ∨ a.tag = 10 ∨ a.tag = 11)
    (e : viewOf g rounds a s = some (ok (made, s'))) : s.Goes g s' ∧ ∀ x w, made = some (x, w) → ViewIs g K s' a x w := by
  have none_ : (pure none : W K I (Option (Expr × Nat))) s = some (ok (made, s')) → s.Goes g s' ∧ ∀ x w, made = some (x, w) → ViewIs g K s' a x w := fun e => by
    obtain ⟨rfl, rfl⟩ := W.pure_ok.mp e; exact ⟨.refl h, nofun⟩
  have kid := @ok_.kid
  obtain ⟨id, tag, fields, scalars, first, kids⟩ := a
  obtain ⟨node, like, name_, mdata_, -, -⟩ := ok_
  simp only at node like is name_ mdata_ whole kid
  obtain ⟨ks, hk, len⟩ := likeAnExpr_is like
  have ty := (typed _ _ node).2
  rw [hk] at whole
  simp only [Option.map_some, Option.getD_some] at whole
  rcases exprKids_is hk with ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, l, rfl⟩ | ⟨rfl, l, rfl⟩ | ⟨rfl, l, rfl⟩ | ⟨rfl, l, rfl⟩ | ⟨rfl, -⟩ | ⟨rfl, l, rfl⟩ | ⟨rfl, l, rfl⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · -- an application
    have len : scalars.length = 8 := by rcases len with ⟨-, l⟩ | ⟨t, -⟩; exact l; omega
    obtain ⟨c, d, rfl⟩ := two_of l
    obtain ⟨f, x, rfl⟩ := two_of whole
    obtain ⟨c', hc, o1, v1, i1, e1⟩ := kid hk (j := 0) rfl rfl
    obtain ⟨d', hd, o2, v2, i2, e2⟩ := kid hk (j := 1) rfl rfl
    cases hc; cases hd
    simp only [viewOf] at e
    step v s1 k1 at e
    obtain ⟨rfl, rfl⟩ := besides_expr h k1 e1
    step w s2 k2 at e
    obtain ⟨rfl, rfl⟩ := besides_expr h k2 e2
    obtain ⟨rfl, rfl⟩ := W.pure_ok.mp e
    refine ⟨.refl h, fun x w' e => ?_⟩
    cases e
    exact ⟨trivial, by simpa [Expr.refers] using ⟨e1.has, e2.has⟩, fun q r le row d => ⟨_, of_node node len d (Each.cons.mpr ⟨i1, Each.cons.mpr ⟨i2, .nil⟩⟩), .app row (e1.mono le) (e2.mono le)⟩⟩
  · exact binder (view := .lam) (word := K.lam) h node hk l whole len (name_ (.inl rfl)) (fun hk => kid hk) (fun ⟨a, b, c⟩ => by simpa [Expr.refers] using ⟨a, b, c⟩) (fun q r t b n x o1 o2 v w hv i row no_ e1 e2 => .lam row no_ e1 e2) (fun _ _ _ _ h => h) e (fun t b hb => by subst hb; rfl)
  · exact binder (view := .pi) (word := K.pi) h node hk l whole len (name_ (.inr (.inl rfl))) (fun hk => kid hk) (fun ⟨a, b, c⟩ => by simpa [Expr.refers] using ⟨a, b, c⟩) (fun q r t b n x o1 o2 v w hv i row no_ e1 e2 => .pi row no_ e1 e2) (fun _ _ _ _ h => h) e (fun t b hb => by subst hb; rfl)
  · -- a `let`
    have len : scalars.length = 9 ∨ scalars.length = 16 := by rcases len with ⟨t, -⟩ | ⟨-, l⟩; exact absurd (.inr (.inr rfl)) t; exact l
    obtain ⟨c0, h0, o0, v0, i0, no_⟩ := name_ (.inr (.inr (.inl rfl)))
    match fields, l, kids, whole with
    | [n, t, x, b], _, [t', x', b'], _ =>
      cases h0
      obtain ⟨c1, h1, o1, v1, i1, e1⟩ := kid hk (j := 0) rfl rfl
      obtain ⟨c2, h2, o2, v2, i2, e2⟩ := kid hk (j := 1) rfl rfl
      obtain ⟨c3, h3, o3, v3, i3, e3⟩ := kid hk (j := 2) rfl rfl
      cases h1; cases h2; cases h3
      simp only [viewOf] at e
      step u s1 k1 at e
      obtain ⟨rfl, rfl⟩ := besides_expr h k1 e1
      step v s2 k2 at e
      obtain ⟨rfl, rfl⟩ := besides_expr h k2 e2
      step w s3 k3 at e
      obtain ⟨rfl, rfl⟩ := besides_expr h k3 e3
      obtain ⟨rfl, rfl⟩ := W.pure_ok.mp e
      refine ⟨.refl h, fun x w' e => ?_⟩
      obtain ⟨nondep, hf, e⟩ := Option.map_eq_some_iff.mp e
      cases e
      refine ⟨trivial, by simpa [Expr.refers] using ⟨no_.has, e1.has, e2.has, e3.has⟩, fun q r le row d => ⟨_, ?_, .let_ row (no_.mono le) (e1.mono le) (e2.mono le) (e3.mono le)⟩⟩
      have := Is.ctor (l := [o0, o1, o2, o3]) node rfl (Each.cons.mpr ⟨i0, Each.cons.mpr ⟨i1, Each.cons.mpr ⟨i2, Each.cons.mpr ⟨i3, .nil⟩⟩⟩⟩).2
      have d' : dataOf scalars = some (K.let_ u v w nondep) := d
      rw [scalars_are (by omega) d', flag_byte hf] at this
      exact this
  · omega
  · -- metadata
    have len : scalars.length = 8 := by rcases len with ⟨-, l⟩ | ⟨t, -⟩; exact l; omega
    obtain ⟨c0, h0, o0, i0, md⟩ := mdata_ rfl
    obtain ⟨m, x, rfl⟩ := two_of l
    obtain ⟨x', rfl⟩ := List.length_eq_one_iff.mp whole
    cases h0
    obtain ⟨c1, h1, o1, v1, i1, e1⟩ := kid hk (j := 0) rfl rfl
    cases h1
    simp only [viewOf] at e
    step v s1 k1 at e
    obtain ⟨rfl, rfl⟩ := besides_expr h k1 e1
    obtain ⟨rfl, rfl⟩ := W.pure_ok.mp e
    have there : first < (s'.table 6).length := by cases md with | mk row _ => exact Room.has row
    exact ⟨.refl h, fun x w' e => by cases e; exact ⟨trivial, by simpa [Expr.refers] using ⟨there, e1.has⟩, fun q r le row d => ⟨_, of_node node len d (Each.cons.mpr ⟨i0, Each.cons.mpr ⟨i1, .nil⟩⟩), .mdata row (md.mono le) (e1.mono le)⟩⟩⟩
  · -- a projection
    have len : scalars.length = 8 := by rcases len with ⟨-, l⟩ | ⟨t, -⟩; exact l; omega
    obtain ⟨c0, h0, o0, v0, i0, no_⟩ := name_ (.inr (.inr (.inr rfl)))
    match fields, l, kids, whole with
    | [n, k, x], _, [x'], _ =>
      cases h0
      obtain ⟨c1, h1, o1, v1, i1, e1⟩ := kid hk (j := 0) rfl rfl
      cases h1
      simp only [viewOf] at e
      step j s1 e0 at e
      obtain ⟨k1, rfl⟩ := W.lift_ok.mp e0
      cases j with
      | none => exact none_ e
      | some j =>
        dsimp only at e
        step v s2 k2 at e
        obtain ⟨rfl, rfl⟩ := besides_expr h k2 e1
        step w s3 k3 at e
        obtain ⟨rfl, rfl⟩ := besides_name h k3 no_
        obtain ⟨rfl, rfl⟩ := W.pure_ok.mp e
        obtain ⟨ik, -⟩ := smallNat_is typed (ty _ (by simp [Node.children])) k1
        refine ⟨.refl h, fun x w' e => ?_⟩
        split at e
        · next lt => cases e; exact ⟨lt, by simpa [Expr.refers] using ⟨no_.has, e1.has⟩, fun q r le row d => ⟨_, of_node node len d (Each.cons.mpr ⟨i0, Each.cons.mpr ⟨ik, Each.cons.mpr ⟨i1, .nil⟩⟩⟩), .proj row (no_.mono le) (e1.mono le)⟩⟩
        · cases e

/-- `Walk::view_of` of a literal. -/
theorem viewOf_lit (typed : g.Typed) {rounds : Nat} {s s' : Room K I} {a : OpenExpr I} {made : Option (Expr × Nat)} (h : s.Good g) (ok_ : a.Ok g K s.reader) (is : a.tag = 9) (e : viewOf g rounds a s = some (ok (made, s'))) : s.Goes g s' ∧ ∀ x w, made = some (x, w) → ViewIs g K s' a x w := by
  have none_ : ∀ {t : Room K I}, s.Goes g t → (pure none : W K I (Option (Expr × Nat))) t = some (ok (made, s')) → s.Goes g s' ∧ ∀ x w, made = some (x, w) → ViewIs g K s' a x w := fun {t} gt e => by
    obtain ⟨rfl, rfl⟩ := W.pure_ok.mp e; exact ⟨gt, nofun⟩
  obtain ⟨id, tag, fields, scalars, first, kids⟩ := a
  obtain ⟨node, like, -, -, -, -⟩ := ok_
  simp only at node like is
  subst is
  obtain ⟨ks, hk, len'⟩ := likeAnExpr_is like
  have len : scalars.length = 8 := by rcases len' with ⟨-, l⟩ | ⟨t, -⟩; exact l; omega
  have l : fields.length = 1 := by rcases exprKids_is hk with ⟨a, b, c⟩ | ⟨a, b, c⟩ | ⟨a, b, c⟩ | ⟨a, b, c⟩ | ⟨a, b, c⟩ | ⟨a, b, c⟩ | ⟨a, b, c⟩ | ⟨a, b, c⟩ | ⟨a, b, c⟩ | ⟨a, b, c⟩ | ⟨a, b, c⟩ | ⟨a, b, c⟩ <;> omega
  obtain ⟨c, rfl⟩ := List.length_eq_one_iff.mp l
  simp only [viewOf] at e
  step x s1 e1 at e
  obtain ⟨k1, rfl⟩ := W.lift_ok.mp e1
  split at e
  · next n =>
    obtain ⟨i, rfl, node', -⟩ := ctor_is k1
    have tn := (typed _ _ node').2 n (by simp [Node.children])
    step m s2 e2 at e
    obtain ⟨k2, rfl⟩ := W.lift_ok.mp e2
    cases m with
    | none => exact none_ (.refl h) e
    | some m =>
      dsimp only at e
      step v s3 e3 at e
      obtain ⟨g3, k3, small, there⟩ := natValue_goes h e3
      have io : Is g (.obj i) (.ctor 0 [natObj m] []) := of_ctor k1 (Each.cons.mpr ⟨nat_is typed tn k2, .nil⟩)
      cases v with
      | small v =>
        cases k3
        obtain ⟨rfl, rfl⟩ := W.pure_ok.mp e
        exact ⟨g3, fun x w e => by cases e; exact ⟨small, by simp [Expr.refers], fun q r le row d => ⟨_, of_node node len d (Each.cons.mpr ⟨io, .nil⟩), .nat row small⟩⟩⟩
      | big v =>
        obtain ⟨rfl, rfl⟩ := W.pure_ok.mp e
        exact ⟨g3, fun x w e => by cases e; exact ⟨trivial, by simpa [Expr.refers, NatOf.refers] using there, fun q r le row d => ⟨_, of_node node len d (Each.cons.mpr ⟨io, .nil⟩), .bigNat row (k3.mono le)⟩⟩⟩
  · next t =>
    step b s2 e2 at e
    obtain ⟨k2, rfl⟩ := W.lift_ok.mp e2
    cases b with
    | none => exact none_ (.refl h) e
    | some b =>
      dsimp only at e
      step v s3 e3 at e
      obtain ⟨it, tb⟩ := text_is k2
      obtain ⟨g3, k3⟩ := text_goes h tb e3
      obtain ⟨rfl, rfl⟩ := W.pure_ok.mp e
      have io : Is g c (.ctor 1 [.str b] []) := of_ctor k1 (Each.cons.mpr ⟨it, .nil⟩)
      exact ⟨g3, fun x w e => by cases e; exact ⟨trivial, by simpa [Expr.refers] using Room.has k3, fun q r le row d => ⟨_, of_node node len d (Each.cons.mpr ⟨io, .nil⟩), .str row (le _ _ _ k3)⟩⟩⟩
  · exact none_ (.refl h) e

/-- **`Walk::expr_of`: the row of a term whose terms have theirs.** -/
theorem exprOf_goes (typed : g.Typed) {rounds : Nat} {s s' : Room K I} {a : OpenExpr I} {made : Option Nat} (h : s.Good g) (ok_ : a.Ok g K s.reader) (whole : a.kids.length = (((exprKids a.tag).map Prod.snd).getD []).length) (e : exprOf_ g rounds a s = some (ok (made, s'))) :
    s.Goes g s' ∧ ∀ r, made = some r → ExprOk g s'.reader K (.obj a.id) r := by
  unfold exprOf_ at e
  step v s1 e1 at e
  have k : s.Goes g s1 ∧ ∀ x w, v = some (x, w) → ViewIs g K s1 a x w := by
    obtain ⟨ks, hk, -⟩ := likeAnExpr_is ok_.like
    have tags : a.tag ≤ 4 ∨ a.tag = 9 ∨ (a.tag = 5 ∨ a.tag = 6 ∨ a.tag = 7 ∨ a.tag = 8 ∨ a.tag = 10 ∨ a.tag = 11) := by rcases exprKids_is hk with ⟨a, -⟩ | ⟨a, -⟩ | ⟨a, -⟩ | ⟨a, -⟩ | ⟨a, -⟩ | ⟨a, -⟩ | ⟨a, -⟩ | ⟨a, -⟩ | ⟨a, -⟩ | ⟨a, -⟩ | ⟨a, -⟩ | ⟨a, -⟩ <;> omega
    rcases tags with t | t | t
    · exact viewOf_leaf typed h ok_ t e1
    · exact viewOf_lit typed h ok_ t e1
    · exact viewOf_node typed h ok_ whole t e1
  obtain ⟨g1, k⟩ := k
  cases f : v.filter fun its => decide (dataOf a.scalars = some its.2) with
  | none => simp only [f] at e; obtain ⟨rfl, rfl⟩ := W.pure_ok.mp e; exact ⟨g1, nofun⟩
  | some x =>
    obtain ⟨x, w⟩ := x
    simp only [f] at e
    obtain ⟨rfl, d⟩ := Option.filter_eq_some_iff.mp f
    have d := of_decide_eq_true d
    obtain ⟨ty, there, is⟩ := k x w rfl
    obtain ⟨r, e2, rfl⟩ := W.map_ok.mp e
    obtain ⟨g2, k2⟩ := rowWith_goes (t := 4) g1.good (.inr (.inr rfl)) (fresh_row (t := 4) (x := .expr x) rfl ty (by decide) there) (fun q r l row => by obtain ⟨o, -, i⟩ := is q r l row d; exact .expr i) e2
    refine ⟨g1.trans g2, fun _ e => ?_⟩
    cases e
    obtain ⟨o, i, j⟩ := is _ _ g2.reader k2 d
    exact ⟨o, w, i, j⟩

/-! ## The loop -/

/-- What's asked for next is the term of the one that's open last; `top` is the object that was asked for. -/
def ExprStack (g : Graph I) (K : Beside) (p : Reader) (top : I) : I → List (OpenExpr I) → Prop
  | i, [] => i = top
  | i, a :: rest => a.Ok g K p ∧ (∃ k, (((exprKids a.tag).map Prod.snd).getD [])[a.kids.length]? = some k ∧ a.fields[k]? = some (.obj i)) ∧ ExprStack g K p top a.id rest

omit [DecidableEq I] in
theorem ExprStack.mono {p q : Reader} (le : p.Le q) {top i : I} {l : List (OpenExpr I)} (h : ExprStack g K p top i l) : ExprStack g K q top i l := by
  induction l generalizing i with
  | nil => exact h
  | cons a l ih => exact ⟨h.1.mono le, h.2.1, ih h.2.2⟩

/-- Where the loop in `Walk::expr` is. (Where a term is none the ones around it are none.) -/
def ExprAt (g : Graph I) (K : Beside) (p : Reader) (top : I) : Where I → List (OpenExpr I) → Prop
  | .look i, l => ExprStack g K p top i l
  | .opened, a :: rest => a.Ok g K p ∧ ExprStack g K p top a.id rest
  | .opened, [] => False
  | .up (some e), l => ∃ i, ExprOk g p K (.obj i) e ∧ ExprStack g K p top i l
  | .up none, l => ∀ a ∈ l, a.Ok g K p

omit [DecidableEq I] in
theorem ExprStack.all {p : Reader} {top i : I} {l : List (OpenExpr I)} (h : ExprStack g K p top i l) : ∀ a ∈ l, a.Ok g K p := by
  induction l generalizing i with
  | nil => simp
  | cons a l ih => intro b hb; rcases List.mem_cons.mp hb with rfl | hb; exact h.1; exact ih h.2.2 b hb

theorem exprLoop_goes (typed : g.Typed) {most rounds : Nat} {s s' : Room K I} {top : I} {now : Where I} {open_ : List (OpenExpr I)} {made : Option Nat} (h : s.Good g) (at_ : ExprAt g K s.reader top now open_) (e : exprLoop g most rounds now open_ s = some (ok (made, s'))) :
    s.Goes g s' ∧ ∀ r, made = some r → ExprOk g s'.reader K (.obj top) r := by
  induction rounds generalizing s now open_ with
  | zero => exact absurd e W.stuck_ok
  | succ rounds ih =>
    cases now with
    | look i =>
      unfold exprLoop at e
      step t s1 e1 at e
      obtain ⟨rfl, rfl⟩ := W.get_ok.mp e1
      have st : ExprStack g K s1.reader top i open_ := at_
      cases k : (if g.heldOnce i then none else s1.exprs i) with
      | some x =>
        simp only [k] at e
        have : s1.exprs i = some x := by split at k; cases k; exact k
        exact ih h (now := .up (some x)) (open_ := open_) ⟨i, h.exprs i x this, st⟩ e
      | none =>
        simp only [k] at e
        split at e
        · exact ih h (now := .up none) (open_ := open_) st.all e
        · step its s2 e2 at e
          obtain ⟨g2, k2⟩ := openExpr_goes typed h e2
          cases its with
          | none =>
            dsimp only at e
            step u s3 e3 at e
            have := W.change_ok.mp e3
            subst this
            have g3 := note_none (i := i) g2.good
            obtain ⟨g4, k4⟩ := ih g3.good (now := .up none) (open_ := open_) (st.mono (g2.trans g3).reader).all e
            exact ⟨(g2.trans g3).trans g4, k4⟩
          | some a =>
            obtain ⟨own, rfl, -⟩ := k2 _ rfl
            obtain ⟨g4, k4⟩ := ih g2.good (now := .opened) (open_ := a :: open_) ⟨own, st.mono g2.reader⟩ e
            exact ⟨g2.trans g4, k4⟩
    | up made' =>
      cases open_ with
      | nil =>
        cases made' with
        | none => unfold exprLoop at e; obtain ⟨rfl, rfl⟩ := W.pure_ok.mp e; exact ⟨.refl h, nofun⟩
        | some r =>
          unfold exprLoop at e; obtain ⟨rfl, rfl⟩ := W.pure_ok.mp e
          obtain ⟨i, h1, h2⟩ := at_
          cases h2
          exact ⟨.refl h, fun _ e => by cases e; exact h1⟩
      | cons a rest =>
        cases made' with
        | none =>
          unfold exprLoop at e
          step u s3 e3 at e
          have := W.change_ok.mp e3
          subst this
          have g3 := note_none (i := a.id) h
          obtain ⟨g4, k4⟩ := ih g3.good (now := .up none) (open_ := rest) (fun b hb => (at_ b (List.mem_cons_of_mem _ hb)).mono g3.reader) e
          exact ⟨g3.trans g4, k4⟩
        | some r =>
          unfold exprLoop at e
          obtain ⟨i, h1, h2, ⟨k, hk, hf⟩, h4⟩ := at_
          refine ih h (now := .opened) (open_ := { a with kids := a.kids ++ [r] } :: rest) ⟨⟨h2.node, h2.like, h2.name, h2.mdata, fun j k' x hj hx => ?_, ?_⟩, h4⟩ e
          · rcases getElem?_snoc.mp hx with hx | ⟨rfl, rfl⟩
            · exact h2.done j k' x hj hx
            · rw [hk] at hj; cases hj; exact ⟨_, hf, h1⟩
          · have := (List.getElem?_eq_some_iff.mp hk).1
            simp only [List.length_append, List.length_singleton]; exact this
    | opened =>
      cases open_ with
      | nil => exact at_.elim
      | cons a rest =>
        unfold exprLoop at e
        obtain ⟨own, st⟩ := at_
        cases hk : (((exprKids a.tag).map Prod.snd).getD [])[a.kids.length]? with
        | some k =>
          simp only [hk] at e
          cases hf : a.fields[k]? with
          | none => simp only [hf] at e; cases (W.lift_ok.mp e).1
          | some c => cases c with
            | obj i => simp only [hf] at e; exact ih h (now := .look i) (open_ := a :: rest) ⟨own, ⟨k, hk, hf⟩, st⟩ e
            | scalar _ => simp only [hf] at e; exact ih h (now := .up none) (open_ := a :: rest) (fun b hb => by rcases List.mem_cons.mp hb with rfl | hb; exact own; exact st.all b hb) e
        | none =>
          simp only [hk] at e
          have whole : a.kids.length = (((exprKids a.tag).map Prod.snd).getD []).length := Nat.le_antisymm own.few (List.getElem?_eq_none_iff.mp hk)
          step r s1 e1 at e
          obtain ⟨g1, k1⟩ := exprOf_goes typed h own whole e1
          step u s2 e2 at e
          have g2 : s1.Goes g s2 := by
            cases r with
            | none => have := W.change_ok.mp e2; subst this; exact note_none g1.good
            | some r =>
              dsimp only at e2
              split at e2
              · have := W.change_ok.mp e2; subst this; exact note_expr g1.good (k1 _ rfl)
              · obtain ⟨-, rfl⟩ := W.pure_ok.mp e2; exact .refl g1.good
          have g_ := g1.trans g2
          have next : ExprAt g K s2.reader top (.up r) rest := by
            cases r with
            | none => exact fun b hb => (st.all b hb).mono g_.reader
            | some r => exact ⟨a.id, (k1 _ rfl).mono g2.reader, st.mono g_.reader⟩
          obtain ⟨g3, k3⟩ := ih g2.good next e
          exact ⟨g_.trans g3, k3⟩

/-- **`Walk::expr`: the object of the row that it says is the one that was asked for.** -/
theorem expr_goes (typed : g.Typed) {rounds : Nat} {s s' : Room K I} {c : Child I} {made : Option Nat} (h : s.Good g) (e : expr g rounds c s = some (ok (made, s'))) : s.Goes g s' ∧ ∀ r, made = some r → ExprOk g s'.reader K c r := by
  unfold expr at e
  cases c with
  | scalar n => obtain ⟨rfl, rfl⟩ := W.pure_ok.mp e; exact ⟨.refl h, nofun⟩
  | obj i =>
    dsimp only at e
    step t s1 e1 at e
    obtain ⟨rfl, rfl⟩ := W.get_ok.mp e1
    cases k : s1.exprs i with
    | some r => simp only [k] at e; obtain ⟨rfl, rfl⟩ := W.pure_ok.mp e; exact ⟨.refl h, fun _ e => by cases e; exact h.exprs i r k⟩
    | none => simp only [k] at e; exact exprLoop_goes typed h (now := .look i) (open_ := []) rfl e

end

end RowsOfAFile
