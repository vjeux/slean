import RowsOfAFile.Constants

/-!
# A constant's object, taken apart

`constantIn_is`: whatever `constant_in` says of an object, the object is the one that's made of that.
-/

namespace RowsOfAFile

open Out

section
variable {N E C N' E' C' : Type} {R : N → N' → Prop} {Q : E → E' → Prop} {S : C → C' → Prop} {T V : E → E' → Prop}

theorem Info_.Each.give {i : Info_ N E C} {o : Info_ N' E' C'} (h : i.Each R Q S T o) {e : E} {x : E'} (v : V e x) : (i.giving (some e)).Each R Q S V (o.giving (some x)) := by
  cases h with
  | axiom_ h => exact .axiom_ h
  | defn h _ hl => exact .defn h v hl
  | thm h _ hl => exact .thm h v hl
  | opaque_ h _ hl => exact .opaque_ h v hl
  | quot h => exact .quot h
  | induct h ha hb hl hm hc => exact .induct h ha hb hl hm hc
  | ctor h hi ha hb hc => exact .ctor h hi ha hb hc
  | rec_ h hl ha hb hc hd hr => exact .rec_ h hl ha hb hc hd hr
theorem Info_.Each.without {i : Info_ N E C} {o : Info_ N' E' C'} (h : i.Each R Q S T o) (none_ : i.value? = none) : i.Each R Q S V o := by
  cases h with
  | axiom_ h => exact .axiom_ h
  | defn => cases none_
  | thm => cases none_
  | opaque_ => cases none_
  | quot h => exact .quot h
  | induct h ha hb hl hm hc => exact .induct h ha hb hl hm hc
  | ctor h hi ha hb hc => exact .ctor h hi ha hb hc
  | rec_ h hl ha hb hc hd hr => exact .rec_ h hl ha hb hc hd hr
theorem Info_.giving_own {i : Info_ N E C} {e : E} (h : i.value? = some e) : i.giving (some e) = i := by
  cases i <;> simp only [Info_.value?, Option.some.injEq, reduceCtorEq] at h <;> subst h <;> rfl
end

section
variable {K : Beside} {I : Type} [DecidableEq I] {g : Graph I}

theorem orNo_ok {α : Type} {x : Option α} {a : α} : orNo x = ok a ↔ x = some a := by
  cases x <;> simp [orNo]

/-! ## Flags -/

theorem hasFlags_is {n : Nat} {b : Bytes} (h : hasFlags n b = true) : b.take n ++ List.replicate (b.length - n) 0 = b ∧ n ≤ b.length ∧ wholeWords b = wholeWords (b.take n) := by
  unfold hasFlags at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨lo, hi⟩, zeros⟩ := h
  have rest : b.drop n = List.replicate (b.length - n) 0 := List.eq_replicate_iff.mpr ⟨by simp, fun z hz => by simpa using List.all_eq_true.mp zeros z hz⟩
  have whole : b.take n ++ List.replicate (b.length - n) 0 = b := by rw [← rest]; exact List.take_append_drop n b
  refine ⟨whole, lo, ?_⟩
  have len : (b.take n).length = n := by rw [List.length_take]; omega
  unfold wholeWords
  rw [len]
  conv => lhs; rw [← whole]
  rw [List.append_assoc, List.replicate_append_replicate]
  congr 2
  simp only [List.length_append, List.length_replicate, len]
  omega

theorem byteIn_is {b : Bytes} {i n : Nat} (e : byteIn b i = ok n) : ∃ x, b[i]? = some x ∧ n = x.toNat := by
  unfold byteIn at e
  obtain ⟨x, e1, e⟩ := then_ok.mp e
  cases e
  exact ⟨x, orNo_ok.mp e1, rfl⟩
theorem flagIn_is {b : Bytes} {i : Nat} {x : Bool} (e : flagIn b i = ok x) : b[i]? = some (bit x) := by
  unfold flagIn at e
  obtain ⟨n, e1, e⟩ := then_ok.mp e
  obtain ⟨y, h, rfl⟩ := byteIn_is e1
  rw [h]
  split at e
  · next z => cases e; congr 1; exact UInt8.toNat_inj.mp z
  · split at e
    · next z => cases e; congr 1; exact UInt8.toNat_inj.mp z
    · cases e

theorem take_one {b : Bytes} {x : UInt8} (h : b[0]? = some x) : b.take 1 = [x] := by
  cases b with
  | nil => cases h
  | cons y b => simp at h; subst h; rfl
theorem take_two {b : Bytes} {x y : UInt8} (h : b[0]? = some x) (h' : b[1]? = some y) : b.take 2 = [x, y] := by
  match b, h, h' with
  | x' :: y' :: b, h, h' => simp at h h'; subst h; subst h'; rfl
theorem take_three {b : Bytes} {x y z : UInt8} (h : b[0]? = some x) (h' : b[1]? = some y) (h'' : b[2]? = some z) : b.take 3 = [x, y, z] := by
  match b, h, h', h'' with
  | x' :: y' :: z' :: b, h, h', h'' => simp at h h' h''; subst h; subst h'; subst h''; rfl

/-! ## Objects with such flags -/

omit [DecidableEq I] in
theorem ctorIn_is {c : Child I} {n f tag : Nat} {fields : List (Child I)} {b : Bytes} (e : ctorIn g c n f = ok (tag, fields, b)) : ctor g c n = ok (some (tag, fields, b)) ∧ hasFlags f b = true := by
  unfold ctorIn at e
  obtain ⟨y, e1, e⟩ := then_ok.mp e
  obtain ⟨x, e2, e⟩ := then_ok.mp e
  split at e
  · next h => cases e; rw [e1, orNo_ok.mp e2]; exact ⟨rfl, h⟩
  · cases e
omit [DecidableEq I] in
theorem oneIn_is {c : Child I} {n f : Nat} {fields : List (Child I)} {b : Bytes} (e : oneIn g c n f = ok (fields, b)) : ctor g c n = ok (some (0, fields, b)) ∧ hasFlags f b = true := by
  unfold oneIn at e
  obtain ⟨⟨tag, x⟩, e1, e⟩ := then_ok.mp e
  split at e
  · next h => cases e; cases h; exact ctorIn_is e1
  · cases e
omit [DecidableEq I] in
/-- The object of one, by the objects of its fields. -/
theorem of_one {c : Child I} {n f tag : Nat} {fields : List (Child I)} {b b' : Bytes} (e : ctor g c n = ok (some (tag, fields, b))) (h : hasFlags f b = true) (its : b.take f = b') {l : List Obj} (each : Each (Is g) fields l) : Is g c (.ctor tag l (wholeWords b')) := by
  have := of_ctor e each
  rwa [(hasFlags_is h).2.2, its] at this
omit [DecidableEq I] in
theorem of_none {c : Child I} {n tag : Nat} {fields : List (Child I)} {b : Bytes} (e : ctor g c n = ok (some (tag, fields, b))) (h : hasFlags 0 b = true) {l : List Obj} (each : Each (Is g) fields l) : Is g c (.ctor tag l []) :=
  of_one e h (b' := []) (by simp) each
omit [DecidableEq I] in
theorem fields_typed (typed : g.Typed) {c : Child I} {n tag : Nat} {fields : List (Child I)} {b : Bytes} (e : ctor g c n = ok (some (tag, fields, b))) : ∀ x ∈ fields, x.Typed := by
  obtain ⟨i, rfl, node, -⟩ := ctor_is e
  exact fun x hx => (typed _ _ node).2 x hx

/-! ## The parts -/

theorem listIn_is {rounds : Nat} {c : Child I} {s s' : Room K I} {l : List (Child I)} (e : listIn g rounds c s = some (ok (l, s'))) : s' = s ∧ (g.Typed → ∀ x ∈ l, x.Typed) ∧ ∀ os, Each (Is g) l os → Is g c (listObj os) := by
  unfold listIn at e
  step x s1 e1 at e
  obtain ⟨h, rfl⟩ := W.lift_ok.mp e
  have := orNo_ok.mp h
  subst this
  obtain ⟨rfl, -, more, h, ty, is⟩ := list_is e1
  rw [List.nil_append] at h; subst h
  exact ⟨rfl, fun t x hx => ty x hx t, is⟩

theorem hintsIn_is {c : Child I} {h : Hints} (e : hintsIn g c = ok h) : Is g c (hintsObj h) ∧ h.Small := by
  unfold hintsIn at e
  split at e
  · next z => cases e; subst z; exact ⟨.scalar 0, trivial⟩
  · split at e
    · next z => cases e; subst z; exact ⟨.scalar 1, trivial⟩
    · obtain ⟨⟨tag, fields, b⟩, e1, e⟩ := then_ok.mp e
      split at e
      · next t =>
        cases e; cases t
        obtain ⟨k, f⟩ := ctorIn_is e1
        obtain ⟨-, -, -, len⟩ := ctor_is k
        have : fields = [] := List.length_eq_zero_iff.mp len
        subst this
        have l4 : (b.take 4).length = 4 := by have := (hasFlags_is f).2.1; rw [List.length_take]; omega
        exact ⟨of_one k f (bytes_le l4).symm .nil, by have := le_lt (b.take 4); rw [l4] at this; exact this⟩
      · cases e

omit [DecidableEq I] in
theorem ruleIn_is (typed : g.Typed) {c : Child I} {r : Rule (Child I) (Child I) (Child I)} (e : ruleIn g c = ok r) : r.fields.Typed ∧ ∀ o : Rule Obj Obj Nat, Rule.Each (Is g) (Is g) (fun c n => Is g c (natObj n)) r o → Is g c (ruleObj o) := by
  unfold ruleIn at e
  obtain ⟨⟨fields, b⟩, e1, e⟩ := then_ok.mp e
  obtain ⟨k, f⟩ := oneIn_is e1
  dsimp only at e
  split at e
  · next n x y =>
    cases e
    exact ⟨fields_typed typed k _ (by simp), fun o h => of_none k f (Each.cons.mpr ⟨h.ctor, Each.cons.mpr ⟨h.fields, Each.cons.mpr ⟨h.rhs, .nil⟩⟩⟩)⟩
  · cases e

theorem valIn_is {rounds : Nat} {c : Child I} {s s' : Room K I} {v : Val (Child I) (Child I)} (e : valIn g rounds c s = some (ok (v, s'))) : s' = s ∧ ∀ w : Val Obj Obj, Val.Each (Is g) (Is g) v w → Is g c (valObj w) := by
  unfold valIn at e
  step x s1 e0 at e
  obtain ⟨e1, rfl⟩ := W.lift_ok.mp e0
  obtain ⟨fields, b⟩ := x
  obtain ⟨k, f⟩ := oneIn_is e1
  dsimp only at e
  split at e
  · next n ps t =>
    step l s2 e2 at e
    obtain ⟨rfl, -, is⟩ := listIn_is e2
    obtain ⟨rfl, rfl⟩ := W.pure_ok.mp e
    exact ⟨rfl, fun w h => of_none k f (Each.cons.mpr ⟨h.name, Each.cons.mpr ⟨is _ h.params, Each.cons.mpr ⟨h.type, .nil⟩⟩⟩)⟩
  · cases (W.lift_ok.mp e).1


/-! ## The whole of it -/

omit [DecidableEq I] in
/-- One after the other: what's so of each is so of all, and nothing changes. -/
theorem all_same {α β : Type} {f : α → W K I β} {R : α → β → Prop} {l : List α} {s s' : Room K I} {bs : List β} (one : ∀ a ∈ l, ∀ (s s' : Room K I) (b : β), f a s = some (ok (b, s')) → s' = s ∧ R a b) (e : W.all f l s = some (ok (bs, s'))) : s' = s ∧ Each R l bs := by
  induction l generalizing s s' bs with
  | nil => obtain ⟨rfl, rfl⟩ := W.pure_ok.mp e; exact ⟨rfl, .nil⟩
  | cons a l ih =>
    unfold W.all at e
    step b s1 e1 at e
    obtain ⟨rfl, k1⟩ := one a (by simp) _ _ _ e1
    step cs s2 e2 at e
    obtain ⟨rfl, k2⟩ := ih (fun a ha => one a (List.mem_cons_of_mem _ ha)) e2
    obtain ⟨rfl, rfl⟩ := W.pure_ok.mp e
    exact ⟨rfl, Each.cons.mpr ⟨k1, k2⟩⟩

/-- A number's object. -/
def CountIs (g : Graph I) (c : Child I) (n : Nat) : Prop := Is g c (natObj n)

omit [DecidableEq I] in
theorem rules_are {cs : List (Child I)} {rs : List (Rule (Child I) (Child I) (Child I))} {os : List (Rule Obj Obj Nat)} (h : Each (fun c r => ∀ o, Rule.Each (Is g) (Is g) (CountIs g) r o → Is g c (ruleObj o)) cs rs) (h' : Each (Rule.Each (Is g) (Is g) (CountIs g)) rs os) :
    Each (Is g) cs (os.map ruleObj) := by
  have := h.trans h' (S := fun c o => Is g c (ruleObj o)) fun c r o k k' => k o k'
  refine ⟨by rw [List.length_map]; exact this.1, fun k c o hc ho => ?_⟩
  rw [List.getElem?_map] at ho
  obtain ⟨r, hr, rfl⟩ := Option.map_eq_some_iff.mp ho
  exact this.2 k c r hc hr

/-- **`constant_in`: the object is the one that's made of what it says,** whatever the objects of its parts are; and nothing is written down for that. -/
theorem constantIn_is (typed : g.Typed) {rounds : Nat} {c : Child I} {s s' : Room K I} {i : Info_ (Child I) (Child I) (Child I)} (e : constantIn g rounds c s = some (ok (i, s'))) :
    s' = s ∧ i.Small ∧ (∀ c ∈ i.counts, c.Typed) ∧ ∀ o : Info_ Obj Obj Nat, i.Each (Is g) (Is g) (CountIs g) (Is g) o → Is g c (infoObj o) := by
  unfold constantIn at e
  step x s1 e0 at e
  obtain ⟨e1, rfl⟩ := W.lift_ok.mp e0
  obtain ⟨tag, fields, b⟩ := x
  obtain ⟨k0, f0⟩ := ctorIn_is e1
  step shape s2 l2 at e
  obtain ⟨m2, rfl⟩ := W.lift_ok.mp l2
  clear l2 e0 e1
  have e2 := orNo_ok.mp m2
  clear m2
  step y s3 l3 at e
  obtain ⟨e3, rfl⟩ := W.lift_ok.mp l3
  clear l3
  obtain ⟨of, a⟩ := y
  obtain ⟨n, m⟩ := shape
  dsimp only at e e2 e3
  obtain ⟨k, f⟩ := oneIn_is e3
  clear e3
  have word := fields_typed typed k
  -- the one field of a `ConstantInfo`
  have outer : ∀ o, Is g (fields.headD (.scalar 0)) o → Is g c (.ctor tag [o] []) := fun o h => by
    obtain ⟨-, -, -, len⟩ := ctor_is k0
    match fields, len with
    | [x], _ => exact of_none k0 f0 (Each.cons.mpr ⟨h, .nil⟩)
  split at e
  · next v =>
    cases e2
    step w s4 e4 at e
    obtain ⟨rfl, vo⟩ := valIn_is e4
    step u s5 l5 at e
    obtain ⟨e5, rfl⟩ := W.lift_ok.mp l5
    obtain ⟨rfl, rfl⟩ := W.pure_ok.mp e
    refine ⟨rfl, trivial, nofun, fun o h => ?_⟩
    cases h with
    | axiom_ h => exact outer _ (of_one k f (take_one (flagIn_is e5)) (Each.cons.mpr ⟨vo _ h, .nil⟩))
  · next v x h all =>
    cases e2
    step w s4 e4 at e
    obtain ⟨rfl, vo⟩ := valIn_is e4
    step hs s5 l5 at e
    obtain ⟨e5, rfl⟩ := W.lift_ok.mp l5
    obtain ⟨ho, small⟩ := hintsIn_is e5
    step sf s6 l6 at e
    obtain ⟨e6, rfl⟩ := W.lift_ok.mp l6
    obtain ⟨sb, hb, rfl⟩ := byteIn_is e6
    step l s7 e7 at e
    obtain ⟨rfl, -, lo⟩ := listIn_is e7
    split at e
    · next lt =>
      obtain ⟨rfl, rfl⟩ := W.pure_ok.mp e
      refine ⟨rfl, ⟨small, lt⟩, nofun, fun o h => ?_⟩
      cases h with
      | defn h he hl => exact outer _ (of_one k f (by rw [take_one hb, UInt8.ofNat_toNat]) (Each.cons.mpr ⟨vo _ h, Each.cons.mpr ⟨he, Each.cons.mpr ⟨ho, Each.cons.mpr ⟨lo _ hl, .nil⟩⟩⟩⟩))
    · cases (W.lift_ok.mp e).1
  · next v x all =>
    cases e2
    step w s4 e4 at e
    obtain ⟨rfl, vo⟩ := valIn_is e4
    step l s5 e5 at e
    obtain ⟨rfl, -, lo⟩ := listIn_is e5
    obtain ⟨rfl, rfl⟩ := W.pure_ok.mp e
    refine ⟨rfl, trivial, nofun, fun o h => ?_⟩
    cases h with
    | thm h he hl => exact outer _ (of_none k f (Each.cons.mpr ⟨vo _ h, Each.cons.mpr ⟨he, Each.cons.mpr ⟨lo _ hl, .nil⟩⟩⟩))
  · next v x all =>
    cases e2
    step w s4 e4 at e
    obtain ⟨rfl, vo⟩ := valIn_is e4
    step u s5 l5 at e
    obtain ⟨e5, rfl⟩ := W.lift_ok.mp l5
    step l s6 e6 at e
    obtain ⟨rfl, -, lo⟩ := listIn_is e6
    obtain ⟨rfl, rfl⟩ := W.pure_ok.mp e
    refine ⟨rfl, trivial, nofun, fun o h => ?_⟩
    cases h with
    | opaque_ h he hl => exact outer _ (of_one k f (take_one (flagIn_is e5)) (Each.cons.mpr ⟨vo _ h, Each.cons.mpr ⟨he, Each.cons.mpr ⟨lo _ hl, .nil⟩⟩⟩))
  · next v =>
    cases e2
    step w s4 e4 at e
    obtain ⟨rfl, vo⟩ := valIn_is e4
    step q s5 l5 at e
    obtain ⟨e5, rfl⟩ := W.lift_ok.mp l5
    obtain ⟨sb, hb, rfl⟩ := byteIn_is e5
    split at e
    · next lt =>
      obtain ⟨rfl, rfl⟩ := W.pure_ok.mp e
      refine ⟨rfl, lt, nofun, fun o h => ?_⟩
      cases h with
      | quot h => exact outer _ (of_one k f (by rw [take_one hb, UInt8.ofNat_toNat]) (Each.cons.mpr ⟨vo _ h, .nil⟩))
    · cases (W.lift_ok.mp e).1
  · next v np ni all cs nn =>
    cases e2
    step w s4 e4 at e
    obtain ⟨rfl, vo⟩ := valIn_is e4
    step l s5 e5 at e
    obtain ⟨rfl, -, lo⟩ := listIn_is e5
    step l' s6 e6 at e
    obtain ⟨rfl, -, lo'⟩ := listIn_is e6
    step x s7 l7 at e
    obtain ⟨e7, rfl⟩ := W.lift_ok.mp l7
    step y s8 l8 at e
    obtain ⟨e8, rfl⟩ := W.lift_ok.mp l8
    step z s9 l9 at e
    obtain ⟨e9, rfl⟩ := W.lift_ok.mp l9
    obtain ⟨rfl, rfl⟩ := W.pure_ok.mp e
    refine ⟨rfl, trivial, fun c hc => word c (by simp only [Info_.counts, List.mem_cons, List.not_mem_nil, or_false] at hc; rcases hc with rfl | rfl | rfl <;> simp), fun o h => ?_⟩
    cases h with
    | induct h ha hb hl hm hc =>
      exact outer _ (of_one k f (take_three (flagIn_is e7) (flagIn_is e8) (flagIn_is e9))
        (Each.cons.mpr ⟨vo _ h, Each.cons.mpr ⟨ha, Each.cons.mpr ⟨hb, Each.cons.mpr ⟨lo _ hl, Each.cons.mpr ⟨lo' _ hm, Each.cons.mpr ⟨hc, .nil⟩⟩⟩⟩⟩⟩))
  · next v i ci np nf =>
    cases e2
    step w s4 e4 at e
    obtain ⟨rfl, vo⟩ := valIn_is e4
    step u s5 l5 at e
    obtain ⟨e5, rfl⟩ := W.lift_ok.mp l5
    obtain ⟨rfl, rfl⟩ := W.pure_ok.mp e
    refine ⟨rfl, trivial, fun c hc => word c (by simp only [Info_.counts, List.mem_cons, List.not_mem_nil, or_false] at hc; rcases hc with rfl | rfl | rfl <;> simp), fun o h => ?_⟩
    cases h with
    | ctor h hi ha hb hc =>
      exact outer _ (of_one k f (take_one (flagIn_is e5)) (Each.cons.mpr ⟨vo _ h, Each.cons.mpr ⟨hi, Each.cons.mpr ⟨ha, Each.cons.mpr ⟨hb, Each.cons.mpr ⟨hc, .nil⟩⟩⟩⟩⟩))
  · next v all np ni nmo nmi rules =>
    cases e2
    step w s4 e4 at e
    obtain ⟨rfl, vo⟩ := valIn_is e4
    step rs s5 e5 at e
    obtain ⟨rfl, -, ro⟩ := listIn_is e5
    step l s6 e6 at e
    obtain ⟨rfl, -, lo⟩ := listIn_is e6
    step rs' s7 e7 at e
    obtain ⟨rfl, ru⟩ := all_same (R := fun c r => r.fields.Typed ∧ ∀ o, Rule.Each (Is g) (Is g) (CountIs g) r o → Is g c (ruleObj o)) (fun a _ s s' b e' => by
      obtain ⟨e'', rfl⟩ := W.lift_ok.mp e'; exact ⟨rfl, ruleIn_is typed e''⟩) e7
    step x s8 l8 at e
    obtain ⟨e8, rfl⟩ := W.lift_ok.mp l8
    step y s9 l9 at e
    obtain ⟨e9, rfl⟩ := W.lift_ok.mp l9
    obtain ⟨rfl, rfl⟩ := W.pure_ok.mp e
    refine ⟨rfl, trivial, fun c hc => ?_, fun o h => ?_⟩
    · simp only [Info_.counts, List.mem_cons, List.mem_map] at hc
      rcases hc with rfl | rfl | rfl | rfl | ⟨r, hr, rfl⟩
      · exact word _ (by simp)
      · exact word _ (by simp)
      · exact word _ (by simp)
      · exact word _ (by simp)
      · obtain ⟨j, hj⟩ := List.getElem?_of_mem hr
        have lt := (List.getElem?_eq_some_iff.mp hj).1
        rw [ru.1] at lt
        exact (ru.2 j _ _ (List.getElem?_eq_getElem lt) hj).1
    cases h with
    | rec_ h hl ha hb hc hd hr =>
      exact outer _ (of_one k f (take_two (flagIn_is e8) (flagIn_is e9))
        (Each.cons.mpr ⟨vo _ h, Each.cons.mpr ⟨lo _ hl, Each.cons.mpr ⟨ha, Each.cons.mpr ⟨hb, Each.cons.mpr ⟨hc, Each.cons.mpr ⟨hd, Each.cons.mpr ⟨ro _ (rules_are (ru.mono fun _ _ x => x.2) hr), .nil⟩⟩⟩⟩⟩⟩⟩))
  · cases (W.lift_ok.mp e).1

end

end RowsOfAFile
