import RowsOfAFile.ConstantsRead

/-!
# A constant's row

`constant_goes`: the row that `Own::constant` makes says the constant (`const_info`), and its object is the one that was asked for, once its value's row is in its place.
-/

namespace RowsOfAFile

open Out

section
variable {K : Beside} {I : Type} [DecidableEq I] {g : Graph I}

/-! ## Its parts' rows (`ConstantInfo::map`) -/

omit [DecidableEq I] in
/-- One after the other: what's so of each step and stays so is so of all. -/
theorem all_goes {α β : Type} {f : α → W K I β} {R : Reader → α → β → Prop} (mono : ∀ {p q : Reader}, p.Le q → ∀ {a b}, R p a b → R q a b) {l : List α}
    (one : ∀ a ∈ l, ∀ (s s' : Room K I) (b : β), s.Good g → f a s = some (ok (b, s')) → s.Goes g s' ∧ R s'.reader a b) {s s' : Room K I} (h : s.Good g) {bs : List β} (e : W.all f l s = some (ok (bs, s'))) :
    s.Goes g s' ∧ Each (R s'.reader) l bs := by
  induction l generalizing s s' bs with
  | nil => obtain ⟨rfl, rfl⟩ := W.pure_ok.mp e; exact ⟨.refl h, .nil⟩
  | cons a l ih =>
    unfold W.all at e
    step b s1 e1 at e
    obtain ⟨g1, k1⟩ := one a (by simp) _ _ _ h e1
    step cs s2 e2 at e
    obtain ⟨g2, k2⟩ := ih (fun a ha => one a (List.mem_cons_of_mem _ ha)) g1.good e2
    obtain ⟨rfl, rfl⟩ := W.pure_ok.mp e
    exact ⟨g1.trans g2, Each.cons.mpr ⟨mono g2.reader k1, k2⟩⟩

theorem nameNo_goes (typed : g.Typed) {rounds : Nat} {s s' : Room K I} {c : Child I} {r : Nat} (h : s.Good g) (e : nameNo g rounds c s = some (ok (r, s'))) : s.Goes g s' ∧ NameOk g s'.reader K c r := by
  unfold nameNo at e
  step x s1 e1 at e
  obtain ⟨g1, k1⟩ := name_goes typed h e1
  obtain ⟨e2, rfl⟩ := W.lift_ok.mp e
  exact ⟨g1, k1 _ (orNo_ok.mp e2)⟩
theorem exprNo_goes (typed : g.Typed) {rounds : Nat} {s s' : Room K I} {c : Child I} {r : Nat} (h : s.Good g) (e : exprNo g rounds c s = some (ok (r, s'))) : s.Goes g s' ∧ ExprOk g s'.reader K c r := by
  unfold exprNo at e
  step x s1 e1 at e
  obtain ⟨g1, k1⟩ := expr_goes typed h e1
  obtain ⟨e2, rfl⟩ := W.lift_ok.mp e
  exact ⟨g1, k1 _ (orNo_ok.mp e2)⟩
theorem names_goes (typed : g.Typed) {rounds : Nat} {s s' : Room K I} {l : List (Child I)} {rs : List Nat} (h : s.Good g) (e : W.all (nameNo g rounds) l s = some (ok (rs, s'))) : s.Goes g s' ∧ Each (NameOk g s'.reader K) l rs :=
  all_goes (R := fun p => NameOk g p K) (fun le _ _ i => i.mono le) (fun _ _ _ _ _ h e => nameNo_goes typed h e) h e
omit [DecidableEq I] in
/-- (A child of an object: Rust's types say that it's one of a word.) -/
theorem countNo_is (typed : g.Typed) {c : Child I} (tc : c.Typed) {n : Nat} (e : countNo g c = ok n) : CountIs g c n := by
  unfold countNo at e
  obtain ⟨x, e1, e⟩ := then_ok.mp e
  have := orNo_ok.mp e
  subst this
  exact (smallNat_is typed tc e1).1


theorem mapVal_goes (typed : g.Typed) {rounds : Nat} {s s' : Room K I} {v : Val (Child I) (Child I)} {w : Val Nat Nat} (h : s.Good g) (e : mapVal g rounds v s = some (ok (w, s'))) : s.Goes g s' ∧ Val.Each (NameOk g s'.reader K) (ExprOk g s'.reader K) v w := by
  unfold mapVal at e
  step n s1 e1 at e
  obtain ⟨g1, k1⟩ := nameNo_goes typed h e1
  step ps s2 e2 at e
  obtain ⟨g2, k2⟩ := names_goes typed g1.good e2
  step t s3 e3 at e
  obtain ⟨g3, k3⟩ := exprNo_goes typed g2.good e3
  obtain ⟨rfl, rfl⟩ := W.pure_ok.mp e
  exact ⟨(g1.trans g2).trans g3, k1.mono (g2.trans g3).reader, k2.mono fun _ _ x => x.mono g3.reader, k3⟩

/-- A constant's parts and their rows. (Its value isn't among them.) -/
abbrev InfoOk (g : Graph I) (K : Beside) (p : Reader) (i : Info_ (Child I) (Child I) (Child I)) (j : Info_ Nat Nat Nat) : Prop := i.Each (NameOk g p K) (ExprOk g p K) (CountIs g) (fun _ r => r = NONE) j

omit [DecidableEq I] in
theorem Val.Each.mono {p q : Reader} (le : p.Le q) {v : Val (Child I) (Child I)} {w : Val Nat Nat} (h : Val.Each (NameOk g p K) (ExprOk g p K) v w) : Val.Each (NameOk g q K) (ExprOk g q K) v w := ⟨h.name.mono le, h.params.mono fun _ _ x => x.mono le, h.type.mono le⟩

/-- **`c.map(&mut rows)`.** (`counts` are its numbers' objects: of a word each.) -/
theorem mapInfo_goes (typed : g.Typed) {rounds : Nat} {s s' : Room K I} {i : Info_ (Child I) (Child I) (Child I)} {j : Info_ Nat Nat Nat} (counts : ∀ c ∈ i.counts, c.Typed) (h : s.Good g) (e : mapInfo g rounds i s = some (ok (j, s'))) : s.Goes g s' ∧ InfoOk g K s'.reader i j := by
  cases i with
  | axiom_ v u =>
    unfold mapInfo at e
    step w s1 e1 at e
    obtain ⟨g1, k1⟩ := mapVal_goes typed h e1
    obtain ⟨rfl, rfl⟩ := W.pure_ok.mp e
    exact ⟨g1, .axiom_ k1⟩
  | defn v x hs sf all =>
    unfold mapInfo at e
    step w s1 e1 at e
    obtain ⟨g1, k1⟩ := mapVal_goes typed h e1
    step l s2 e2 at e
    obtain ⟨g2, k2⟩ := names_goes typed g1.good e2
    obtain ⟨rfl, rfl⟩ := W.pure_ok.mp e
    exact ⟨g1.trans g2, .defn (k1.mono g2.reader) rfl k2⟩
  | thm v x all =>
    unfold mapInfo at e
    step w s1 e1 at e
    obtain ⟨g1, k1⟩ := mapVal_goes typed h e1
    step l s2 e2 at e
    obtain ⟨g2, k2⟩ := names_goes typed g1.good e2
    obtain ⟨rfl, rfl⟩ := W.pure_ok.mp e
    exact ⟨g1.trans g2, .thm (k1.mono g2.reader) rfl k2⟩
  | opaque_ v x u all =>
    unfold mapInfo at e
    step w s1 e1 at e
    obtain ⟨g1, k1⟩ := mapVal_goes typed h e1
    step l s2 e2 at e
    obtain ⟨g2, k2⟩ := names_goes typed g1.good e2
    obtain ⟨rfl, rfl⟩ := W.pure_ok.mp e
    exact ⟨g1.trans g2, .opaque_ (k1.mono g2.reader) rfl k2⟩
  | quot v k =>
    unfold mapInfo at e
    step w s1 e1 at e
    obtain ⟨g1, k1⟩ := mapVal_goes typed h e1
    obtain ⟨rfl, rfl⟩ := W.pure_ok.mp e
    exact ⟨g1, .quot k1⟩
  | induct v np ni all cs nn r u x =>
    unfold mapInfo at e
    step w s1 e1 at e
    obtain ⟨g1, k1⟩ := mapVal_goes typed h e1
    step a s2 l2 at e
    obtain ⟨e2, rfl⟩ := W.lift_ok.mp l2
    step b s3 l3 at e
    obtain ⟨e3, rfl⟩ := W.lift_ok.mp l3
    step l s4 e4 at e
    obtain ⟨g2, k2⟩ := names_goes typed g1.good e4
    step m s5 e5 at e
    obtain ⟨g3, k3⟩ := names_goes typed g2.good e5
    step c s6 l6 at e
    obtain ⟨e6, rfl⟩ := W.lift_ok.mp l6
    obtain ⟨rfl, rfl⟩ := W.pure_ok.mp e
    exact ⟨(g1.trans g2).trans g3, .induct (k1.mono (g2.trans g3).reader) (countNo_is typed (counts _ (by simp [Info_.counts])) e2) (countNo_is typed (counts _ (by simp [Info_.counts])) e3) (k2.mono fun _ _ x => x.mono g3.reader) k3
      (countNo_is typed (counts _ (by simp [Info_.counts])) e6)⟩
  | ctor v i ci np nf u =>
    unfold mapInfo at e
    step w s1 e1 at e
    obtain ⟨g1, k1⟩ := mapVal_goes typed h e1
    step n s2 e2 at e
    obtain ⟨g2, k2⟩ := nameNo_goes typed g1.good e2
    step a s3 l3 at e
    obtain ⟨e3, rfl⟩ := W.lift_ok.mp l3
    step b s4 l4 at e
    obtain ⟨e4, rfl⟩ := W.lift_ok.mp l4
    step c s5 l5 at e
    obtain ⟨e5, rfl⟩ := W.lift_ok.mp l5
    obtain ⟨rfl, rfl⟩ := W.pure_ok.mp e
    exact ⟨g1.trans g2, .ctor (k1.mono g2.reader) k2 (countNo_is typed (counts _ (by simp [Info_.counts])) e3) (countNo_is typed (counts _ (by simp [Info_.counts])) e4) (countNo_is typed (counts _ (by simp [Info_.counts])) e5)⟩
  | rec_ v all np ni nmo nmi rules k u =>
    unfold mapInfo at e
    step w s1 e1 at e
    obtain ⟨g1, k1⟩ := mapVal_goes typed h e1
    step l s2 e2 at e
    obtain ⟨g2, k2⟩ := names_goes typed g1.good e2
    step a s3 l3 at e
    obtain ⟨e3, rfl⟩ := W.lift_ok.mp l3
    step b s4 l4 at e
    obtain ⟨e4, rfl⟩ := W.lift_ok.mp l4
    step c s5 l5 at e
    obtain ⟨e5, rfl⟩ := W.lift_ok.mp l5
    step d s6 l6 at e
    obtain ⟨e6, rfl⟩ := W.lift_ok.mp l6
    step rs s7 e7 at e
    obtain ⟨g3, k3⟩ := all_goes (R := fun p => Rule.Each (NameOk g p K) (ExprOk g p K) (CountIs g)) (fun le _ _ i => ⟨i.ctor.mono le, i.fields, i.rhs.mono le⟩) (fun r hr s s' r' h e' => by
      unfold mapRule at e'
      step n t1 f1 at e'
      obtain ⟨g1, k1⟩ := nameNo_goes typed h f1
      step q t2 m2 at e'
      obtain ⟨f2, rfl⟩ := W.lift_ok.mp m2
      step x t3 f3 at e'
      obtain ⟨g2, k2⟩ := exprNo_goes typed g1.good f3
      obtain ⟨rfl, rfl⟩ := W.pure_ok.mp e'
      exact ⟨g1.trans g2, k1.mono g2.reader, countNo_is typed (counts _ (by simp only [Info_.counts, List.mem_cons, List.mem_map]; exact .inr (.inr (.inr (.inr ⟨r, hr, rfl⟩))))) f2, k2⟩) g2.good e7
    obtain ⟨rfl, rfl⟩ := W.pure_ok.mp e
    exact ⟨(g1.trans g2).trans g3, .rec_ (k1.mono (g2.trans g3).reader) (k2.mono fun _ _ x => x.mono g3.reader) (countNo_is typed (counts _ (by simp [Info_.counts])) e3) (countNo_is typed (counts _ (by simp [Info_.counts])) e4)
      (countNo_is typed (counts _ (by simp [Info_.counts])) e5) (countNo_is typed (counts _ (by simp [Info_.counts])) e6) k3⟩


/-! ## What a constant names is there -/

omit [DecidableEq I] in
/-- What follows for the second ones is so of all of them. -/
theorem Each.all' {α β : Type} {R : α → β → Prop} {P : β → Prop} {l : List α} {l' : List β} (h : Each R l l') (k : ∀ a b, R a b → P b) : ∀ b ∈ l', P b := fun b hb => by
  obtain ⟨j, hj⟩ := List.getElem?_of_mem hb
  have lt := (List.getElem?_eq_some_iff.mp hj).1
  rw [h.1] at lt
  exact k _ _ (h.2 j _ _ (List.getElem?_eq_getElem lt) hj)

/-- Its names, and its terms but its value. -/
def Info_.names {N E C : Type} : Info_ N E C → List N
  | .axiom_ v _ | .quot v _ => v.all
  | .defn v _ _ _ all | .thm v _ all | .opaque_ v _ _ all => v.all ++ all
  | .induct v _ _ all cs .. => v.all ++ (all ++ cs)
  | .ctor v i .. => v.all ++ [i]
  | .rec_ v all _ _ _ _ rules .. => v.all ++ (all ++ rules.map (·.ctor))
def Info_.terms {N E C : Type} : Info_ N E C → List E
  | .rec_ v _ _ _ _ _ rules .. => v.type :: rules.map (·.rhs)
  | i => [i.val.type]
def Info_.There (j : Info_ Nat Nat Nat) (s : Room K I) : Prop := (∀ n ∈ j.names, n < (s.table 0).length) ∧ ∀ e ∈ j.terms, e < (s.table 4).length

omit [DecidableEq I] in
theorem InfoOk.there {s : Room K I} {i : Info_ (Child I) (Child I) (Child I)} {j : Info_ Nat Nat Nat} (h : InfoOk g K s.reader i j) : j.There s := by
  have name {c : Child I} {r : Nat} (x : NameOk g s.reader K c r) : r < (s.table 0).length := let ⟨_, _, _, i⟩ := x; i.has
  have expr {c : Child I} {r : Nat} (x : ExprOk g s.reader K c r) : r < (s.table 4).length := let ⟨_, _, _, i⟩ := x; i.has
  have names {l : List (Child I)} {l' : List Nat} (x : Each (NameOk g s.reader K) l l') : ∀ n ∈ l', n < (s.table 0).length := x.all' fun _ _ => name
  have val {v : Val (Child I) (Child I)} {w : Val Nat Nat} (x : Val.Each (NameOk g s.reader K) (ExprOk g s.reader K) v w) : (∀ n ∈ w.all, n < (s.table 0).length) ∧ w.type < (s.table 4).length :=
    ⟨fun n hn => (List.mem_cons.mp hn).elim (fun e => e ▸ name x.name) (names x.params n), expr x.type⟩
  cases h with
  | axiom_ h => exact ⟨(val h).1, by simpa [Info_.terms, Info_.val] using (val h).2⟩
  | defn h _ hl => exact ⟨fun n hn => (List.mem_append.mp hn).elim ((val h).1 n) (names hl n), by simpa [Info_.terms, Info_.val] using (val h).2⟩
  | thm h _ hl => exact ⟨fun n hn => (List.mem_append.mp hn).elim ((val h).1 n) (names hl n), by simpa [Info_.terms, Info_.val] using (val h).2⟩
  | opaque_ h _ hl => exact ⟨fun n hn => (List.mem_append.mp hn).elim ((val h).1 n) (names hl n), by simpa [Info_.terms, Info_.val] using (val h).2⟩
  | quot h => exact ⟨(val h).1, by simpa [Info_.terms, Info_.val] using (val h).2⟩
  | induct h _ _ hl hm _ =>
    refine ⟨fun n hn => ?_, by simpa [Info_.terms, Info_.val] using (val h).2⟩
    rcases List.mem_append.mp hn with hn | hn
    · exact (val h).1 n hn
    · exact (List.mem_append.mp hn).elim (names hl n) (names hm n)
  | ctor h hi _ _ _ =>
    refine ⟨fun n hn => ?_, by simpa [Info_.terms, Info_.val] using (val h).2⟩
    rcases List.mem_append.mp hn with hn | hn
    · exact (val h).1 n hn
    · rw [List.mem_singleton.mp hn]; exact name hi
  | rec_ h hl _ _ _ _ hr =>
    refine ⟨fun n hn => ?_, fun e he => ?_⟩
    · rcases List.mem_append.mp hn with hn | hn
      · exact (val h).1 n hn
      · rcases List.mem_append.mp hn with hn | hn
        · exact names hl n hn
        · obtain ⟨r, hr', rfl⟩ := List.mem_map.mp hn
          exact hr.all' (P := fun r => r.ctor < (s.table 0).length) (fun _ _ x => name x.ctor) r hr'
    · rcases List.mem_cons.mp he with rfl | he
      · exact (val h).2
      · obtain ⟨r, hr', rfl⟩ := List.mem_map.mp he
        exact hr.all' (P := fun r => r.rhs < (s.table 4).length) (fun _ _ x => expr x.rhs) r hr'

omit [DecidableEq I] in
theorem Room.Goes.longer {s s' : Room K I} (h : s.Goes g s') {t r : Nat} (lt : r < (s.table t).length) : r < (s'.table t).length := Nat.lt_of_lt_of_le lt (h.le.length t)

/-! ## The row (`const_row`), and what it says (`const_info`) -/

omit [DecidableEq I] in
/-- A row that's there has another number than `NONE`. -/
theorem Room.Good.not_none {s : Room K I} (h : s.Good g) {t r : Nat} (lt : r < (s.table t).length) : r ≠ NONE := by have := h.store.few t; omega

theorem rowNames_is {p : Reader} {r : Nat} {ns : List Nat} (h : p 8 r = some (.value ARRAY 0 [] (ns.map .name))) : rowNames p (.value r) = some ns := by
  unfold rowNames rowRefs
  simp only [h, Option.bind_some]
  clear h
  induction ns with
  | nil => rfl
  | cons n ns ih => simp only [List.map_cons, List.mapM_cons, rowName, Option.bind_eq_bind, Option.bind_some, ih]; rfl
theorem rowHints_is {h : Hints} (small : h.Small) : rowHints (hintsNo h) = some h ∧ hintsNo h < 2 ^ 63 := by
  cases h with
  | opaque_ => exact ⟨rfl, by decide⟩
  | abbrev_ => exact ⟨rfl, by decide⟩
  | regular h =>
    have : h < 2 ^ 32 := small
    refine ⟨?_, by show 2 + h < _; omega⟩
    show rowHints (2 + h) = _
    unfold rowHints
    rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega), show 2 + h - 2 = h by omega]

omit [DecidableEq I] in
theorem nameArray_goes {s s' : Room K I} {ns : List Nat} {r : Ref} (h : s.Good g) (there : ∀ n ∈ ns, n < (s.table 0).length) (e : nameArray ns s = some (ok (r, s'))) :
    s.Goes g s' ∧ (∀ q ∈ r.refers, q.2 < (s'.table q.1).length) ∧ (∀ v, r ≠ .scalar v) ∧ ∀ q : Reader, s'.reader.Le q → rowNames q r = some ns := by
  unfold nameArray at e
  obtain ⟨v, e1, rfl⟩ := W.map_ok.mp e
  obtain ⟨g1, k1⟩ := value_goes h (by simp) (fun f hf q hq => by
    obtain ⟨n, hn, rfl⟩ := List.mem_map.mp hf
    simp only [Ref.refers, List.mem_singleton] at hq; subst hq; exact there n hn) e1
  exact ⟨g1, by simpa [Ref.refers] using Room.has k1, nofun, fun q le => rowNames_is (le _ _ _ k1)⟩
omit [DecidableEq I] in
theorem countRef_is {n : Nat} {r : Ref} (e : countRef n = ok r) : r = .scalar n ∧ n < 2 ^ 63 := by
  unfold countRef at e
  split at e
  · next lt => cases e; exact ⟨rfl, lt⟩
  · cases e


/-- The row's own fields, as `const_info` reads them. -/
theorem rowExtra_is {p : Reader} {c : Const} {kind : Nat} {refs : List Ref} (h : p 8 c.extra = some (.value CTOR kind [] refs)) (not : c.extra ≠ NONE) : rowExtra p c = some refs := by
  unfold rowExtra rowRefs
  rw [ite_eq_right not]
  simp only [h]
theorem rowExtra_giving {p : Reader} {c : Const} {v : Option Nat} : rowExtra p (c.giving v) = rowExtra p c := by cases v <;> rfl

theorem bit_flag (b : Bool) : (bitNo b != 0) = b := by cases b <;> rfl
theorem bits_two (a b : Bool) : ((bitNo a ||| bitNo b <<< 1) &&& 1 != 0) = a ∧ ((bitNo a ||| bitNo b <<< 1) &&& 2 != 0) = b := by cases a <;> cases b <;> decide
theorem bits_three (a b c : Bool) : ((bitNo a ||| bitNo b <<< 1 ||| bitNo c <<< 2) &&& 1 != 0) = a ∧ ((bitNo a ||| bitNo b <<< 1 ||| bitNo c <<< 2) &&& 2 != 0) = b ∧ ((bitNo a ||| bitNo b <<< 1 ||| bitNo c <<< 2) &&& 4 != 0) = c := by
  cases a <;> cases b <;> cases c <;> decide

omit [DecidableEq I] in
theorem ownRow_goes {s s' : Room K I} {kind : Nat} {refs : List Ref} {r : Nat} (h : s.Good g) (scalars_ : ∀ v, .scalar v ∈ refs → v < 2 ^ 63) (there : ∀ f ∈ refs, ∀ q ∈ f.refers, q.2 < (s.table q.1).length) (e : ownRow kind refs s = some (ok (r, s'))) :
    s.Goes g s' ∧ s'.reader 8 r = some (.value CTOR kind [] refs) := value_goes h scalars_ there e

omit [DecidableEq I] in
/-- A rule's row. -/
theorem ruleRow_goes {s s' : Room K I} {r : Rule Nat Nat Nat} {f : Ref} (h : s.Good g) (n : r.ctor < (s.table 0).length) (x : r.rhs < (s.table 4).length) (e : ruleRow r s = some (ok (f, s'))) :
    s.Goes g s' ∧ (∀ q ∈ f.refers, q.2 < (s'.table q.1).length) ∧ (∀ v, f ≠ .scalar v) ∧ ∀ q : Reader, s'.reader.Le q → rowRule q f = some r := by
  unfold ruleRow at e
  step k s1 l1 at e
  obtain ⟨e1, rfl⟩ := W.lift_ok.mp l1
  obtain ⟨rfl, lt⟩ := countRef_is e1
  obtain ⟨v, e2, rfl⟩ := W.map_ok.mp e
  obtain ⟨g1, k1⟩ := ownRow_goes h (by simp; exact lt) (by simp [Ref.refers]; exact ⟨n, x⟩) e2
  exact ⟨g1, by simpa [Ref.refers] using Room.has k1, nofun, fun q le => by unfold rowRule rowRefs; simp only [le _ _ _ k1]⟩

/-- `Vec::from_iter(rules.map(ruleOf))`. -/
theorem mapM_is {α β : Type} {f : α → Option β} {l : List α} {l' : List β} (h : Each (fun b a => f a = some b) l' l) : l.mapM f = some l' := by
  induction l generalizing l' with
  | nil => have : l' = [] := List.length_eq_zero_iff.mp h.1.symm; subst this; rfl
  | cons a l ih => cases l' with
    | nil => cases h.1
    | cons b l' =>
      obtain ⟨h1, h2⟩ := Each.cons.mp h
      simp only [List.mapM_cons, h1, ih h2, Option.bind_eq_bind, Option.bind_some]; rfl

/-- What `const_info` says of the row, with the value's number in its place. -/
def ReadsAs (q : Reader) (c : Const) (i : Info_ Nat Nat Nat) : Prop :=
  (i.value? = none → constInfo q c = some i) ∧ ∀ v, i.value? ≠ none → v ≠ NONE → constInfo q (c.giving (some v)) = some (i.giving (some v))

/-- One for each goal. -/
macro "exact_each" "[" ts:term,* "]" : tactic => do
  let its ← ts.getElems.mapM fun t => `(tactic| · exact $t)
  `(tactic| ($[$its]*))

omit [DecidableEq I] in
/-- The rules' rows, one after the other. -/
theorem rules_go {s s' : Room K I} {rules : List (Rule Nat Nat Nat)} {fs : List Ref} (h : s.Good g) (there : ∀ r ∈ rules, r.ctor < (s.table 0).length ∧ r.rhs < (s.table 4).length) (e : W.all ruleRow rules s = some (ok (fs, s'))) :
    s.Goes g s' ∧ Each (fun r f => (∀ q ∈ f.refers, q.2 < (s'.table q.1).length) ∧ (∀ v, f ≠ .scalar v) ∧ ∀ q : Reader, s'.reader.Le q → rowRule q f = some r) rules fs := by
  induction rules generalizing s s' fs with
  | nil => obtain ⟨rfl, rfl⟩ := W.pure_ok.mp e; exact ⟨.refl h, .nil⟩
  | cons r rules ih =>
    unfold W.all at e
    step f s1 e1 at e
    obtain ⟨g1, k1, k2, k3⟩ := ruleRow_goes h (there r (by simp)).1 (there r (by simp)).2 e1
    step fs' s2 e2 at e
    obtain ⟨g2, k⟩ := ih g1.good (fun r hr => ⟨g1.longer (there r (List.mem_cons_of_mem _ hr)).1, g1.longer (there r (List.mem_cons_of_mem _ hr)).2⟩) e2
    obtain ⟨rfl, rfl⟩ := W.pure_ok.mp e
    exact ⟨g1.trans g2, Each.cons.mpr ⟨⟨fun q hq => g2.longer (k1 q hq), k2, fun q le => k3 q (g2.reader.trans le)⟩, k⟩⟩

omit [DecidableEq I] in
/-- **`const_row`: whoever reads the row reads the constant that it was made of,** once its value has its number. -/
theorem constRow_goes {s s' : Room K I} {i : Info_ Nat Nat Nat} {c : Const} (small : i.Small) (h : s.Good g) (there : i.There s) (e : constRow i s = some (ok (c, s'))) :
    s.Goes g s' ∧ ∀ q : Reader, s'.reader.Le q → ReadsAs q c i := by
  unfold constRow at e
  step ps s1 e1 at e
  have params : ∀ n ∈ i.val.params, n < (s.table 0).length := fun n hn => there.1 n (by cases i <;> simp only [Info_.names, Info_.val, Val.all, List.mem_append, List.mem_cons] at hn ⊢ <;> simp [hn])
  obtain ⟨g1, k1⟩ := row_goes (t := 9) h (by decide) (fresh_row (t := 9) (x := .list i.val.params) rfl trivial (by decide) (fun q hq => by obtain ⟨n, hn, rfl⟩ := List.mem_map.mp hq; exact params n hn)) e1
  step own s2 e2 at e
  obtain ⟨rfl, rfl⟩ := W.pure_ok.mp e
  have name : ∀ n ∈ i.names, n < (s1.table 0).length := fun n hn => g1.longer (there.1 n hn)
  have list {q : Reader} (le : s'.reader.Le q) (g2 : s1.Goes g s') : rowList q ps = some i.val.params := by unfold rowList; rw [le _ _ _ (g2.reader _ _ _ k1)]
  -- a constant that has no value
  have without {q : Reader} (none_ : i.value? = none) (k : constInfo q ⟨i.val.name, own.1, own.2.1, ps, i.val.type, own.2.2.1, own.2.2.2⟩ = some i) : ReadsAs q ⟨i.val.name, own.1, own.2.1, ps, i.val.type, own.2.2.1, own.2.2.2⟩ i :=
    ⟨fun _ => k, fun _ no => absurd none_ no⟩
  -- what a number and an array are among a row's fields
  have number {n : Nat} {r : Ref} (e : countRef n = ok r) : (∀ v, .scalar v = r → v < 2 ^ 63) ∧ r.refers = [] := by
    obtain ⟨rfl, lt⟩ := countRef_is e
    exact ⟨fun v hv => by cases hv; exact lt, rfl⟩
  cases i with
  | axiom_ v u =>
    obtain ⟨rfl, rfl⟩ := W.pure_ok.mp e2
    refine ⟨g1, fun q le => without rfl ?_⟩
    have := list le (.refl g1.good)
    simp only [constInfo, this, Info_.val, Option.bind_eq_bind, Option.bind_some, bit_flag]
  | defn v x hs sf all =>
    unfold constOwn at e2
    step a s3 e3 at e2
    obtain ⟨g2, k2, k3, k4⟩ := nameArray_goes g1.good (fun n hn => name n (by simp [Info_.names, hn])) e3
    step r s4 e4 at e2
    obtain ⟨rfl, rfl⟩ := W.pure_ok.mp e2
    obtain ⟨hh, lt⟩ := rowHints_is small.1
    obtain ⟨g3, k5⟩ := ownRow_goes g2.good (fun v hv => by simp only [List.mem_cons, Ref.scalar.injEq, List.not_mem_nil, or_false] at hv; rcases hv with hv | hv; exact absurd hv.symm (k3 v); omega) (fun f hf q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hf; rcases hf with rfl | rfl; exact k2 q hq; simp [Ref.refers] at hq) e4
    refine ⟨(g1.trans g2).trans g3, fun q le => ⟨nofun, fun w _ no => ?_⟩⟩
    have l := list le (g2.trans g3)
    have n := k4 q (g3.reader.trans le)
    have x := rowExtra_is (c := ⟨v.name, 1, sf, ps, v.type, w, r⟩) (le _ _ _ k5) (g3.good.not_none (Room.has k5))
    simp only [constInfo, Const.giving, l, Info_.val, x, hh, n, rowValue, no, Info_.giving, Option.bind_eq_bind, Option.bind_some, ↓reduceIte, small.2]
  | thm v x all =>
    unfold constOwn at e2
    step a s3 e3 at e2
    obtain ⟨g2, k2, k3, k4⟩ := nameArray_goes g1.good (fun n hn => name n (by simp [Info_.names, hn])) e3
    step r s4 e4 at e2
    obtain ⟨rfl, rfl⟩ := W.pure_ok.mp e2
    obtain ⟨g3, k5⟩ := ownRow_goes g2.good (fun v hv => absurd (List.mem_singleton.mp hv).symm (k3 v)) (fun f hf q hq => by rw [List.mem_singleton.mp hf] at hq; exact k2 q hq) e4
    refine ⟨(g1.trans g2).trans g3, fun q le => ⟨nofun, fun w _ no => ?_⟩⟩
    have l := list le (g2.trans g3)
    have n := k4 q (g3.reader.trans le)
    have x := rowExtra_is (c := ⟨v.name, 2, 0, ps, v.type, w, r⟩) (le _ _ _ k5) (g3.good.not_none (Room.has k5))
    simp only [constInfo, Const.giving, l, Info_.val, x, n, rowValue, no, Info_.giving, Option.bind_eq_bind, Option.bind_some, ↓reduceIte]
  | opaque_ v x u all =>
    unfold constOwn at e2
    step a s3 e3 at e2
    obtain ⟨g2, k2, k3, k4⟩ := nameArray_goes g1.good (fun n hn => name n (by simp [Info_.names, hn])) e3
    step r s4 e4 at e2
    obtain ⟨rfl, rfl⟩ := W.pure_ok.mp e2
    obtain ⟨g3, k5⟩ := ownRow_goes g2.good (fun v hv => absurd (List.mem_singleton.mp hv).symm (k3 v)) (fun f hf q hq => by rw [List.mem_singleton.mp hf] at hq; exact k2 q hq) e4
    refine ⟨(g1.trans g2).trans g3, fun q le => ⟨nofun, fun w _ no => ?_⟩⟩
    have l := list le (g2.trans g3)
    have n := k4 q (g3.reader.trans le)
    have x := rowExtra_is (c := ⟨v.name, 3, bitNo u, ps, v.type, w, r⟩) (le _ _ _ k5) (g3.good.not_none (Room.has k5))
    simp only [constInfo, Const.giving, l, Info_.val, x, n, rowValue, no, Info_.giving, Option.bind_eq_bind, Option.bind_some, ↓reduceIte, bit_flag]
  | quot v k =>
    obtain ⟨rfl, rfl⟩ := W.pure_ok.mp e2
    refine ⟨g1, fun q le => without rfl ?_⟩
    have := list le (.refl g1.good)
    have lt : k < 4 := small
    simp only [constInfo, this, Info_.val, Option.bind_eq_bind, Option.bind_some, lt, ↓reduceIte]
  | induct v np ni all cs nn r u x =>
    unfold constOwn at e2
    step a s3 e3 at e2
    obtain ⟨g2, k2, k3, k4⟩ := nameArray_goes g1.good (fun n hn => name n (by simp [Info_.names, hn])) e3
    step b s4 e4 at e2
    obtain ⟨g3, m2, m3, m4⟩ := nameArray_goes g2.good (fun n hn => g2.longer (name n (by simp [Info_.names, hn]))) e4
    step c1 s5 l5 at e2
    obtain ⟨e5, rfl⟩ := W.lift_ok.mp l5
    step c2 s6 l6 at e2
    obtain ⟨e6, rfl⟩ := W.lift_ok.mp l6
    step c3 s7 l7 at e2
    obtain ⟨e7, rfl⟩ := W.lift_ok.mp l7
    step o s8 e8 at e2
    obtain ⟨rfl, rfl⟩ := W.pure_ok.mp e2
    obtain ⟨n1, z1⟩ := number e5
    obtain ⟨n2, z2⟩ := number e6
    obtain ⟨n3, z3⟩ := number e7
    obtain ⟨g4, k5⟩ := ownRow_goes g3.good (fun v hv => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
      rcases hv with hv | hv | hv | hv | hv
      exact_each [absurd hv.symm (k3 v), absurd hv.symm (m3 v), n1 v hv, n2 v hv, n3 v hv]) (fun f hf q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with rfl | rfl | rfl | rfl | rfl
      exact_each [g3.longer (k2 q hq), m2 q hq, absurd (z1 ▸ hq) (by simp), absurd (z2 ▸ hq) (by simp), absurd (z3 ▸ hq) (by simp)]) e8
    refine ⟨((g1.trans g2).trans g3).trans g4, fun q le => without rfl ?_⟩
    have l := list le ((g2.trans g3).trans g4)
    have n := k4 q ((g3.trans g4).reader.trans le)
    have m := m4 q (g4.reader.trans le)
    obtain ⟨rfl, -⟩ := countRef_is e5
    obtain ⟨rfl, -⟩ := countRef_is e6
    obtain ⟨rfl, -⟩ := countRef_is e7
    have x := rowExtra_is (c := ⟨v.name, 5, bitNo r ||| bitNo u <<< 1 ||| bitNo x <<< 2, ps, v.type, NONE, o⟩) (le _ _ _ k5) (g4.good.not_none (Room.has k5))
    simp only [constInfo, l, Info_.val, x, n, m, Option.bind_eq_bind, Option.bind_some, bits_three]
  | ctor v i ci np nf u =>
    unfold constOwn at e2
    step c1 s5 l5 at e2
    obtain ⟨e5, rfl⟩ := W.lift_ok.mp l5
    step c2 s6 l6 at e2
    obtain ⟨e6, rfl⟩ := W.lift_ok.mp l6
    step c3 s7 l7 at e2
    obtain ⟨e7, rfl⟩ := W.lift_ok.mp l7
    step o s8 e8 at e2
    obtain ⟨rfl, rfl⟩ := W.pure_ok.mp e2
    obtain ⟨n1, z1⟩ := number e5
    obtain ⟨n2, z2⟩ := number e6
    obtain ⟨n3, z3⟩ := number e7
    obtain ⟨g4, k5⟩ := ownRow_goes g1.good (fun v hv => by
      simp only [List.mem_cons, reduceCtorEq, List.not_mem_nil, or_false, false_or] at hv
      rcases hv with hv | hv | hv
      exact_each [n1 v hv, n2 v hv, n3 v hv]) (fun f hf q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with rfl | rfl | rfl | rfl
      exact_each [by rw [List.mem_singleton.mp hq]; exact name i (by simp [Info_.names]), absurd (z1 ▸ hq) (by simp), absurd (z2 ▸ hq) (by simp), absurd (z3 ▸ hq) (by simp)]) e8
    refine ⟨g1.trans g4, fun q le => without rfl ?_⟩
    have l := list le g4
    obtain ⟨rfl, -⟩ := countRef_is e5
    obtain ⟨rfl, -⟩ := countRef_is e6
    obtain ⟨rfl, -⟩ := countRef_is e7
    have x := rowExtra_is (c := ⟨v.name, 6, bitNo u, ps, v.type, NONE, o⟩) (le _ _ _ k5) (g4.good.not_none (Room.has k5))
    simp only [constInfo, l, Info_.val, x, Option.bind_eq_bind, Option.bind_some, bit_flag]
  | rec_ v all np ni nmo nmi rules k u =>
    unfold constOwn at e2
    step a s3 e3 at e2
    obtain ⟨g2, k2, k3, k4⟩ := nameArray_goes g1.good (fun n hn => name n (by simp [Info_.names, hn])) e3
    step rs s4 e4 at e2
    -- of each rule its row, which stays
    obtain ⟨g3, k6⟩ := rules_go g2.good (fun r hr => ⟨g2.longer (name _ (by simp only [Info_.names, List.mem_append, List.mem_map]; exact .inr (.inr ⟨r, hr, rfl⟩))), g2.longer (g1.longer (there.2 _ (by simp only [Info_.terms, List.mem_cons, List.mem_map]; exact .inr ⟨r, hr, rfl⟩)))⟩) e4
    step rl s5 e5 at e2
    obtain ⟨w, e6, rfl⟩ := W.map_ok.mp e5
    obtain ⟨g4, k7⟩ := value_goes g3.good (fun v hv => absurd rfl ((k6.all' (P := fun f => ∀ v, f ≠ .scalar v) fun _ _ x => x.2.1) _ hv v)) (k6.all' fun _ _ x => x.1) e6
    step c1 s6 l6 at e2
    obtain ⟨e8, rfl⟩ := W.lift_ok.mp l6
    step c2 s7 l7 at e2
    obtain ⟨e9, rfl⟩ := W.lift_ok.mp l7
    step c3 s8 l8 at e2
    obtain ⟨e10, rfl⟩ := W.lift_ok.mp l8
    step c4 s9 l9 at e2
    obtain ⟨e11, rfl⟩ := W.lift_ok.mp l9
    step o s10 e12 at e2
    obtain ⟨rfl, rfl⟩ := W.pure_ok.mp e2
    obtain ⟨n1, z1⟩ := number e8
    obtain ⟨n2, z2⟩ := number e9
    obtain ⟨n3, z3⟩ := number e10
    obtain ⟨n4, z4⟩ := number e11
    obtain ⟨g5, k8⟩ := ownRow_goes g4.good (fun v hv => by
      simp only [List.mem_cons, reduceCtorEq, List.not_mem_nil, or_false, false_or] at hv
      rcases hv with hv | hv | hv | hv | hv
      exact_each [absurd hv.symm (k3 v), n1 v hv, n2 v hv, n3 v hv, n4 v hv]) (fun f hf q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with rfl | rfl | rfl | rfl | rfl | rfl
      exact_each [g4.longer (g3.longer (k2 q hq)), by rw [List.mem_singleton.mp hq]; exact Room.has k7, absurd (z1 ▸ hq) (by simp), absurd (z2 ▸ hq) (by simp), absurd (z3 ▸ hq) (by simp), absurd (z4 ▸ hq) (by simp)]) e12
    refine ⟨(((g1.trans g2).trans g3).trans g4).trans g5, fun q le => without rfl ?_⟩
    have l := list le (((g2.trans g3).trans g4).trans g5)
    have n := k4 q (((g3.trans g4).trans g5).reader.trans le)
    have rw_ : rowRefs q w = some rs := by unfold rowRefs; simp only [le _ _ _ (g5.reader _ _ _ k7)]
    have m : rs.mapM (rowRule q) = some rules := mapM_is (k6.mono fun _ _ x => x.2.2 q ((g4.trans g5).reader.trans le))
    obtain ⟨rfl, -⟩ := countRef_is e8
    obtain ⟨rfl, -⟩ := countRef_is e9
    obtain ⟨rfl, -⟩ := countRef_is e10
    obtain ⟨rfl, -⟩ := countRef_is e11
    have x := rowExtra_is (c := ⟨v.name, 7, bitNo k ||| bitNo u <<< 1, ps, v.type, NONE, o⟩) (le _ _ _ k8) (g5.good.not_none (Room.has k8))
    simp only [constInfo, l, Info_.val, x, rw_, n, m, Option.bind_eq_bind, Option.bind_some, bits_two]


/-- With more rows the row says the same. -/
theorem constInfo_mono {p q : Reader} (le : p.Le q) {c : Const} {i : Info_ Nat Nat Nat} (h : constInfo p c = some i) : constInfo q c = some i := by
  have refs {r : Nat} {l : List Ref} (x : rowRefs p r = some l) : rowRefs q r = some l := by
    unfold rowRefs at x ⊢
    split at x
    · next h => rw [le _ _ _ h]; exact x
    · cases x
  have names {r : Ref} {l : List Nat} (x : rowNames p r = some l) : rowNames q r = some l := by
    unfold rowNames at x ⊢
    split at x
    · obtain ⟨l', h1, h2⟩ := Option.bind_eq_some_iff.mp x
      simp only [refs h1, Option.bind_some]; exact h2
    · cases x
  have rule {r : Ref} {l : Rule Nat Nat Nat} (x : rowRule p r = some l) : rowRule q r = some l := by
    unfold rowRule at x ⊢
    split at x
    · split at x
      · next h => simp only [refs h]; exact x
      · cases x
    · cases x
  have rules {l : List Ref} {l' : List (Rule Nat Nat Nat)} (x : l.mapM (rowRule p) = some l') : l.mapM (rowRule q) = some l' := by
    induction l generalizing l' with
    | nil => exact x
    | cons r l ih =>
      simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff] at x ⊢
      obtain ⟨a, h1, b, h2, h3⟩ := x
      exact ⟨a, rule h1, b, ih h2, h3⟩
  have extra {l : List Ref} (x : rowExtra p c = some l) : rowExtra q c = some l := by
    unfold rowExtra at x ⊢
    split at x
    · cases x
    · next h => rw [ite_eq_right h]; exact refs x
  unfold constInfo at h ⊢
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at h ⊢
  obtain ⟨ps, h1, h⟩ := h
  refine ⟨ps, ?_, ?_⟩
  · unfold rowList at h1 ⊢
    split at h1
    · next h => rw [le _ _ _ h]; exact h1
    · cases h1
  · split at h <;> try simp only [Option.bind_eq_some_iff] at h ⊢
    · exact h
    · obtain ⟨l, h1, h⟩ := h
      refine ⟨l, extra h1, ?_⟩
      split at h
      · simp only [Option.bind_eq_some_iff] at h ⊢
        obtain ⟨a, h2, b, h3, d, h4, h5⟩ := h
        exact ⟨a, h2, b, h3, d, names h4, h5⟩
      · cases h
    · obtain ⟨l, h1, h⟩ := h
      refine ⟨l, extra h1, ?_⟩
      split at h
      · simp only [Option.bind_eq_some_iff] at h ⊢
        obtain ⟨a, h2, b, h3, h4⟩ := h
        exact ⟨a, h2, b, names h3, h4⟩
      · cases h
    · obtain ⟨l, h1, h⟩ := h
      refine ⟨l, extra h1, ?_⟩
      split at h
      · simp only [Option.bind_eq_some_iff] at h ⊢
        obtain ⟨a, h2, b, h3, h4⟩ := h
        exact ⟨a, h2, b, names h3, h4⟩
      · cases h
    · exact h
    · obtain ⟨l, h1, h⟩ := h
      refine ⟨l, extra h1, ?_⟩
      split at h
      · simp only [Option.bind_eq_some_iff] at h ⊢
        obtain ⟨a, h2, b, h3, h4⟩ := h
        exact ⟨a, names h2, b, names h3, h4⟩
      · cases h
    · obtain ⟨l, h1, h⟩ := h
      refine ⟨l, extra h1, ?_⟩
      split at h
      · exact h
      · cases h
    · obtain ⟨l, h1, h⟩ := h
      refine ⟨l, extra h1, ?_⟩
      split at h
      · simp only [Option.bind_eq_some_iff] at h ⊢
        obtain ⟨a, h2, b, h3, d, h4, h5⟩ := h
        exact ⟨a, refs h2, b, rules h3, d, names h4, h5⟩
      · cases h
    · cases h

/-! ## A constant -/

/-- The object of a constant and its row. -/
def ConstOk (g : Graph I) (p : Reader) (K : Beside) (c : Child I) (r : Const) : Prop := ∃ o, Is g c o ∧ ConstIs K p r o

theorem ConstIs.mono_info {p q : Reader} (le : p.Le q) {j : Info_ Nat Nat Nat} {o : Info_ Obj Obj Nat} (h : j.Each (NameTo K p) (ExprTo K p) Eq (ExprTo K p) o) : j.Each (NameTo K q) (ExprTo K q) Eq (ExprTo K q) o := by
  have n {r : Nat} {o : Obj} (x : NameTo K p r o) : NameTo K q r o := let ⟨h, i⟩ := x; ⟨h, i.mono le⟩
  have t {r : Nat} {o : Obj} (x : ExprTo K p r o) : ExprTo K q r o := let ⟨h, i⟩ := x; ⟨h, i.mono le⟩
  have v {a : Val Nat Nat} {b : Val Obj Obj} (x : Val.Each (NameTo K p) (ExprTo K p) a b) : Val.Each (NameTo K q) (ExprTo K q) a b := ⟨n x.name, x.params.mono fun _ _ => n, t x.type⟩
  cases h with
  | axiom_ h => exact .axiom_ (v h)
  | defn h he hl => exact .defn (v h) (t he) (hl.mono fun _ _ => n)
  | thm h he hl => exact .thm (v h) (t he) (hl.mono fun _ _ => n)
  | opaque_ h he hl => exact .opaque_ (v h) (t he) (hl.mono fun _ _ => n)
  | quot h => exact .quot (v h)
  | induct h ha hb hl hm hc => exact .induct (v h) ha hb (hl.mono fun _ _ => n) (hm.mono fun _ _ => n) hc
  | ctor h hi ha hb hc => exact .ctor (v h) (n hi) ha hb hc
  | rec_ h hl ha hb hc hd hr => exact .rec_ (v h) (hl.mono fun _ _ => n) ha hb hc hd (hr.mono fun _ _ x => ⟨n x.ctor, x.fields, t x.rhs⟩)

omit [DecidableEq I] in
/-- Of each part one object, which both belong to. -/
theorem info_split {p : Reader} {i : Info_ (Child I) (Child I) (Child I)} {j : Info_ Nat Nat Nat} (h : i.Each (NameOk g p K) (ExprOk g p K) (CountIs g) (ExprOk g p K) j) :
    ∃ o : Info_ Obj Obj Nat, i.Each (Is g) (Is g) (CountIs g) (Is g) o ∧ j.Each (NameTo K p) (ExprTo K p) Eq (ExprTo K p) o := by
  have names {l : List (Child I)} {l' : List Nat} (x : Each (NameOk g p K) l l') : ∃ os, Each (Is g) l os ∧ Each (NameTo K p) l' os := Each.split (x.mono fun _ _ ⟨o, h, a, b⟩ => ⟨o, a, h, b⟩)
  have val {v : Val (Child I) (Child I)} {w : Val Nat Nat} (x : Val.Each (NameOk g p K) (ExprOk g p K) v w) : ∃ o : Val Obj Obj, Val.Each (Is g) (Is g) v o ∧ Val.Each (NameTo K p) (ExprTo K p) w o := by
    obtain ⟨n, h, a, b⟩ := x.name
    obtain ⟨t, w, c, d⟩ := x.type
    obtain ⟨os, e, f⟩ := names x.params
    exact ⟨⟨n, os, t⟩, ⟨a, e, c⟩, ⟨⟨h, b⟩, f, ⟨w, d⟩⟩⟩
  cases h with
  | axiom_ h => obtain ⟨o, a, b⟩ := val h; exact ⟨.axiom_ o _, .axiom_ a, .axiom_ b⟩
  | defn h he hl =>
    obtain ⟨o, a, b⟩ := val h; obtain ⟨x, w, c, d⟩ := he; obtain ⟨os, e, f⟩ := names hl
    exact ⟨.defn o x _ _ os, .defn a c e, .defn b ⟨w, d⟩ f⟩
  | thm h he hl =>
    obtain ⟨o, a, b⟩ := val h; obtain ⟨x, w, c, d⟩ := he; obtain ⟨os, e, f⟩ := names hl
    exact ⟨.thm o x os, .thm a c e, .thm b ⟨w, d⟩ f⟩
  | opaque_ h he hl =>
    obtain ⟨o, a, b⟩ := val h; obtain ⟨x, w, c, d⟩ := he; obtain ⟨os, e, f⟩ := names hl
    exact ⟨.opaque_ o x _ os, .opaque_ a c e, .opaque_ b ⟨w, d⟩ f⟩
  | quot h => obtain ⟨o, a, b⟩ := val h; exact ⟨.quot o _, .quot a, .quot b⟩
  | induct h ha hb hl hm hc =>
    obtain ⟨o, a, b⟩ := val h; obtain ⟨os, e, f⟩ := names hl; obtain ⟨qs, e', f'⟩ := names hm
    exact ⟨.induct o _ _ os qs _ _ _ _, .induct a ha hb e e' hc, .induct b rfl rfl f f' rfl⟩
  | ctor h hi ha hb hc =>
    obtain ⟨o, a, b⟩ := val h; obtain ⟨x, w, c, d⟩ := hi
    exact ⟨.ctor o x _ _ _ _, .ctor a c ha hb hc, .ctor b ⟨w, d⟩ rfl rfl rfl⟩
  | rec_ h hl ha hb hc hd hr =>
    obtain ⟨o, a, b⟩ := val h; obtain ⟨os, e, f⟩ := names hl
    obtain ⟨rs, e', f'⟩ := Each.split (R := Rule.Each (Is g) (Is g) (CountIs g)) (Q := Rule.Each (NameTo K p) (ExprTo K p) (Eq (α := Nat))) (hr.mono fun r r' x => by
      obtain ⟨n, h, a, b⟩ := x.ctor
      obtain ⟨t, w, c, d⟩ := x.rhs
      exact ⟨(⟨n, r'.fields, t⟩ : Rule Obj Obj Nat), ⟨a, x.fields, c⟩, ⟨⟨h, b⟩, rfl, ⟨w, d⟩⟩⟩)
    exact ⟨.rec_ o os _ _ _ _ rs _ _, .rec_ a e ha hb hc hd e', .rec_ b f rfl rfl rfl rfl f'⟩

/-- What of a constant doesn't change on its way into its row. -/
theorem Info_.Each.small {N E C N' E' C' : Type} {R : N → N' → Prop} {Q : E → E' → Prop} {S : C → C' → Prop} {V : E → E' → Prop} {i : Info_ N E C} {j : Info_ N' E' C'} (h : i.Each R Q S V j) : (i.Small → j.Small) ∧ (j.value? = none ↔ i.value? = none) := by
  cases h <;> simp [Info_.Small, Info_.value?]

/-- **`Own::constant`: the object of the row is the one that was asked for,** whatever comes behind, once its value has its own row in it. -/
theorem constant_goes (typed : g.Typed) {rounds : Nat} {s s' : Room K I} {c : Child I} {r : Const} {value : Option (Child I)} (h : s.Good g) (e : constant g rounds c s = some (ok ((r, value), s'))) :
    s.Goes g s' ∧ ∀ q : Reader, s'.reader.Le q → (value = none → ConstOk g q K c r) ∧ ∀ v x, value = some v → ExprOk g q K v x → x ≠ NONE → ConstOk g q K c (r.giving (some x)) := by
  unfold constant at e
  step i s1 e1 at e
  obtain ⟨rfl, small, counts, is⟩ := constantIn_is typed e1
  step j s2 e2 at e
  obtain ⟨g1, k1⟩ := mapInfo_goes typed counts h e2
  step r' s3 e3 at e
  obtain ⟨g2, k2⟩ := constRow_goes (k1.small.1 small) g1.good k1.there e3
  obtain ⟨h1, rfl⟩ := W.pure_ok.mp e
  obtain ⟨rfl, rfl⟩ := Prod.mk.injEq .. ▸ h1
  refine ⟨g1.trans g2, fun q le => ?_⟩
  have ok_ : ∀ {T : Child I → Nat → Prop}, i.Each (NameOk g s2.reader K) (ExprOk g s2.reader K) (CountIs g) T j → i.Each (NameOk g q K) (ExprOk g q K) (CountIs g) T j := fun x => by
    have le := g2.reader.trans le
    have v {a : Val (Child I) (Child I)} {b : Val Nat Nat} (x : Val.Each (NameOk g s2.reader K) (ExprOk g s2.reader K) a b) := x.mono le
    cases x with
    | axiom_ h => exact .axiom_ (v h)
    | defn h he hl => exact .defn (v h) he (hl.mono fun _ _ x => x.mono le)
    | thm h he hl => exact .thm (v h) he (hl.mono fun _ _ x => x.mono le)
    | opaque_ h he hl => exact .opaque_ (v h) he (hl.mono fun _ _ x => x.mono le)
    | quot h => exact .quot (v h)
    | induct h ha hb hl hm hc => exact .induct (v h) ha hb (hl.mono fun _ _ x => x.mono le) (hm.mono fun _ _ x => x.mono le) hc
    | ctor h hi ha hb hc => exact .ctor (v h) (hi.mono le) ha hb hc
    | rec_ h hl ha hb hc hd hr => exact .rec_ (v h) (hl.mono fun _ _ x => x.mono le) ha hb hc hd (hr.mono fun _ _ x => ⟨x.ctor.mono le, x.fields, x.rhs.mono le⟩)
  constructor
  · intro none_
    obtain ⟨o, a, b⟩ := info_split ((ok_ k1).without (V := ExprOk g q K) none_)
    exact ⟨_, is o a, .mk ((k2 q le).1 (k1.small.2.mpr none_)) b⟩
  · intro v x some_ vx not
    have its := (ok_ k1).give (V := ExprOk g q K) vx
    rw [Info_.giving_own some_] at its
    obtain ⟨o, a, b⟩ := info_split its
    exact ⟨_, is o a, .mk ((k2 q le).2 x (fun no => by rw [k1.small.2.mp no] at some_; cases some_) not) b⟩

end

end RowsOfAFile
