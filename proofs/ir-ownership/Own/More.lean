import Own.Frame
import Own.Total

/-! # Code does the same where there are more objects -/

namespace Own

/-- The objects of both, where `E` has none that `H` has. -/
def Heap.and (H E : Heap) : Heap := fun a => match H a with | some c => some c | none => E a

/-- No object below `B`. -/
def Above (B : Nat) (E : Heap) : Prop := ∀ a, a < B → E a = none

/-- What code compiled elsewhere does, it does where there are more objects, too; and it leaves no more objects than there's room for. -/
structure Wide (w : World) : Prop where
  extern : ∀ {f H vs H1 v}, w.extern f H vs H1 v → Bounded H → Bounded H1 ∧ ∃ B, ∀ E, Above B E → w.extern f (H.and E) vs (H1.and E) v
  apply : ∀ {H vs H1 v}, w.apply H vs H1 v → Bounded H → Bounded H1 ∧ ∃ B, ∀ E, Above B E → w.apply (H.and E) vs (H1.and E) v

theorem Above.mono {B B' E} (h : Above B' E) (hle : B ≤ B') : Above B E := fun a ha => h a (Nat.lt_of_lt_of_le ha hle)

def Out.and : Out → Heap → Out
  | .ok H v, E => .ok (H.and E) v
  | r, _ => r

section
variable {P : Prog} {H H' E : Heap} {a : Nat} {c : Cell}

theorem Heap.and_some (h : H a = some c) : (H.and E) a = some c := by simp [Heap.and, h]
theorem Heap.and_none (h : H a = none) : (H.and E) a = E a := by simp [Heap.and, h]
theorem Heap.and_set (c) : (H.set a (some c)).and E = (H.and E).set a (some c) := by
  funext b; by_cases h : b = a <;> simp [Heap.and, Heap.set, h]
theorem Heap.and_del (h : E a = none) : (H.set a none).and E = (H.and E).set a none := by
  funext b; by_cases e : b = a
  · subst e; simp [Heap.and, h]
  · simp [Heap.and, Heap.set, e]

theorem drop_more {vs r} (h : Drop H vs r) : ∀ {H'}, r = some H' → (∀ a c, H a = some c → E a = none) → Drop (H.and E) vs (some (H'.and E)) := by
  induction h with
  | nil => intro H' e _; cases e; exact .nil _
  | imm _ ih => intro H' e hE; exact .imm (ih e hE)
  | dead _ => intro H' e; cases e
  | pers ha h0 _ ih => intro H' e hE; exact .pers (Heap.and_some ha) h0 (ih e hE)
  | @dec H a vs c k r ha hk _ ih =>
    intro H' e hE
    refine .dec (Heap.and_some ha) hk ?_
    rw [← Heap.and_set]
    exact ih e fun b d hb => by
      by_cases e1 : b = a
      · subst e1; exact hE b c ha
      · rw [Heap.set_ne _ _ e1] at hb; exact hE b d hb
  | @free H a vs c r ha hk _ ih =>
    intro H' e hE
    refine .free (Heap.and_some ha) hk ?_
    rw [← Heap.and_del (hE a c ha)]
    exact ih e fun b d hb => by
      by_cases e1 : b = a
      · subst e1; simp at hb
      · rw [Heap.set_ne _ _ e1] at hb; exact hE b d hb

theorem tagOf_more {v t} (h : tagOf H v = some t) : tagOf (H.and E) v = some t := by
  cases v with
  | imm n => exact h
  | ptr a =>
    simp only [tagOf, Option.map_eq_some_iff] at h ⊢
    obtain ⟨c, h1, h2⟩ := h; exact ⟨c, Heap.and_some h1, h2⟩

/-- An expression's result, where its new object's address isn't one of `E`'s. -/
theorem eval_more {e ex r} (h : Eval P H e ex r) (hb : r ≠ .bad) : ∃ B, ∀ E, Above B E → Eval P (H.and E) e ex (r.and E) := by
  have new : ∀ {a : Nat} {c} {ex v}, H a = none → (∀ E : Heap, (H.and E) a = none → Eval P (H.and E) e ex (.ok ((H.and E).set a (some c)) v)) →
      ∃ B, ∀ E, Above B E → Eval P (H.and E) e ex ((Out.ok (H.set a (some c)) v).and E) := fun {a c ex v} ha h =>
    ⟨a + 1, fun E hE => by simp only [Out.and, Heap.and_set]; exact h E (by rw [Heap.and_none ha]; exact hE a (Nat.lt_succ_self a))⟩
  cases h with
  | imm => exact ⟨0, fun _ _ => .imm⟩
  | ctor ha => exact new ha fun _ h => .ctor h
  | frame ha => exact new ha fun _ h => .frame h
  | reuseNew h1 h2 ha => exact new ha fun _ h => .reuseNew h1 h2 h
  | reuse h1 h2 h3 h4 h5 => exact ⟨0, fun E _ => by simp only [Out.and, Heap.and_set]; exact .reuse h1 (Heap.and_some h2) h3 h4 h5⟩
  | proj h1 h2 h3 => exact ⟨0, fun _ _ => .proj h1 (Heap.and_some h2) h3⟩
  | projNone h1 h2 h3 => exact ⟨0, fun _ _ => .projNone h1 (Heap.and_some h2) h3⟩
  | projImm h1 => exact ⟨0, fun _ _ => .projImm h1⟩
  | elem h1 h2 h3 h4 => exact ⟨0, fun _ _ => .elem h1 (Heap.and_some h2) h3 h4⟩
  | elemElse h1 h2 h3 h4 =>
    refine ⟨0, fun E _ => .elemElse h1 (Heap.and_some h2) h3 ?_⟩
    generalize e.arg _ = v at h4
    cases v with
    | imm n => simp only [oneMore] at h4 ⊢; cases h4; rfl
    | ptr b =>
      simp only [oneMore, Option.map_eq_some_iff] at h4 ⊢
      obtain ⟨k, h5, h6⟩ := h4
      refine ⟨k, Heap.and_some h5, ?_⟩
      subst h6; split
      · rfl
      · rw [Heap.and_set]
  | elemImm h1 => exact ⟨0, fun _ _ => .elemImm h1⟩
  | scalar h1 h2 => exact ⟨0, fun _ _ => .scalar h1 (Heap.and_some h2)⟩
  | scalarImm h1 => exact ⟨0, fun _ _ => .scalarImm h1⟩
  | scalarNone h1 => exact ⟨0, fun _ _ => .scalarNone h1⟩
  | const => exact ⟨0, fun _ _ => .const⟩
  | interp => exact ⟨0, fun _ _ => .interp⟩
  | pap ha => exact new ha fun _ h => .pap h
  | papOnce => exact ⟨0, fun _ _ => .papOnce⟩
  | leaf ha => exact new ha fun _ h => .leaf h
  | leafOnce => exact ⟨0, fun _ _ => .leafOnce⟩
  | boxed h1 ha h2 => exact new ha fun _ h => .boxed h1 h h2
  | boxedPtr h1 => exact ⟨0, fun _ _ => .boxedPtr h1⟩
  | unbox h1 h2 h3 => exact ⟨0, fun _ _ => .unbox h1 (Heap.and_some h2) h3⟩
  | unboxOther h1 h2 h3 => exact ⟨0, fun _ _ => .unboxOther h1 (Heap.and_some h2) h3⟩
  | unboxImm h1 => exact ⟨0, fun _ _ => .unboxImm h1⟩
  | num => exact ⟨0, fun _ _ => .num⟩
  | small h1 => exact ⟨0, fun _ _ => .small h1⟩
  | smallPtr h1 => exact ⟨0, fun _ _ => .smallPtr h1⟩
  | isShared h1 h2 => exact ⟨0, fun _ _ => .isShared h1 (Heap.and_some h2)⟩
  | isSharedImm h1 => exact ⟨0, fun _ _ => .isSharedImm h1⟩
  | reuseBad | reuseNone | reuseOther | projDead | elemElseDead | elemDead | scalarDead | papHeld | unboxDead | isSharedDead => exact absurd rfl hb

def Conf.and : Conf → Heap → Conf
  | .code g H e is t, E => .code g (H.and E) e is t
  | .call f H vs, E => .call f (H.and E) vs

/-- The heap that a run begins with. -/
def Conf.heap : Conf → Heap
  | .code _ H _ _ _ => H
  | .call _ H _ => H

theorem Bounded.of_sub {H H'} (h : Bounded H) (hs : ∀ {b y}, H' b = some y → ∃ x, H b = some x) : Bounded H' := by
  obtain ⟨top, h⟩ := h
  refine ⟨top, fun b hb => ?_⟩
  cases h1 : H' b with
  | none => rfl
  | some y => obtain ⟨x, h2⟩ := hs h1; rw [h b hb] at h2; cases h2

theorem Drop.sub {vs r} (h : Drop H vs r) : ∀ {H'}, r = some H' → ∀ {b y}, H' b = some y → ∃ x, H b = some x := by
  induction h with
  | nil H => intro H' e b y hb; cases e; exact ⟨y, hb⟩
  | imm _ ih => intro H' e b y hb; exact ih e hb
  | dead _ => intro H' e; cases e
  | pers _ _ _ ih => intro H' e b y hb; exact ih e hb
  | @dec H a vs c k r ha _ _ ih | @free H a vs c r ha _ _ ih =>
    intro H' e b y hb
    obtain ⟨x, h1⟩ := ih e hb
    by_cases e' : b = a
    · subst e'; exact ⟨c, ha⟩
    · rw [Heap.set_ne _ _ e'] at h1; exact ⟨x, h1⟩

theorem Eval.bounded {e ex r} (h : Eval P H e ex r) (hB : Bounded H) {v} (hr : r = .ok H' v) : Bounded H' := by
  cases h with
  | @elemElse d x i a c H1 _ _ _ h4 =>
    cases hr
    generalize e.arg _ = v at h4
    cases v with
    | imm n => cases h4; exact hB
    | ptr b =>
      simp only [oneMore, Option.map_eq_some_iff] at h4
      obtain ⟨k, _, h6⟩ := h4
      subst h6; split
      · exact hB
      · exact hB.set _ _
  | _ => cases hr <;> first | exact hB | exact hB.set _ _

theorem far2 {X Y Z : Heap → Prop} (h1 : ∃ B, ∀ E, Above B E → X E) (h2 : ∃ B, ∀ E, Above B E → Y E) (h : ∀ E, X E → Y E → Z E) :
    ∃ B, ∀ E, Above B E → Z E := by
  obtain ⟨B1, h1⟩ := h1
  obtain ⟨B2, h2⟩ := h2
  exact ⟨max B1 B2, fun E hE => h E (h1 E (hE.mono (Nat.le_max_left ..))) (h2 E (hE.mono (Nat.le_max_right ..)))⟩

theorem far1 {X Z : Heap → Prop} (h1 : ∃ B, ∀ E, Above B E → X E) (h : ∀ E, X E → Z E) : ∃ B, ∀ E, Above B E → Z E :=
  far2 h1 ⟨0, fun _ _ => trivial⟩ fun E h1 (_ : True) => h E h1

theorem Bounded.above (h : Bounded H) : ∃ B, ∀ E, Above B E → ∀ a c, H a = some c → E a = none := by
  obtain ⟨top, h⟩ := h
  refine ⟨top, fun E hE a c ha => hE a ?_⟩
  rcases Nat.lt_or_ge a top with h1 | h1
  · exact h1
  · rw [h a h1] at ha; cases ha

/-- **More objects.** A run does the same where there are more objects than in its heap, if they are far enough up. -/
theorem more (hw : Wide P.toWorld) {n cf r} (h : Run P n cf r) : r ≠ .bad → Bounded cf.heap →
    (∀ H' v, r = .ok H' v → Bounded H') ∧ ∃ B, ∀ E, Above B E → Run P n (cf.and E) (r.and E) := by
  have no : ∀ {r : Out}, (∀ H' v, r ≠ .ok H' v) → ∀ H' v, r = .ok H' v → Bounded H' := fun h H' v e => absurd e (h H' v)
  have at0 : ∀ {X : Heap → Prop}, (∀ E, X E) → ∃ B, ∀ E, Above B E → X E := fun h => ⟨0, fun E _ => h E⟩
  induction h with
  | stop => exact fun _ _ => ⟨no (by simp), at0 fun _ => .stop⟩
  | fn h1 h2 h3 _ ih => intro hb hB; exact ⟨(ih hb hB).1, far1 (ih hb hB).2 fun _ h => .fn h1 h2 h3 h⟩
  | dangling | unheld | bad | callBad | applyDangling | setBad | setTagBad | ssetBad | incBad | decBad | delBad | caseBad => exact fun h => absurd rfl h
  | misgiven h1 => exact fun _ _ => ⟨no (by simp), at0 fun _ => .misgiven h1⟩
  | miscounted h1 => exact fun _ _ => ⟨no (by simp), at0 fun _ => .miscounted h1⟩
  | extern h1 h2 h3 h4 h5 =>
    intro _ hB
    obtain ⟨h6, h7⟩ := hw.extern h5 hB
    exact ⟨fun _ _ e => by cases e; exact h6, far1 h7 fun _ h => .extern h1 h2 h3 (fun a ha => by
      obtain ⟨c, h8, h9⟩ := h4 a ha; exact ⟨c, Heap.and_some h8, h9⟩) h⟩
  | confused h1 => intro _ _; exact ⟨no (by simp), far1 (eval_more h1 (by simp)) fun _ h => .confused h⟩
  | bind h1 h2 _ ih =>
    intro hb hB
    obtain ⟨h3, h4⟩ := ih hb (h1.bounded hB rfl)
    exact ⟨h3, far2 (eval_more h1 (by simp)) h4 fun _ h5 h6 => .bind h5 h2 h6⟩
  | callConfused _ ih => intro _ hB; exact ⟨no (by simp), far1 (ih (by simp) hB).2 fun _ h => .callConfused h⟩
  | callMore _ ih => intro _ hB; exact ⟨no (by simp), far1 (ih (by simp) hB).2 fun _ h => .callMore h⟩
  | call _ h2 _ ih1 ih2 =>
    intro hb hB
    obtain ⟨h3, h4⟩ := ih1 (by simp) hB
    obtain ⟨h5, h6⟩ := ih2 hb (h3 _ _ rfl)
    exact ⟨h5, far2 h4 h6 fun _ h7 h8 => .call h7 h2 h8⟩
  | callMistyped _ h2 ih => intro _ hB; exact ⟨no (by simp), far1 (ih (by simp) hB).2 fun _ h => .callMistyped h h2⟩
  | apply h1 h2 _ ih =>
    intro hb hB
    obtain ⟨h3, h4⟩ := hw.apply h1 hB
    obtain ⟨h5, h6⟩ := ih hb h3
    exact ⟨h5, far2 h4 h6 fun _ h7 h8 => .apply h7 h2 h8⟩
  | applyMistyped h1 h2 => intro _ hB; exact ⟨no (by simp), far1 (hw.apply h1 hB).2 fun _ h => .applyMistyped h h2⟩
  | mistyped h1 h2 => intro _ _; exact ⟨no (by simp), far1 (eval_more h1 (by simp)) fun _ h => .mistyped h h2⟩
  | jdecl _ ih => intro hb hB; exact ⟨(ih hb hB).1, far1 (ih hb hB).2 fun _ h => .jdecl h⟩
  | set h1 h2 h3 h4 _ ih =>
    intro hb hB
    obtain ⟨h5, h6⟩ := ih hb (hB.set _ _)
    exact ⟨h5, far1 h6 fun E h => .set h1 (Heap.and_some h2) h3 h4 (by simpa only [Conf.and, Heap.and_set] using h)⟩
  | @setConfused fn H e x i y is t h1 =>
    intro _ _
    refine ⟨no (by simp), ?_⟩
    cases hx : e x with
    | imm n => exact at0 fun _ => .setConfused fun a c h => by rw [hx] at h; cases h
    | ptr a =>
      refine ⟨a + 1, fun E hE => .setConfused fun b c h2 h3 => ?_⟩
      rw [hx] at h2; cases h2
      cases h4 : H a with
      | some d => rw [Heap.and_some h4] at h3; cases h3; exact h1 a _ hx h4
      | none => rw [Heap.and_none h4, hE a (Nat.lt_succ_self a)] at h3; cases h3
  | setTag h1 h2 h3 _ ih =>
    intro hb hB
    obtain ⟨h5, h6⟩ := ih hb (hB.set _ _)
    exact ⟨h5, far1 h6 fun E h => .setTag h1 (Heap.and_some h2) h3 (by simpa only [Conf.and, Heap.and_set] using h)⟩
  | setTagImm h1 => exact fun _ _ => ⟨no (by simp), at0 fun _ => .setTagImm h1⟩
  | sset h1 h2 h3 h4 h5 _ ih =>
    intro hb hB
    obtain ⟨h6, h7⟩ := ih hb (hB.set _ _)
    exact ⟨h6, far1 h7 fun E h => .sset h1 (Heap.and_some h2) h3 h4 h5 (by simpa only [Conf.and, Heap.and_set] using h)⟩
  | ssetConfused h1 => exact fun _ _ => ⟨no (by simp), at0 fun _ => .ssetConfused h1⟩
  | ssetImm h1 => exact fun _ _ => ⟨no (by simp), at0 fun _ => .ssetImm h1⟩
  | incImm h1 _ ih => intro hb hB; exact ⟨(ih hb hB).1, far1 (ih hb hB).2 fun _ h => .incImm h1 h⟩
  | incPers h1 h2 h3 _ ih => intro hb hB; exact ⟨(ih hb hB).1, far1 (ih hb hB).2 fun _ h => .incPers h1 (Heap.and_some h2) h3 h⟩
  | inc h1 h2 h3 _ ih =>
    intro hb hB
    obtain ⟨h5, h6⟩ := ih hb (hB.set _ _)
    exact ⟨h5, far1 h6 fun E h => .inc h1 (Heap.and_some h2) h3 (by simpa only [Conf.and, Heap.and_set] using h)⟩
  | dec h1 _ ih =>
    intro hb hB
    obtain ⟨h5, h6⟩ := ih hb (hB.of_sub (h1.sub rfl))
    exact ⟨h5, far2 hB.above h6 fun E h7 h8 => .dec (drop_more h1 rfl h7) h8⟩
  | delImm h1 _ ih => intro hb hB; exact ⟨(ih hb hB).1, far1 (ih hb hB).2 fun _ h => .delImm h1 h⟩
  | del h1 h2 h3 _ ih =>
    intro hb hB
    obtain ⟨h5, h6⟩ := ih hb (hB.set _ _)
    exact ⟨h5, far2 hB.above h6 fun E h7 h8 => .del h1 (Heap.and_some h2) h3 (by simpa only [Conf.and, Heap.and_del (h7 _ _ h2)] using h8)⟩
  | ret h1 => intro _ hB; exact ⟨fun _ _ e => by cases e; exact hB, at0 fun _ => .ret h1⟩
  | retConfused h1 h2 => exact fun _ _ => ⟨no (by simp), at0 fun _ => .retConfused h1 h2⟩
  | unreachable => exact fun _ _ => ⟨no (by simp), at0 fun _ => .unreachable⟩
  | jmp h1 h2 _ ih => intro hb hB; exact ⟨(ih hb hB).1, far1 (ih hb hB).2 fun _ h => .jmp h1 h2 h⟩
  | lost h1 => exact fun _ _ => ⟨no (by simp), at0 fun _ => .lost h1⟩
  | caseCtor h1 h2 _ ih => intro hb hB; exact ⟨(ih hb hB).1, far1 (ih hb hB).2 fun _ h => .caseCtor (tagOf_more h1) h2 h⟩
  | caseDefault h1 h2 _ ih => intro hb hB; exact ⟨(ih hb hB).1, far1 (ih hb hB).2 fun _ h => .caseDefault (tagOf_more h1) h2 h⟩
  | caseNone h1 h2 => exact fun _ _ => ⟨no (by simp), at0 fun _ => .caseNone (tagOf_more h1) h2⟩
  | caseKind h1 h2 h3 => exact fun _ _ => ⟨no (by simp), at0 fun _ => .caseKind (tagOf_more h1) h2 h3⟩

end

end Own
