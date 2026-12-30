import Own.Steps

/-! # Variables that nobody reads but to release them at once -/

namespace Own

def Instr.vars : Instr → List Nat
  | .vdecl _ _ ex => ex.vars
  | .jdecl .. => []
  | .set x _ y => x :: argVar y
  | .setTag x _ | .inc x _ | .dec x _ | .del x => [x]
  | .sset x _ y => [x, y]

def Instr.binds : Instr → Option Nat
  | .vdecl z _ _ => some z
  | _ => none

def frees : Instr → Option Nat
  | .dec y 1 => some y
  | _ => none

mutual
/-- Whether the code reads none of the variables `Z`, but for a release of one right behind its binding. `now`: the variable bound right before. -/
def cleanI (Z : List Nat) (now : Option Nat) : List Instr → Term → Bool
  | [], t => cleanT Z t
  | i :: is, t => ((i.vars.all fun y => !Z.contains y) || (now.isSome && frees i == now)) && cleanI Z i.binds is t
termination_by is t => sizeOf is + sizeOf t
def cleanT (Z : List Nat) : Term → Bool
  | .ret y => (argVar y).all fun y => !Z.contains y
  | .jmp _ ys => (ys.flatMap argVar).all fun y => !Z.contains y
  | .unreachable => true
  | .case x as => !Z.contains x && cleanA Z as
termination_by t => sizeOf t
def cleanA (Z : List Nat) : List Alt → Bool
  | [] => true
  | .ctor _ _ b :: as => cleanB Z b && cleanA Z as
  | .default b :: as => cleanB Z b && cleanA Z as
termination_by as => sizeOf as
def cleanB (Z : List Nat) : Body → Bool
  | .mk is t => cleanI Z none is t
termination_by b => sizeOf b
end

theorem cleanB_mk {Z b} : cleanB Z b = cleanI Z none b.is b.tm := by cases b; simp [cleanB, Body.is, Body.tm]

/-- The same values, but for the variables `Z`; and in the one bound right before, the same, or two that nobody counts. -/
structure Near (Z : List Nat) (now : Option Nat) (H : Heap) (e e' : Env) : Prop where
  rest : ∀ y, Z.contains y = false → e' y = e y
  now : ∀ y, now = some y → e' y = e y ∨ (Uncounted H (e y) ∧ Uncounted H (e' y))

section
variable {P : Prog} {H H1 : Heap} {e e' e1 : Env} {g : Fn} {Z : List Nat} {now : Option Nat} {i : Instr} {is : List Instr} {t : Term} {r : Out}

theorem arg_congr {y : Arg} (h : ∀ x, x ∈ argVar y → e' x = e x) : e'.arg y = e.arg y := by
  cases y with
  | var x => exact h x (List.mem_singleton.2 rfl)
  | erased => rfl

theorem args_congr {ys : List Arg} (h : ∀ x, x ∈ ys.flatMap argVar → e' x = e x) : ys.map e'.arg = ys.map e.arg :=
  List.map_congr_left fun y hy => arg_congr fun x hx => h x (List.mem_flatMap.2 ⟨y, hy, hx⟩)

/-- An expression goes by the variables that it reads. -/
theorem eval_congr {ex} (h : Eval P H e ex r) (hb : r ≠ .bad) (he : ∀ x, x ∈ ex.vars → e' x = e x) : Eval P H e' ex r := by
  have one : ∀ {x v}, x ∈ ex.vars → e x = v → e' x = v := fun hx h => (he _ hx).trans h
  cases h with
  | imm => exact .imm
  | ctor h1 => rw [← args_congr he]; exact .ctor h1
  | frame h1 => rw [← args_congr he]; exact .frame h1
  | reuseNew h1 h2 h3 =>
    rw [← args_congr fun x hx => he x (List.mem_cons_of_mem _ hx)]
    exact .reuseNew (one (List.mem_cons_self ..) h1) h2 h3
  | reuse h1 h2 h3 h4 h5 =>
    have h6 := args_congr fun x hx => he x (List.mem_cons_of_mem _ hx)
    rw [← h6] at h5 ⊢
    exact .reuse (one (List.mem_cons_self ..) h1) h2 h3 h4 h5
  | proj h1 h2 h3 => exact .proj (one (by simp [Expr.vars]) h1) h2 h3
  | projNone h1 h2 h3 => exact .projNone (one (by simp [Expr.vars]) h1) h2 h3
  | projImm h1 => exact .projImm (one (by simp [Expr.vars]) h1)
  | elem h1 h2 h3 h4 =>
    exact .elem (one (by simp [Expr.vars]) h1) h2 ((arg_congr fun x hx => he x (by simp [Expr.vars, hx])).trans h3) h4
  | elemElse h1 h2 h3 h4 =>
    have h5 := arg_congr (e := e) (e' := e') fun x hx => he x (by simp only [Expr.vars, List.mem_append]; exact .inl hx)
    have h6 := arg_congr (e := e) (e' := e') fun x hx => he x (by simp only [Expr.vars, List.mem_append, List.mem_cons]; exact .inr (.inr hx))
    rw [← h5] at h4 ⊢; rw [← h6] at h3
    exact .elemElse (one (by simp [Expr.vars]) h1) h2 h3 h4
  | elemImm h1 => exact .elemImm (one (by simp [Expr.vars]) h1)
  | scalar h1 h2 => exact .scalar (one (by simp [Expr.vars]) h1) h2
  | scalarImm h1 => exact .scalarImm (one (by simp [Expr.vars]) h1)
  | scalarNone h1 => exact .scalarNone (one (by simp [Expr.vars]) h1)
  | const => exact .const
  | interp => exact .interp
  | pap h1 => rw [← args_congr he]; exact .pap h1
  | papOnce => exact .papOnce
  | leaf h1 => exact .leaf h1
  | leafOnce => exact .leafOnce
  | boxed h1 h2 h3 => exact .boxed (one (by simp [Expr.vars]) h1) h2 h3
  | boxedPtr h1 => exact .boxedPtr (one (by simp [Expr.vars]) h1)
  | unbox h1 h2 h3 => exact .unbox (one (by simp [Expr.vars]) h1) h2 h3
  | unboxOther h1 h2 h3 => exact .unboxOther (one (by simp [Expr.vars]) h1) h2 h3
  | unboxImm h1 => exact .unboxImm (one (by simp [Expr.vars]) h1)
  | num => exact .num
  | small h1 => exact .small (one (by simp [Expr.vars]) h1)
  | smallPtr h1 => exact .smallPtr (one (by simp [Expr.vars]) h1)
  | isShared h1 h2 => exact .isShared (one (by simp [Expr.vars]) h1) h2
  | isSharedImm h1 => exact .isSharedImm (one (by simp [Expr.vars]) h1)
  | reuseBad | reuseNone | reuseOther | projDead | elemElseDead | elemDead | scalarDead | papHeld | unboxDead | isSharedDead => exact absurd rfl hb

/-- What nobody counts is released without a trace. -/
theorem drop_nobodys {v H'} (hv : Uncounted H v) : Drop H [v] (some H') ↔ H' = H := by
  constructor
  · intro h
    cases h with
    | imm h => cases h; rfl
    | pers _ _ h => cases h; rfl
    | dec h1 h2 _ => obtain ⟨d, h3, h4⟩ := hv _ rfl; rw [h1] at h3; cases h3; omega
    | free h1 h2 _ => obtain ⟨d, h3, h4⟩ := hv _ rfl; rw [h1] at h3; cases h3; omega
  · intro h; subst h
    cases v with
    | imm n => exact .imm (.nil _)
    | ptr b => obtain ⟨d, h1, h2⟩ := hv b rfl; exact .pers h1 h2 (.nil _)

theorem Near.upd (h : Near Z now H e e') (z v) (H1) : Near Z (some z) H1 (upd e z v) (upd e' z v) where
  rest := fun y hy => by
    by_cases h1 : y = z
    · subst h1; simp
    · rw [upd_ne _ _ h1, upd_ne _ _ h1]; exact h.rest y hy
  now := fun y hy => by cases hy; left; simp

theorem Near.none (h : Near Z now H e e') (H1) : Near Z none H1 e e' := ⟨h.rest, fun _ h => by cases h⟩

theorem Near.bindAll : ∀ {ps : List Param} {vs : List V} {e e' : Env}, (∀ y, Z.contains y = false → e' y = e y) →
    ∀ y, Z.contains y = false → bindAll e' ps vs y = bindAll e ps vs y
  | [], _, _, _, h => by simpa [Own.bindAll] using h
  | p :: ps, [], _, _, h => by simpa [Own.bindAll] using h
  | p :: ps, v :: vs, e, e', h => by
    simp only [Own.bindAll]
    refine Near.bindAll fun y hy => ?_
    by_cases h1 : y = p.x
    · subst h1; simp
    · rw [upd_ne _ _ h1, upd_ne _ _ h1]; exact h y hy

theorem clean_vars {ys : List Nat} (h : (ys.all fun y => !Z.contains y) = true) (hn : Near Z now H e e') : ∀ x, x ∈ ys → e' x = e x := fun x hx =>
  hn.rest x (by simpa using List.all_eq_true.1 h x hx)

variable {R : Nat → String → Heap → List V → Out → Prop}

/-- An instruction whose variables hold the same does the same. -/
theorem Onwards.congr {m} (h : Onwards P R m H e i H1 e1) (he : ∀ x, x ∈ i.vars → e' x = e x) (hn : Near Z now H e e') :
    ∃ e1', Onwards P R m H e' i H1 e1' ∧ ∀ H2, Near Z i.binds H2 e1 e1' := by
  have one : ∀ {x v}, x ∈ i.vars → e x = v → e' x = v := fun hx h => (he _ hx).trans h
  cases h with
  | bind h1 h2 => exact ⟨_, .bind (eval_congr h1 (by simp) he) h2, fun _ => hn.upd ..⟩
  | call h1 h2 => exact ⟨_, .call (by rw [args_congr he]; exact h1) h2, fun _ => hn.upd ..⟩
  | @apply _ _ x o y ys H' v h1 h2 =>
    refine ⟨_, .apply ?_ h2, fun _ => hn.upd ..⟩
    rw [args_congr (ys := Arg.var y :: ys) (e := e) fun x hx => he x (by simpa [Instr.vars, Expr.vars, argVar] using hx)]; exact h1
  | jdecl => exact ⟨_, .jdecl, fun _ => hn.none _⟩
  | set h1 h2 h3 h4 =>
    rw [← arg_congr fun x hx => he x (List.mem_cons_of_mem _ hx)]
    exact ⟨_, .set (one (List.mem_cons_self ..) h1) h2 h3 h4, fun _ => hn.none _⟩
  | setTag h1 h2 h3 => exact ⟨_, .setTag (one (by simp [Instr.vars]) h1) h2 h3, fun _ => hn.none _⟩
  | sset h1 h2 h3 h4 h5 => exact ⟨_, .sset (one (by simp [Instr.vars]) h1) h2 h3 (one (by simp [Instr.vars]) h4) h5, fun _ => hn.none _⟩
  | incImm h1 => exact ⟨_, .incImm (one (by simp [Instr.vars]) h1), fun _ => hn.none _⟩
  | incPers h1 h2 h3 => exact ⟨_, .incPers (one (by simp [Instr.vars]) h1) h2 h3, fun _ => hn.none _⟩
  | inc h1 h2 h3 => exact ⟨_, .inc (one (by simp [Instr.vars]) h1) h2 h3, fun _ => hn.none _⟩
  | dec h1 => exact ⟨_, .dec (by rw [he _ (by simp [Instr.vars])]; exact h1), fun _ => hn.none _⟩
  | delImm h1 => exact ⟨_, .delImm (one (by simp [Instr.vars]) h1), fun _ => hn.none _⟩
  | del h1 h2 h3 => exact ⟨_, .del (one (by simp [Instr.vars]) h1) h2 h3, fun _ => hn.none _⟩

theorem Halts.congr {n} (h : Halts P R n H e i r) (he : ∀ x, x ∈ i.vars → e' x = e x) : Halts P R n H e' i r := by
  have one : ∀ {x v}, x ∈ i.vars → e x = v → e' x = v := fun hx h => (he _ hx).trans h
  cases h with
  | stop => exact .stop
  | confused h1 => exact .confused (eval_congr h1 (by simp) he)
  | mistyped h1 h2 => exact .mistyped (eval_congr h1 (by simp) he) h2
  | callConfused h1 => exact .callConfused (by rw [args_congr he]; exact h1)
  | callMore h1 => exact .callMore (by rw [args_congr he]; exact h1)
  | callMistyped h1 h2 => exact .callMistyped (by rw [args_congr he]; exact h1) h2
  | @applyMistyped _ _ x y ys H' v h1 h2 =>
    refine .applyMistyped (H' := H') ?_ h2
    rw [args_congr (ys := Arg.var y :: ys) (e := e) fun x hx => he x (by simpa [Instr.vars, Expr.vars, argVar] using hx)]; exact h1
  | setConfused h1 => exact .setConfused fun a c h2 h3 => h1 a c ((he _ (by simp [Instr.vars])).symm.trans h2) h3
  | setTagImm h1 => exact .setTagImm (one (by simp [Instr.vars]) h1)
  | ssetConfused h1 => exact .ssetConfused (one (by simp [Instr.vars]) h1)
  | ssetImm h1 => exact .ssetImm (one (by simp [Instr.vars]) h1)

theorem frees_some {y} (h : frees i = some y) : i = .dec y 1 := by
  unfold frees at h; split at h
  · cases h; rfl
  · cases h

/-- An instruction of clean code does the same, whatever the variables `Z` hold. -/
theorem Onwards.clean {m} (h : Onwards P R m H e i H1 e1) (hc : ((i.vars.all fun y => !Z.contains y) || (now.isSome && frees i == now)) = true) (hn : Near Z now H e e') :
    ∃ e1', Onwards P R m H e' i H1 e1' ∧ ∀ H2, Near Z i.binds H2 e1 e1' := by
  rcases Bool.or_eq_true_iff.1 hc with h1 | h1
  · exact h.congr (clean_vars h1 hn) hn
  · simp only [Bool.and_eq_true, beq_iff_eq, Option.isSome_iff_exists] at h1
    obtain ⟨⟨y, h2⟩, h3⟩ := h1
    have := frees_some (h3.trans h2); subst this
    rcases hn.now y h2 with h4 | ⟨h4, h5⟩
    · exact h.congr (fun x hx => by cases List.mem_singleton.1 hx; exact h4) hn
    · cases h with
      | dec h6 =>
        have := (drop_nobodys h4).1 h6; subst this
        exact ⟨_, .dec ((drop_nobodys h5).2 rfl), fun _ => hn.none _⟩

theorem Halts.clean {n} (h : Halts P R n H e i r) (hc : ((i.vars.all fun y => !Z.contains y) || (now.isSome && frees i == now)) = true) (hn : Near Z now H e e') :
    Halts P R n H e' i r := by
  rcases Bool.or_eq_true_iff.1 hc with h1 | h1
  · exact h.congr (clean_vars h1 hn)
  · simp only [Bool.and_eq_true, beq_iff_eq, Option.isSome_iff_exists] at h1
    obtain ⟨⟨y, h2⟩, h3⟩ := h1
    have := frees_some (h3.trans h2); subst this
    cases h; exact .stop

theorem cleanA_mem : ∀ {as : List Alt}, cleanA Z as = true → (∀ k r b, Alt.ctor k r b ∈ as → cleanB Z b = true) ∧ ∀ b, Alt.default b ∈ as → cleanB Z b = true
  | [], _ => ⟨fun _ _ _ h => (by cases h), fun _ h => (by cases h)⟩
  | .ctor k r b :: as, h => by
    simp only [cleanA, Bool.and_eq_true] at h
    obtain ⟨h1, h2⟩ := cleanA_mem h.2
    exact ⟨fun k r b hm => (List.mem_cons.1 hm).elim (fun e => by cases e; exact h.1) (h1 k r b), fun b hm => (List.mem_cons.1 hm).elim (fun e => by cases e) (h2 b)⟩
  | .default b :: as, h => by
    simp only [cleanA, Bool.and_eq_true] at h
    obtain ⟨h1, h2⟩ := cleanA_mem h.2
    exact ⟨fun k r b hm => (List.mem_cons.1 hm).elim (fun e => by cases e) (h1 k r b), fun b hm => (List.mem_cons.1 hm).elim (fun e => by cases e; exact h.1) (h2 b)⟩

theorem Alt.size_ctor {k r b} : ∀ {as : List Alt}, Alt.ctor k r b ∈ as → sizeOf b < sizeOf as
  | a :: as, h => by
    rcases List.mem_cons.1 h with e | h
    · subst e; simp only [List.cons.sizeOf_spec, Alt.ctor.sizeOf_spec]; omega
    · have := Alt.size_ctor h; simp only [List.cons.sizeOf_spec]; omega
theorem Alt.size_default {b} : ∀ {as : List Alt}, Alt.default b ∈ as → sizeOf b < sizeOf as
  | a :: as, h => by
    rcases List.mem_cons.1 h with e | h
    · subst e; simp only [List.cons.sizeOf_spec, Alt.default.sizeOf_spec]; omega
    · have := Alt.size_default h; simp only [List.cons.sizeOf_spec]; omega
theorem Body.size (b : Body) : sizeOf b.is + sizeOf b.tm < sizeOf b := by cases b; simp only [Body.is, Body.tm, Body.mk.sizeOf_spec]; omega

/-- **What nobody reads.** A run does the same, whatever the variables hold that its code doesn't read but to release what nobody counts. -/
theorem forget (hz : ∀ b, b ∈ blocksB g.body → cleanB Z b.body = true) {n : Nat} {H : Heap} {e e' : Env} {now : Option Nat} {is : List Instr} {t : Term} {r : Out}
    (h : Run P n (.code g H e is t) r) (hb : r ≠ .bad) (hc : cleanI Z now is t = true) (hn : Near Z now H e e') : Run P n (.code g H e' is t) r := by
  match is with
  | i :: is =>
    simp only [cleanI, Bool.and_eq_true] at hc
    rcases run_first h hb with ⟨m, n', H1, e1, h1, h2, h3⟩ | h1
    · obtain ⟨e1', h4, h5⟩ := h2.clean hc.1 hn
      subst h1; exact h4.run (forget hz h3 hb hc.2 (h5 _))
    · exact (h1.clean hc.1 hn).run
  | [] =>
    simp only [cleanI] at hc
    match ht : t with
    | .ret y =>
      simp only [cleanT] at hc
      have he := arg_congr (clean_vars hc hn)
      cases h with
      | stop => exact .stop
      | ret h1 => rw [← he] at h1 ⊢; exact .ret h1
      | retConfused h1 h2 => rw [← he] at h1; exact .retConfused h1 h2
    | .unreachable => cases h with
      | stop => exact .stop
      | unreachable => exact .unreachable
    | .jmp j ys =>
      simp only [cleanT] at hc
      have he := args_congr (clean_vars hc hn)
      cases h with
      | stop => exact .stop
      | @jmp n _ _ _ _ _ b _ h1 h2 h3 =>
        refine .jmp h1 h2 ?_
        rw [he]
        exact forget hz h3 hb (by rw [← cleanB_mk]; exact hz b (List.mem_of_find?_eq_some h1)) ⟨Near.bindAll hn.rest, fun _ h => by cases h⟩
      | lost h1 => exact .lost h1
    | .case x as =>
      simp only [cleanT, Bool.and_eq_true, Bool.not_eq_true'] at hc
      have he := hn.rest x hc.1
      obtain ⟨h5, h6⟩ := cleanA_mem hc.2
      have hs : sizeOf as < sizeOf t := by rw [ht]; simp only [Term.case.sizeOf_spec]; omega
      cases h with
      | stop => exact .stop
      | caseBad => exact absurd rfl hb
      | @caseCtor _ _ _ _ _ _ p k b _ h1 h2 h3 =>
        have hm := (pick_ctor h2).2
        have := Alt.size_ctor hm; have := Body.size b
        exact .caseCtor (by rw [he]; exact h1) h2 (forget hz h3 hb (by rw [← cleanB_mk]; exact h5 _ _ _ hm) (hn.none H))
      | @caseDefault _ _ _ _ _ _ k p b _ h1 h2 h3 =>
        have hm := pick_default h2
        have := Alt.size_default hm; have := Body.size b
        exact .caseDefault (p := p) (by rw [he]; exact h1) h2 (forget hz h3 hb (by rw [← cleanB_mk]; exact h6 _ hm) (hn.none H))
      | caseNone h1 h2 => exact .caseNone (by rw [he]; exact h1) h2
      | caseKind h1 h2 h3 => exact .caseKind (by rw [he]; exact h1) h2 h3
termination_by (n, sizeOf is + sizeOf t)
decreasing_by
  all_goals simp_wf
  all_goals first
    | (subst_vars; omega)
    | omega

end

end Own
