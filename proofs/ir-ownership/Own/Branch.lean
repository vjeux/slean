import Own.Fit

/-! # Branches and ends of both -/

namespace Own

section
variable {P Q : Prog} {H Hv H' : Heap} {F : Nat → List V} {top : Nat} {W : Outside} {α : Nat → V} {e e' : Env} {s : Two}

theorem tagOf_waits {wait v} (h : Waits α wait Hv H') : tagOf H' v = tagOf Hv v := by
  cases v with
  | imm n => rfl
  | ptr a =>
    rcases h a with ⟨h1, h2⟩ | ⟨c, fs, h1, h2, _⟩
    · simp only [tagOf, h1, h2]
    · simp only [tagOf, h1, h2, Option.map_some]

theorem lendOne_len {p w} : (lendOne p w).objs.length = p.objs.length := by
  unfold lendOne; split
  · simp only; split
    · rfl
    · simp
  · rfl

theorem openObj_len {p s} : (openObj p s).objs.length = p.objs.length := by
  have : ∀ (ks : List (Nat × Val)) (p : St), (ks.foldl (fun p k => lendOne p k.2) p).objs.length = p.objs.length := by
    intro ks; induction ks with
    | nil => intro p; rfl
    | cons k ks ih => intro p; simp only [List.foldl_cons]; rw [ih, lendOne_len]
  simp [openObj, this]

theorem enter_len' {p q : St} {x w names k} (h : enter p x w names (some k) = .ok (some q)) : q.objs.length = p.objs.length := by
  obtain ⟨k, r⟩ := k
  have key : ∀ {b : Prop} [Decidable b] {o1 o2 : Option St}, (Except.ok (if b then o1 else o2) : R _) = .ok (some q) →
      (o1 = some q → q.objs.length = p.objs.length) → (o2 = some q → q.objs.length = p.objs.length) → q.objs.length = p.objs.length := by
    intro b _ o1 o2 h h1 h2
    split at h
    · exact h1 (Except.ok.inj h)
    · exact h2 (Except.ok.inj h)
  have no : (none : Option St) = some q → q.objs.length = p.objs.length := fun h => by cases h
  have yes : ∀ {q1 : St}, q1.objs.length = p.objs.length → some q1 = some q → q.objs.length = p.objs.length := fun h h1 => by cases h1; exact h
  cases w with
  | gone => simp [enter] at h
  | imm n =>
    cases n with
    | none => simp only [enter] at h; exact key h no (yes (by simp))
    | some n => simp only [enter] at h; exact key h (yes rfl) no
  | flag t =>
    simp only [enter] at h
    split at h
    · cases h
    · split at h
      · exact yes (by simp) (Except.ok.inj h)
      · split at h
        · exact yes (by simp) (Except.ok.inj h)
        · split at h
          · cases h
          · split at h
            · split at h
              · exact yes (by simp [openObj_len]) (Except.ok.inj h)
              · cases h
            · exact yes (by simp) (Except.ok.inj h)
  | ref t =>
    simp only [enter] at h
    split at h
    · cases h
    · split at h
      · split at h
        · exact key h (yes rfl) no
        · exact key h no (yes (by simp))
      · split at h
        · exact key h (yes rfl) no
        · split at h
          · exact yes (by simp) (Except.ok.inj h)
          · split at h
            · cases h
            · exact yes (by simp) (Except.ok.inj h)

theorem enter_len {p q : St} {x w names k} (h : enter p x w names k = .ok (some q)) : q.objs.length = p.objs.length := by
  cases k with
  | some k => exact enter_len' h
  | none =>
    have key : ∀ {b : Prop} [Decidable b], (Except.ok (if b then none else some p) : R _) = .ok (some q) → q.objs.length = p.objs.length := by
      intro b _ h
      split at h
      · cases h
      · cases h; rfl
    cases w with
    | gone => simp [enter] at h
    | imm n =>
      cases n with
      | none => simp only [enter] at h; cases h; rfl
      | some n => simp only [enter] at h; exact key h
    | flag t =>
      rw [enter] at h
      split at h
      · cases h
      · split at h
        · exact enter_len' h
        · cases h; rfl
    | ref t =>
      simp only [enter] at h
      split at h
      · cases h
      · split at h
        · exact key h
        · cases h; rfl

/-- Both enter a branch. -/
theorem enter_both (hr : Rel P s H Hv H' e e' F top W α) {q : St} {F1 s1} (h1 : Sat P Hv F1 top W [] α e q)
    (hl : q.objs.length = s.p.objs.length) (h2 : s.after q = .ok s1) : RelX P s1 H H' e e' := by
  obtain ⟨e1, ho⟩ := after_ok' h2
  subst e1
  exact ⟨Hv, F1, top, W, α, Rel.next h1 (hr.names.sub (Nat.le_of_eq hl.symm) fun _ h => h) ho hr.waits hr.due
    fun r n hm => by obtain ⟨h3, h4⟩ := hr.dueOk r n hm; exact ⟨by omega, h4⟩⟩

/-- What the check says of a branch. -/
def Goes (c : Both) (n : Nat) (s : Two) (x : Nat) (w : Val) (names : List Nat) (k : Option (Kind × Bool)) (b b' : Body) : Prop :=
  ∃ m o, m < n ∧ enter s.p x w names k = .ok o ∧ ∀ q, o = some q → ∃ s1, s.after q = .ok s1 ∧ both c m s1 b.is b.tm b'.is b'.tm = .ok ()

theorem goes {c : Both} {s : Two} {x w names k n} {b b' : Body} {o} (h1 : enter s.p x w names k = .ok o)
    (h2 : (match o with | some q => do both c n (← s.after q) b.is b.tm b'.is b'.tm | none => .ok ()) = Except.ok ()) :
    Goes c (n + 1) s x w names k b b' := by
  refine ⟨n, o, Nat.lt_succ_self n, h1, fun q e1 => ?_⟩
  subst e1
  obtain ⟨s1, h3, h4⟩ := bind_ok h2
  exact ⟨s1, h3, h4⟩

theorem Goes.up {c : Both} {n s x w names k b b'} (h : Goes c n s x w names k b b') : Goes c (n + 1) s x w names k b b' := by
  obtain ⟨m, o, h1, h2⟩ := h; exact ⟨m, o, Nat.lt_succ_of_lt h1, h2⟩

theorem bothA_ok {c : Both} {x w names} (t : Nat) : ∀ {n} {as as' : List Alt}, bothA c n s x w names as as' = .ok () → sameAlts as as' = true →
    (pick t as' = none → pick t as = none) ∧
    (∀ k r b', pick t as' = some (.ctor k r b') → ∃ b, pick t as = some (.ctor k r b) ∧ Goes c n s x w names (some (k, r)) b b') ∧
    (∀ b', pick t as' = some (.default b') → ∃ b, pick t as = some (.default b) ∧ Goes c n s x w names none b b')
  | 0, _, _, h, _ => by simp [bothA] at h
  | _ + 1, [], [], _, _ => by simp [pick]
  | n + 1, .ctor k r b :: as, .ctor k' r' b' :: as', h, hs => by
    simp only [bothA] at h
    obtain ⟨o, h1, h⟩ := bind_ok h
    obtain ⟨_, h2, h⟩ := bind_ok h
    simp only [sameAlts, Bool.and_eq_true, beq_iff_eq] at hs
    obtain ⟨⟨rfl, rfl⟩, hs⟩ := hs
    obtain ⟨h3, h4, h5⟩ := bothA_ok t h hs
    simp only [pick]
    by_cases e1 : k.1 = t
    · simp only [e1, ite_true]
      refine ⟨by simp, fun k' r' b1 h6 => ?_, by simp⟩
      cases h6; exact ⟨b, rfl, goes h1 h2⟩
    · simp only [e1, ite_false]
      exact ⟨h3, fun k r b1 h6 => by obtain ⟨b2, h7, h8⟩ := h4 k r b1 h6; exact ⟨b2, h7, h8.up⟩,
        fun b1 h6 => by obtain ⟨b2, h7, h8⟩ := h5 b1 h6; exact ⟨b2, h7, h8.up⟩⟩
  | n + 1, .default b :: as, .default b' :: as', h, hs => by
    simp only [bothA] at h
    obtain ⟨o, h1, h⟩ := bind_ok h
    obtain ⟨_, h2, h⟩ := bind_ok h
    simp only [sameAlts] at hs
    obtain ⟨h3, h4, h5⟩ := bothA_ok t h hs
    simp only [pick]
    cases hp : pick t as' with
    | none =>
      rw [h3 hp]
      refine ⟨by simp, by simp, fun b1 h6 => ?_⟩
      simp only [Option.orElse, Option.some.injEq, Alt.default.injEq] at h6
      subst h6; exact ⟨b, by simp, goes h1 h2⟩
    | some a =>
      cases a with
      | ctor k r b1 =>
        obtain ⟨b2, h6, h7⟩ := h4 k r b1 hp
        rw [h6]
        refine ⟨by simp, fun k' r' b3 h8 => ?_, by simp⟩
        simp only [Option.orElse, Option.some.injEq, Alt.ctor.injEq] at h8
        obtain ⟨rfl, rfl, rfl⟩ := h8
        exact ⟨b2, by simp, h7.up⟩
      | default b1 =>
        obtain ⟨b2, h6, h7⟩ := h5 b1 hp
        rw [h6]
        refine ⟨by simp, by simp, fun b3 h8 => ?_⟩
        simp only [Option.orElse, Option.some.injEq, Alt.default.injEq] at h8
        subst h8
        exact ⟨b2, by simp, h7.up⟩
  | _ + 1, .ctor .. :: _, .default _ :: _, h, hs => by simp [sameAlts] at hs
  | _ + 1, .default _ :: _, .ctor .. :: _, h, hs => by simp [sameAlts] at hs
  | _ + 1, [], _ :: _, h, hs => by simp [sameAlts] at hs
  | _ + 1, _ :: _, [], h, hs => by simp [sameAlts] at hs

/-- What a run returns, its function says it may. -/
theorem ret_typed {n c r} (h : Run P n c r) : ∀ {g H e is t H1 v}, c = .code g H e is t → r = .ok H1 v → isPtr v = true → g.sig.ret = true := by
  induction h with
  | ret h => intro g H e is t H1 v h1 h2 h3; cases h1; cases h2; exact h h3
  | bind _ _ _ ih | jdecl _ ih | set _ _ _ _ _ ih | setTag _ _ _ _ ih | sset _ _ _ _ _ ih | incImm _ _ ih | incPers _ _ _ _ ih
  | inc _ _ _ _ ih | dec _ _ ih | delImm _ _ ih | del _ _ _ _ ih | jmp _ _ _ ih | caseCtor _ _ _ ih | caseDefault _ _ _ ih
  | apply _ _ _ ih | call _ _ _ _ ih =>
    intro g H e is t H1 v h1 h2 h3; cases h1; exact ih rfl h2 h3
  | _ => intro g H e is t H1 v h1 h2; first | (cases h1; done) | (cases h2; done)

/-- The rest of a call of itself that ends the function: it returns what the call does. -/
theorem old_call {g : Fn} {n x f ys r} (h : Old P n (.call f H (ys.map e.arg)) r) (hret : ∀ H1 v, r = .ok H1 v → isPtr v = true → g.sig.ret = true) :
    Old P n (.code g H e [.vdecl x g.sig.ret (.call f ys)] (.ret (.var x))) r := by
  obtain ⟨m, h1, h2⟩ := h
  cases r with
  | bad => exact ⟨m, h1, .callBad h2⟩
  | confused => exact ⟨m, h1, .callConfused h2⟩
  | more => exact ⟨m, h1, .callMore h2⟩
  | ok H1 v =>
    refine ⟨m + 0, h1, .call h2 (hret H1 v rfl) ?_⟩
    have := Run.ret (P := P) (fn := g) (H := H1) (e := upd e x v) (a := .var x) (by simpa [Env.arg] using hret H1 v rfl)
    simpa [Env.arg] using this

end
end Own
