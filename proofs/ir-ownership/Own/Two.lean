import Own.Loop
import Own.Sound

/-! # What the state of the loop's check says of two runs -/

namespace Own

/-- A program with functions changed. -/
def SameWorld (P Q : Prog) : Prop := Q.toWorld = P.toWorld

section
variable {P Q : Prog}

/-- An expression does the same in both. -/
theorem eval_world (hw : SameWorld P Q) {H e ex r} (h : Eval Q H e ex r) : Eval P H e ex r := by
  have h1 : ∀ x, Q.const x = P.const x := fun x => by rw [hw]
  have h2 : ∀ x, Q.lit x = P.lit x := fun x => by rw [hw]
  cases h with
  | const => rw [h1]; exact .const
  | interp => rw [show Q.interp = P.interp by rw [hw]]; exact .interp
  | papOnce => rw [h1]; exact .papOnce
  | papHeld h => exact .papHeld (by rw [show P.sig = Q.sig by rw [hw]]; exact h)
  | leafOnce => rw [h1]; exact .leafOnce
  | pap h => rw [h2]; exact .pap h
  | leaf h => rw [h2]; exact .leaf h
  | imm => exact .imm
  | ctor h => exact .ctor h
  | frame h => exact .frame h
  | reuseNew a b c => exact .reuseNew a b c
  | reuse a b c d e => exact .reuse a b c d e
  | reuseBad a b => exact .reuseBad a b
  | reuseNone a b => exact .reuseNone a b
  | reuseOther a b c => exact .reuseOther a b c
  | proj a b c => exact .proj a b c
  | projDead a b => exact .projDead a b
  | projNone a b c => exact .projNone a b c
  | projImm a => exact .projImm a
  | elem a b c d => exact .elem a b c d
  | elemElse a b c d => exact .elemElse a b c d
  | elemElseDead a b c d => exact .elemElseDead a b c d
  | elemDead a b => exact .elemDead a b
  | elemImm a => exact .elemImm a
  | scalar a b => exact .scalar a b
  | scalarImm a => exact .scalarImm a
  | scalarNone a => exact .scalarNone a
  | scalarDead a b => exact .scalarDead a b
  | boxed a b c => exact .boxed a b c
  | boxedPtr a => exact .boxedPtr a
  | unbox a b c => exact .unbox a b c
  | unboxDead a b => exact .unboxDead a b
  | unboxOther a b c => exact .unboxOther a b c
  | unboxImm a => exact .unboxImm a
  | num => exact .num
  | small a => exact .small a
  | smallPtr a => exact .smallPtr a
  | isShared a b => exact .isShared a b
  | isSharedDead a b => exact .isSharedDead a b
  | isSharedImm a => exact .isSharedImm a


/-- The same code in another program of the same world, whose calls do what these do: those that it makes, in no more steps than itself. -/
theorem Code.mono (hw : SameWorld P Q) {C D : CallsDo} {fn : Fn} {N} (hD : ∀ {k f H vs r}, k ≤ N → C k f H vs r → D k f H vs r) {n H e is t r} (h : Code Q C fn n H e is t r) :
    n ≤ N → Code P D fn n H e is t r := by
  have ha : Q.apply = P.apply := by rw [hw]
  induction h with
  | stop => exact fun _ => .stop
  | bad h => exact fun _ => .bad (eval_world hw h)
  | confused h => exact fun _ => .confused (eval_world hw h)
  | bind h1 h2 _ ih => exact fun hn => .bind (eval_world hw h1) h2 (ih hn)
  | callBad h => exact fun hn => .callBad (hD hn h)
  | callConfused h => exact fun hn => .callConfused (hD hn h)
  | callMore h => exact fun hn => .callMore (hD hn h)
  | call h1 h2 _ ih => exact fun hn => .call (hD (Nat.le_trans (Nat.le_add_right ..) hn) h1) h2 (ih (Nat.le_trans (Nat.le_add_left ..) hn))
  | callMistyped h1 h2 => exact fun hn => .callMistyped (hD hn h1) h2
  | apply h1 h2 _ ih => exact fun hn => .apply (ha ▸ h1) h2 (ih hn)
  | applyDangling h1 h2 => exact fun _ => .applyDangling h1 h2
  | applyMistyped h1 h2 => exact fun _ => .applyMistyped (ha ▸ h1) h2
  | mistyped h1 h2 => exact fun _ => .mistyped (eval_world hw h1) h2
  | jdecl _ ih => exact fun hn => .jdecl (ih hn)
  | set h1 h2 h3 h4 _ ih => exact fun hn => .set h1 h2 h3 h4 (ih hn)
  | setBad h1 h2 => exact fun _ => .setBad h1 h2
  | setConfused h1 => exact fun _ => .setConfused h1
  | setTag h1 h2 h3 _ ih => exact fun hn => .setTag h1 h2 h3 (ih hn)
  | setTagBad h1 h2 => exact fun _ => .setTagBad h1 h2
  | setTagImm h1 => exact fun _ => .setTagImm h1
  | sset h1 h2 h3 h4 h5 _ ih => exact fun hn => .sset h1 h2 h3 h4 h5 (ih hn)
  | ssetBad h1 h2 => exact fun _ => .ssetBad h1 h2
  | ssetConfused h1 => exact fun _ => .ssetConfused h1
  | ssetImm h1 => exact fun _ => .ssetImm h1
  | incImm h1 _ ih => exact fun hn => .incImm h1 (ih hn)
  | incPers h1 h2 h3 _ ih => exact fun hn => .incPers h1 h2 h3 (ih hn)
  | inc h1 h2 h3 _ ih => exact fun hn => .inc h1 h2 h3 (ih hn)
  | incBad h1 h2 => exact fun _ => .incBad h1 h2
  | dec h1 _ ih => exact fun hn => .dec h1 (ih hn)
  | decBad h1 => exact fun _ => .decBad h1
  | delImm h1 _ ih => exact fun hn => .delImm h1 (ih hn)
  | del h1 h2 h3 _ ih => exact fun hn => .del h1 h2 h3 (ih hn)
  | delBad h1 h2 => exact fun _ => .delBad h1 h2
  | ret h1 => exact fun _ => .ret h1
  | retConfused h1 h2 => exact fun _ => .retConfused h1 h2
  | unreachable => exact fun _ => .unreachable
  | jmp h1 h2 _ ih => exact fun hn => .jmp h1 h2 (ih (Nat.le_of_succ_le hn))
  | lost h1 => exact fun _ => .lost h1
  | caseBad h1 h2 => exact fun _ => .caseBad h1 h2
  | caseCtor h1 h2 _ ih => exact fun hn => .caseCtor h1 h2 (ih hn)
  | caseDefault h1 h2 _ ih => exact fun hn => .caseDefault h1 h2 (ih hn)
  | caseNone h1 h2 => exact fun _ => .caseNone h1 h2
  | caseKind h1 h2 h3 => exact fun _ => .caseKind h1 h2 h3

theorem Run.within {P : Prog} {n N g H e is t r} (h : Run P n (.code g H e is t) r) (hn : n ≤ N) :
    Code P (fun k f H vs r => k ≤ N ∧ Run P k (.call f H vs) r) g n H e is t r := (h.code rfl).mono (P := P) (Q := P) rfl (fun hk hr => ⟨hk, hr⟩) hn

end

/-! ## Heaps -/

/-- `H` with the references `d` more. -/
def raise (d : Nat → Nat) (H : Heap) : Heap := fun a =>
  (H a).map fun c => { c with count := if c.count = 0 then 0 else c.count + d a }

/-- The references to `a` that are due. -/
def dueAt (α : Nat → V) : List (Nat × Nat) → Nat → Nat
  | [], _ => 0
  | (s, n) :: l, a => (if α s = .ptr a then n else 0) + dueAt α l a

/-- `H'` is `H` but for fields that wait to be written. -/
def Waits (α : Nat → V) (wait : List (Nat × Nat)) (H H' : Heap) : Prop :=
  ∀ a, (H a = none ∧ H' a = none) ∨ ∃ c fs, H a = some c ∧ H' a = some { c with fields := fs } ∧
    fs.length = c.fields.length ∧ ∀ i : Nat, fs[i]? = c.fields[i]? ∨ ∃ r, (r, i) ∈ wait ∧ α r = .ptr a

theorem raise_some {d H a c} (h : H a = some c) :
    raise d H a = some { c with count := if c.count = 0 then 0 else c.count + d a } := by simp [raise, h]
theorem raise_none {d H a} : raise d H a = none ↔ H a = none := by simp [raise]

theorem raise_zero {d H} (h : ∀ a c, H a = some c → c.count ≠ 0 → d a = 0) : raise d H = H := by
  funext a
  cases hc : H a with
  | none => simp [raise, hc]
  | some c =>
    simp only [raise, hc, Option.map_some]
    by_cases h0 : c.count = 0
    · simp only [h0, ite_true]; cases c; simp_all
    · simp only [h0, ite_false, h a c hc h0]; rfl

theorem raise_congr {d d' H} (h : ∀ a, H a ≠ none → d a = d' a) : raise d H = raise d' H := by
  funext a
  cases hc : H a with
  | none => simp [raise, hc]
  | some c => simp only [raise, hc, Option.map_some, h a (by rw [hc]; simp)]

theorem raise_set {d H a c} (h : d a = 0 ∨ c.count = 0) : raise d (H.set a (some c)) = (raise d H).set a (some c) := by
  funext b
  by_cases e : b = a
  · subst e
    simp only [raise, Heap.set_same, Option.map_some, Option.some.injEq]
    by_cases h0 : c.count = 0
    · simp only [h0, ite_true]; cases c; simp_all
    · simp only [h0, ite_false]; rcases h with h | h
      · rw [h]; rfl
      · exact absurd h h0
  · simp [raise, Heap.set_ne _ _ e]

theorem raise_set_none {d H a} : raise d (H.set a none) = (raise d H).set a none := by
  funext b
  by_cases e : b = a
  · subst e; simp [raise]
  · simp [raise, Heap.set_ne _ _ e]

theorem Waits.get {α wait H H' a c} (h : Waits α wait H H') (hc : H a = some c) : ∃ fs, H' a = some { c with fields := fs } ∧
    fs.length = c.fields.length ∧ ∀ i : Nat, fs[i]? = c.fields[i]? ∨ ∃ r, (r, i) ∈ wait ∧ α r = .ptr a := by
  rcases h a with ⟨h1, _⟩ | ⟨d, fs, h1, h2, h3, h4⟩
  · rw [hc] at h1; cases h1
  · rw [hc] at h1; cases h1; exact ⟨fs, h2, h3, h4⟩

theorem Waits.get' {α wait H H' a c'} (h : Waits α wait H H') (hc : H' a = some c') : ∃ c, H a = some c ∧ c' = { c with fields := c'.fields } ∧
    c'.fields.length = c.fields.length ∧ ∀ i : Nat, c'.fields[i]? = c.fields[i]? ∨ ∃ r, (r, i) ∈ wait ∧ α r = .ptr a := by
  rcases h a with ⟨_, h1⟩ | ⟨d, fs, h1, h2, h3, h4⟩
  · rw [hc] at h1; cases h1
  · rw [hc] at h2; cases h2; exact ⟨d, h1, rfl, h3, h4⟩

theorem Waits.dead {α wait H H' a} (h : Waits α wait H H') : H a = none ↔ H' a = none := by
  rcases h a with ⟨h1, h2⟩ | ⟨d, fs, h1, h2, _⟩
  · simp [h1, h2]
  · simp [h1, h2]

/-- An object no field of which waits is as the old code has it. -/
theorem Waits.same {α wait H H' a} (h : Waits α wait H H') (hn : ∀ r i, (r, i) ∈ wait → α r ≠ .ptr a) : H' a = H a := by
  rcases h a with ⟨h1, h2⟩ | ⟨d, fs, h1, h2, h3, h4⟩
  · rw [h1, h2]
  · have : fs = d.fields := by
      apply List.ext_getElem?; intro i
      rcases h4 i with h5 | ⟨r, h5, h6⟩
      · exact h5
      · exact absurd h6 (hn r i h5)
    rw [h1, h2, this]

theorem Waits.nil {α H H'} (h : Waits α [] H H') : H' = H := by
  funext a; exact h.same fun _ _ h => by cases h

theorem Waits.refl {α wait H} : Waits α wait H H := by
  intro a
  cases hc : H a with
  | none => exact .inl ⟨rfl, rfl⟩
  | some c => exact .inr ⟨c, c.fields, rfl, rfl, rfl, fun _ => .inl rfl⟩

theorem Waits.set {α wait H H' a} (h : Waits α wait H H') (x) : Waits α wait (H.set a x) (H'.set a x) := by
  intro b
  by_cases e : b = a
  · subst e
    cases x with
    | none => exact .inl (by simp)
    | some c => exact .inr ⟨c, c.fields, by simp, by simp, rfl, fun _ => .inl rfl⟩
  · rw [Heap.set_ne _ _ e, Heap.set_ne _ _ e]; exact h b

theorem Waits.mono {α α' wait wait' H H'} (h : Waits α wait H H')
    (hw : ∀ r i a, (r, i) ∈ wait → α r = .ptr a → ∃ r', (r', i) ∈ wait' ∧ α' r' = .ptr a) : Waits α' wait' H H' := by
  intro a
  rcases h a with h1 | ⟨c, fs, h1, h2, h3, h4⟩
  · exact .inl h1
  · refine .inr ⟨c, fs, h1, h2, h3, fun i => ?_⟩
    rcases h4 i with h5 | ⟨r, h5, h6⟩
    · exact .inl h5
    · exact .inr (hw r i a h5 h6)

theorem tagOf_waits {α : Nat → V} {Hv H' : Heap} {wait v} (h : Waits α wait Hv H') : tagOf H' v = tagOf Hv v := by
  cases v with
  | imm n => rfl
  | ptr a =>
    rcases h a with ⟨h1, h2⟩ | ⟨c, fs, h1, h2, _⟩
    · simp only [tagOf, h1, h2]
    · simp only [tagOf, h1, h2, Option.map_some]

/-! ## Counts that are due -/

theorem dueAt_add {α s k l a} : dueAt α (addDue s k l) a = dueAt α l a + (if α s = .ptr a then k else 0) := by
  induction l with
  | nil => simp [addDue, dueAt]
  | cons x l ih =>
    obtain ⟨r, n⟩ := x
    simp only [addDue]
    split
    · rename_i e; subst e; simp only [dueAt]; split <;> omega
    · simp only [dueAt, ih]; omega

theorem dueAt_take {α s k l l' a} (h : takeDue s k l = some l') : dueAt α l a = dueAt α l' a + (if α s = .ptr a then k else 0) := by
  induction l generalizing l' with
  | nil => cases h
  | cons x l ih =>
    obtain ⟨r, n⟩ := x
    simp only [takeDue] at h
    split at h
    · rename_i e; subst e
      split at h
      · cases h; simp only [dueAt]; split <;> omega
      · cases h
    · simp only [Option.map_eq_some_iff] at h
      obtain ⟨l1, h1, h2⟩ := h
      subst h2; simp only [dueAt, ih h1]; omega

theorem mem_addDue {s k l r n} (h : (r, n) ∈ addDue s k l) : r = s ∨ (r, n) ∈ l := by
  induction l with
  | nil => simp only [addDue, List.mem_singleton, Prod.mk.injEq] at h; exact .inl h.1
  | cons x l ih =>
    obtain ⟨r', n'⟩ := x
    simp only [addDue] at h
    split at h
    · rename_i e
      rcases List.mem_cons.1 h with h | h
      · cases h; exact .inl e
      · exact .inr (List.mem_cons_of_mem _ h)
    · rcases List.mem_cons.1 h with h | h
      · exact .inr (by rw [h]; exact List.mem_cons_self ..)
      · exact (ih h).imp_right (List.mem_cons_of_mem _)

theorem mem_takeDue {s k l l' r n} (h : takeDue s k l = some l') (hm : (r, n) ∈ l') : ∃ m, (r, m) ∈ l ∧ n ≤ m := by
  induction l generalizing l' with
  | nil => cases h
  | cons x l ih =>
    obtain ⟨r', n'⟩ := x
    simp only [takeDue] at h
    split at h
    · split at h
      · cases h
        rcases List.mem_cons.1 hm with hm | hm
        · cases hm; exact ⟨n', List.mem_cons_self .., by omega⟩
        · exact ⟨n, List.mem_cons_of_mem _ hm, Nat.le_refl _⟩
      · cases h
    · simp only [Option.map_eq_some_iff] at h
      obtain ⟨l1, h1, h2⟩ := h
      subst h2
      rcases List.mem_cons.1 hm with hm | hm
      · cases hm; exact ⟨n, List.mem_cons_self .., Nat.le_refl _⟩
      · obtain ⟨m, h3, h4⟩ := ih h1 hm; exact ⟨m, List.mem_cons_of_mem _ h3, h4⟩

theorem dueAt_zero {α l a} (h : ∀ r n, (r, n) ∈ l → α r = .ptr a → n = 0) : dueAt α l a = 0 := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    obtain ⟨r, n⟩ := x
    simp only [dueAt, ih fun r' n' h' => h r' n' (List.mem_cons_of_mem _ h')]
    split
    · rename_i e; simp [h r n (List.mem_cons_self ..) e]
    · rfl

theorem dueAt_ge {α l r n a} (hm : (r, n) ∈ l) (ha : α r = .ptr a) : n ≤ dueAt α l a := by
  induction l with
  | nil => cases hm
  | cons x l ih =>
    obtain ⟨r', n'⟩ := x
    simp only [dueAt]
    rcases List.mem_cons.1 hm with h | h
    · cases h; simp only [ha, ite_true]; omega
    · have := ih h; omega

theorem dueAt_congr {α α' l} (h : ∀ r n, (r, n) ∈ l → α' r = α r) : dueAt α' l = dueAt α l := by
  funext a
  induction l with
  | nil => rfl
  | cons x l ih =>
    obtain ⟨r, n⟩ := x
    simp only [dueAt, h r n (List.mem_cons_self ..), ih fun r' n' h' => h r' n' (List.mem_cons_of_mem _ h')]

/-! ## Names -/

/-- What a name stands for. -/
def den (α : Nat → V) (e : Env) : Key → V
  | .old x => e x
  | .obj s => α s
  | .num n => .imm n

def Names (α : Nat → V) (e e' : Env) (p : St) (names : List (Key × Nat)) : Prop :=
  ∀ k u, (k, u) ∈ names → e' u = den α e k ∧ ∀ r, k = .obj r → r < p.objs.length

section
variable {P : Prog} {H Hv H' : Heap} {F : Nat → List V} {top : Nat} {W : Outside} {gv : List V} {α : Nat → V} {e e' : Env} {s : Two}

theorem named_ok (hn : Names α e e' s.p s.names) {k u} (h : s.named k u = true) : e' u = den α e k :=
  (hn k u (by simpa [Two.named] using h)).1

theorem immediate_num (h : Sat P H F top W gv α e s.p) {r n} (hs : r < s.p.objs.length) (h1 : (s.p.get r).immediate = true)
    (h2 : (s.p.get r).tag = some (n, 0)) : α r = .imm n := by
  obtain ⟨m, h3, h4⟩ := (h.objs r hs).imm h1
  have := h4 _ h2; cases this; exact h3

theorem numOf_ok (h : Sat P H F top W gv α e s.p) {w n v} (hw : numOf s.p w = some n) (hv : VRel H α s.p.objs.length w v) : v = .imm n := by
  unfold numOf at hw
  split at hw
  · subst hw; exact hv
  · split at hw
    · rename_i h1
      split at hw
      · rename_i h2; cases hw; rw [hv.2]; exact immediate_num h hv.1 h1 h2
      · cases hw
    · cases hw
  · cases hw

theorem isNum_ok (h : Sat P H F top W gv α e s.p) (hn : Names α e e' s.p s.names) {k u n} (hm : (k, u) ∈ s.names) (hk : s.isNum n k = true) :
    e' u = .imm n := by
  obtain ⟨h1, h2⟩ := hn k u hm
  rw [h1]
  cases k with
  | num m => simp only [Two.isNum, beq_iff_eq] at hk; subst hk; rfl
  | obj r => simp only [Two.isNum, beq_iff_eq] at hk; exact numOf_ok h hk ⟨h2 r rfl, rfl⟩
  | old x =>
    obtain ⟨w, h3, h4⟩ := Option.any_eq_true _ _ |>.1 hk
    exact numOf_ok h (by simpa using h4) (h.env x w h3)

theorem isRef_ok (h : Sat P H F top W gv α e s.p) (hn : Names α e e' s.p s.names) {k u r} (hm : (k, u) ∈ s.names) (hk : s.isRef r k = true) :
    e' u = α r := by
  obtain ⟨h1, _⟩ := hn k u hm
  rw [h1]
  cases k with
  | num m => cases hk
  | obj r => simp only [Two.isRef, beq_iff_eq] at hk; subst hk; rfl
  | old x => simp only [Two.isRef, beq_iff_eq] at hk; exact (h.env x _ hk).2

theorem numIs_ok (h : Sat P H F top W gv α e s.p) (hn : Names α e e' s.p s.names) {u n} (hu : s.numIs u n = true) : e' u = .imm n := by
  simp only [Two.numIs, List.any_eq_true, Bool.and_eq_true, beq_iff_eq, Prod.exists] at hu
  obtain ⟨k, v, hm, hv, h3⟩ := hu
  subst hv
  exact isNum_ok h hn hm h3

theorem valIs_ok (h : Sat P H F top W gv α e s.p) (hn : Names α e e' s.p s.names) {u w v}
    (hw : s.valIs u w = true) (hv : VRel H α s.p.objs.length w v) : e' u = v := by
  simp only [Two.valIs, Bool.or_eq_true] at hw
  rcases hw with hw | hw
  · split at hw
    · rename_i r
      simp only [List.any_eq_true, Bool.and_eq_true, beq_iff_eq, Prod.exists] at hw
      obtain ⟨k, v', hm, hv', h3⟩ := hw
      subst hv'
      rw [isRef_ok h hn hm h3]; exact hv.2.symm
    · cases hw
  · obtain ⟨n, h1, h2⟩ := Option.any_eq_true _ _ |>.1 hw
    rw [numIs_ok h hn h2, numOf_ok h h1 hv]

theorem isIt_ok (h : Sat P H F top W gv α e s.p) (hn : Names α e e' s.p s.names) {x u} (hw : s.isIt x u = true) : e' u = e x := by
  simp only [Two.isIt, Bool.and_eq_true, Bool.or_eq_true] at hw
  rcases hw.2 with hw | hw
  · exact named_ok hn hw
  · obtain ⟨w, h1, h2⟩ := Option.any_eq_true _ _ |>.1 hw
    exact valIs_ok h hn h2 (h.env x w h1)

theorem isZero_ok (h : Sat P H F top W gv α e s.p) {w v} (hw : s.isZero w = true) (hv : VRel H α s.p.objs.length w v) : v = .imm 0 := by
  unfold Two.isZero at hw
  split at hw
  · exact hv
  · rename_i r
    simp only [Bool.and_eq_true, beq_iff_eq] at hw
    rw [hv.2]; exact immediate_num h hv.1 hw.1 hw.2
  · cases hw

theorem argVal_ok (h : Sat P H F top W gv α e s.p) (hn : Names α e e' s.p s.names) {w v z} (hw : s.argVal w z = true)
    (hv : VRel H α s.p.objs.length w v) : e'.arg z = v := by
  cases z with
  | var u => simp only [Two.argVal, Bool.and_eq_true] at hw; exact valIs_ok h hn hw.2 hv
  | erased => exact (isZero_ok h hw hv).symm

theorem argIs_ok (h : Sat P H F top W gv α e s.p) (hn : Names α e e' s.p s.names) {y z} (hw : s.argIs y z = true) : e'.arg z = e.arg y := by
  cases y with
  | var x =>
    cases z with
    | var u => exact isIt_ok h hn hw
    | erased =>
      simp only [Two.argIs, Bool.and_eq_true] at hw
      obtain ⟨w, h1, h2⟩ := Option.any_eq_true _ _ |>.1 hw.2
      exact (isZero_ok h h2 (h.env x w h1)).symm
  | erased =>
    cases z with
    | var u => simp only [Two.argIs, Bool.and_eq_true] at hw; exact named_ok hn hw.2
    | erased => rfl

theorem argsAre_ok (h : Sat P H F top W gv α e s.p) (hn : Names α e e' s.p s.names) : ∀ {ys zs}, s.argsAre ys zs = true →
    zs.map e'.arg = ys.map e.arg
  | [], [], _ => rfl
  | y :: ys, z :: zs, hw => by
    simp only [Two.argsAre, Bool.and_eq_true] at hw
    simp only [List.map_cons, argIs_ok h hn hw.1, argsAre_ok h hn hw.2]
  | [], _ :: _, hw => by simp [Two.argsAre] at hw
  | _ :: _, [], hw => by simp [Two.argsAre] at hw

theorem Names.sub {p q : St} {names names'} (h : Names α e e' p names) (hl : p.objs.length ≤ q.objs.length)
    (hs : ∀ n, n ∈ names' → n ∈ names) : Names α e e' q names' :=
  fun k u hm => ⟨(h k u (hs _ hm)).1, fun r hr => Nat.lt_of_lt_of_le ((h k u (hs _ hm)).2 r hr) hl⟩

theorem Names.grows {α1 : Nat → V} {p q : St} {names} (h : Names α e e' p names) (hg : Grows α p α1 q) : Names α1 e e' q names := by
  intro k u hm
  obtain ⟨h1, h2⟩ := h k u hm
  refine ⟨?_, fun r hr => Nat.lt_of_lt_of_le (h2 r hr) hg.1⟩
  rw [h1]
  cases k with
  | obj r => exact (hg.2 r (h2 r rfl)).symm
  | _ => rfl

/-- The old `x` is bound to `v`. -/
theorem Names.old {names p x v} (h : Names α e e' p names) : Names α (upd e x v) e' p (names.filter (·.1 != .old x)) := by
  intro k u hm
  simp only [List.mem_filter, bne_iff_ne, ne_eq] at hm
  obtain ⟨h1, h2⟩ := h k u hm.1
  refine ⟨?_, h2⟩
  rw [h1]
  cases k with
  | old y =>
    have : y ≠ x := fun e => hm.2 (by rw [e])
    simp [den, upd_ne _ _ this]
  | _ => rfl

/-- The new `u` is bound to `v`, which `k` stands for. -/
theorem Names.new {names p u v k} (h : Names α e e' p names) (hk : den α e k = v) (hr : ∀ r, k = .obj r → r < p.objs.length) :
    Names α e (upd e' u v) p ((k, u) :: names.filter (·.2 != u)) := by
  intro k' u' hm
  rcases List.mem_cons.1 hm with hm | hm
  · cases hm; exact ⟨by simp [hk], hr⟩
  · simp only [List.mem_filter, bne_iff_ne, ne_eq] at hm
    obtain ⟨h1, h2⟩ := h k' u' hm.1
    exact ⟨by rw [upd_ne _ _ hm.2]; exact h1, h2⟩

/-- The old `x` is bound to what `y` holds. -/
theorem Names.renameOld {t : Two} {p x y} (h : Names α e e' p t.names) (hl : p.objs.length ≤ (t.renameOld x y).p.objs.length) :
    Names α (upd e x (e y)) e' (t.renameOld x y).p (t.renameOld x y).names := by
  intro k u hm
  simp only [Two.renameOld, List.mem_append, List.mem_filterMap, Prod.exists] at hm
  rcases hm with ⟨k', u', hm, h1⟩ | hm
  · split at h1
    · rename_i e1; cases h1
      obtain ⟨h2, _⟩ := h k' u hm
      simp only [beq_iff_eq] at e1; subst e1
      exact ⟨by rw [h2]; simp [den], fun _ h => by cases h⟩
    · cases h1
  · obtain ⟨h1, h2⟩ := (h.old (x := x) (v := e y)) k u hm
    exact ⟨h1, fun r hr => Nat.lt_of_lt_of_le (h2 r hr) hl⟩

/-- The new `v` is bound to what `u` holds. -/
theorem Names.renameNew {t : Two} {p v u} (h : Names α e e' p t.names) : Names α e (upd e' v (e' u)) p (t.renameNew v u).names := by
  intro k w hm
  simp only [Two.renameNew, List.mem_append, List.mem_filterMap, Prod.exists, List.mem_filter, bne_iff_ne, ne_eq] at hm
  rcases hm with ⟨k', w', hm, h1⟩ | ⟨hm, h1⟩
  · split at h1
    · rename_i e1; cases h1
      simp only [beq_iff_eq] at e1; subst e1
      obtain ⟨h2, h3⟩ := h k w' hm
      exact ⟨by simp [h2], h3⟩
    · cases h1
  · obtain ⟨h2, h3⟩ := h k w hm
    exact ⟨by rw [upd_ne _ _ h1]; exact h2, h3⟩

theorem bindAll_not {ps : List Param} : ∀ {vs e} {x}, (∀ p, p ∈ ps → p.x ≠ x) → bindAll e ps vs x = e x := by
  induction ps with
  | nil => intro vs e x _; cases vs <;> rfl
  | cons p ps ih =>
    intro vs e x h
    cases vs with
    | nil => rfl
    | cons v vs =>
      simp only [bindAll]
      rw [ih fun q hq => h q (List.mem_cons_of_mem _ hq)]
      exact upd_ne _ _ fun e => h p (List.mem_cons_self ..) e.symm

theorem bindAll_mem {ps : List Param} : ∀ {vs e} {p : Param} {v}, (ps.map (·.x)).Nodup → (p, v) ∈ ps.zip vs → bindAll e ps vs p.x = v := by
  induction ps with
  | nil => intro vs e p v _ h; simp at h
  | cons q ps ih =>
    intro vs e p v hn h
    cases vs with
    | nil => simp at h
    | cons u vs =>
      simp only [List.map_cons, List.nodup_cons, List.mem_map, not_exists, not_and] at hn
      simp only [List.zip_cons_cons, List.mem_cons, Prod.mk.injEq] at h
      simp only [bindAll]
      rcases h with ⟨h1, h2⟩ | h
      · subst h1; subst h2
        rw [bindAll_not fun q hq => hn.1 q hq]; simp
      · exact ih hn.2 h

theorem bindAll_arg {ps : List Param} {zs : List Arg} {e0 : Env} {q : Param} {z} (hn : (ps.map (·.x)).Nodup) (h : (q, z) ∈ ps.zip zs) :
    bindAll e0 ps (zs.map e.arg) q.x = e.arg z :=
  bindAll_mem hn (by rw [List.zip_map_right]; exact List.mem_map.2 ⟨(q, z), h, rfl⟩)

/-- The new code jumps: a parameter holds what it is given. -/
theorem Names.given {t : Two} {p} {ps : List Param} {zs : List Arg} (h : Names α e e' p t.names) (hn : (ps.map (·.x)).Nodup) :
    Names α e (bindAll e' ps (zs.map e'.arg)) p (t.given ps zs) := by
  intro k w hm
  simp only [Two.given, List.mem_append, List.mem_flatten, List.mem_map, Prod.exists] at hm
  rcases hm with ⟨l, ⟨q, z, hz, h1⟩, hm⟩ | hm
  · have hv := bindAll_arg (e := e') (e0 := e') hn hz
    subst h1
    split at hm
    · rename_i z
      simp only [List.mem_filterMap, Prod.exists] at hm
      obtain ⟨k', w', hm, h1⟩ := hm
      split at h1
      · rename_i e1; cases h1
        simp only [Bool.and_eq_true, beq_iff_eq] at e1
        obtain ⟨h2, h3⟩ := h k w' hm
        exact ⟨by rw [hv, ← h2, e1.1]; rfl, h3⟩
      · cases h1
    · simp only [List.mem_singleton, Prod.mk.injEq] at hm
      obtain ⟨rfl, rfl⟩ := hm
      exact ⟨by rw [hv]; rfl, fun _ h => by cases h⟩
  · simp only [List.mem_filter, Bool.not_eq_true', List.any_eq_false, beq_iff_eq] at hm
    obtain ⟨h2, h3⟩ := h k w hm.1
    exact ⟨by rw [bindAll_not fun q hq e1 => hm.2 q hq e1.symm]; exact h2, h3⟩

end

/-! ## The relation -/

/-- `s` tells of a run of the old code, in heap `H` with variables `e`, and one of the new, in `H'` with `e'`.
`Hv`: the heap with the new one's counts and the old one's fields. -/
structure Rel (P : Prog) (s : Two) (H Hv H' : Heap) (e e' : Env) (F : Nat → List V) (top : Nat) (W : Outside) (α : Nat → V) : Prop where
  sat : Sat P Hv F top W [] α e s.p
  quiet : NoDeps s.p
  names : Names α e e' s.p s.names
  due : H = raise (dueAt α s.due) Hv
  dueOk : ∀ r n, (r, n) ∈ s.due → r < s.p.objs.length ∧ (n ≠ 0 → ∀ a, α r = .ptr a → Hv a ≠ none)
  waits : Waits α s.wait Hv H'
  opened : ∀ r i, (r, i) ∈ s.wait → (s.p.get r).opened = true

end Own
