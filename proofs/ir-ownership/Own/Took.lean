import Own.Taken

/-! # What the new code does, the old does with copies in its fields and its arrays' slots -/

namespace Own

mutual
/-- How many places there are in the code, those of the join points' code not counted, but for the places' own. -/
def sitesI (T : Marks) : List Instr → Term → Nat
  | [], t => sitesT T t
  | .jdecl j _ b :: is, t => (match lookup j T.fields with
      | some _ => 1 + sitesB T b
      | none => match lookup j T.slots with | some _ => 1 + sitesB T b | none => 0) + sitesI T is t
  | _ :: is, t => sitesI T is t
termination_by is t => sizeOf is + sizeOf t
def sitesT (T : Marks) : Term → Nat
  | .case _ as => sitesA T as
  | _ => 0
termination_by t => sizeOf t
def sitesA (T : Marks) : List Alt → Nat
  | [] => 0
  | .ctor _ _ b :: as => sitesB T b + sitesA T as
  | .default b :: as => sitesB T b + sitesA T as
termination_by as => sizeOf as
def sitesB (T : Marks) : Body → Nat
  | .mk is t => sitesI T is t
termination_by b => sizeOf b
end

/-- Function `g'` of `Q` is `g` of `P` but for the places `T`, at most `K` in each piece of its code. -/
structure Taken (P Q : Prog) (K : Nat) (g g' : Fn) (cert : List (Nat × St)) (T : Marks) (Z : List Nat) : Prop where
  ok : FnOk Q g' cert
  checked : takesOk T Z cert g' g = true
  /-- What's said of the functions that the places call. -/
  arrays : ArraysDo Q T.arrays
  arrays0 : ArraysDo P T.arrays
  few : sitesB T g'.body ≤ K ∧ ∀ b, b ∈ blocksB g'.body → sitesB T b.body ≤ K

/-- `Q` is `P` with fields taken out and slots emptied: each function as the check allows, and what's compiled elsewhere the same. -/
structure Takes (P Q : Prog) (K : Nat) : Prop where
  world : Elsewhere P Q
  fns : ∀ f, (P.fns f = none ∧ Q.fns f = none) ∨ ∃ g g' cert T Z, P.fns f = some g ∧ Q.fns f = some g' ∧ Taken P Q K g g' cert T Z

/-- Behind the places `ρ`, the new names of the arrays hold what the old ones do in the old code. -/
def NewNames (T : Marks) (ρ : List Nat) (e e0 : Env) : Prop := ∀ j, j ∈ ρ → ∀ s, lookup j T.slots = some s → e s.e = e0 s.g

/-- `v` is what `f` says of an object like `c`: how long it is. -/
def LenIs (Q : Prog) (f : String) (c : Cell) (v : V) : Prop := ∀ ⦃c' H us a⦄, c.Alike c' → H a = some c' → Q.extern f H (us ++ [.ptr a]) H v

/-- `v` is what `f` says of `x`: how long it is. -/
def Says (Q : Prog) (f : String) (H : Heap) (x v : V) : Prop :=
  (∀ a, x = .ptr a → ∃ c, H a = some c ∧ LenIs Q f c v) ∧ ∀ n, x = .imm n → ∀ H' us, Q.extern f H' (us ++ [.imm n]) H' v

/-- What's so where the two codes are apart: what's been asked for early is what the old code will be told, of an object that nobody counts, as long as that one. -/
structure Aside.Is (Q : Prog) (T : Marks) (ρ : List Nat) (σ : Aside) (H : Heap) (e e0 : Env) : Prop where
  early : ∀ l, l ∈ σ.early → Says Q l.f H (e l.x) (e l.n)
  kept : ∀ x, x ∈ σ.kept → Uncounted H (e0 x) ∧ ∀ l, l ∈ σ.ahead → l.x = x → Says Q l.f H (e0 x) (e l.n)
  ahead : ∀ l, l ∈ σ.ahead → l.x ∈ σ.kept
  lens : ∀ l, l ∈ σ.early ++ σ.ahead → l.f ∈ T.arrays.lens.map (·.1) ∧ apartFrom T ρ [l.n] = true ∧ l.n ∉ σ.kept ∧ l.n ≠ l.x ∧
    (Q.sig l.f).params.length = l.us + 1 ∧ (Q.sig l.f).params.getLast?.any (·.obj) = true ∧ ∀ q, q ∈ (Q.sig l.f).params → q.held = false

/-- The object with a 0 in each of the fields that are taken. -/
def zeros (c : Cell) : List (Nat × Nat × List (Nat × Nat)) → Cell
  | [] => c
  | t :: ts => (zeros c ts).put t.2.1 (.imm 0)

/-- The places in the old code at which the new one takes out field `i` of `x`: the check says that nobody reads it again from there on. And those at which it empties the slot of array `x`
at the index that `k` holds: the check says that nobody reads that before it's written. And the calls that are given what `x` holds, which the function holds on to: the check says that it
only asks for lengths of that from there on (`pair`, `tookB`).

At each of them new code stands at the same point in a state from which the first check says yes to it (`Sat`, `chkI`), with the same in all variables but those that the two codes are said to be
apart in (`Near`, `NewNames`, `Aside.Is`): behind the place where the field is empty already, at the place where a slot is emptied, and at the call, to which it gives what `x` holds away. So the
call is given nothing twice of which it takes one, and nobody looks behind it at what went with `x` (Own/Kept.lean). -/
def TakenAt (P Q : Prog) (K : Nat) : CodePlaces where
  fields := fun g x i is t H e => ∃ f g' cert T Z ρ, ∃ σ : Aside, ∃ j s pre y C post rest b qj e' a c F top W α, P.fns f = some g ∧ Q.fns f = some g' ∧ Taken P Q K g g' cert T Z ∧
    (lookup j T.fields = some s ∧ s.x = x ∧ s.takes = pre ++ (y, i, C) :: post ∧ is = counts post ++ rest) ∧
    ((blocksB g'.body).find? (·.j == j) = some b ∧ σ.closed = true ∧ tookB T ρ σ b.body (.mk rest t) = true ∧ cleanI T.flags none is t = true) ∧
    (Near (σ.off ++ T.flags) none H e' e ∧ NewNames T ρ e' e ∧ e' x = .ptr a ∧ H a = some c) ∧
    Sat Q (H.set a (some (zeros c ((y, i, C) :: post)))) F top W [] α e' qj ∧ (j, qj) ∈ cert ∧ chkI ⟨g'.callees, g'.sig.ret, blocksB g'.body, cert, g'.sig.held⟩ qj b.body.is b.body.tm = .ok ()
  slots := fun g x k is t H e => ∃ f g' cert T Z ρ, ∃ σ : Aside, ∃ j s ps b is' t' e' F top W α p, P.fns f = some g ∧ Q.fns f = some g' ∧ Taken P Q K g g' cert T Z ∧
    (lookup j T.fields = none ∧ lookup j T.slots = some s ∧ s.g = x ∧ s.k = k ∧ ⟨j, ps, b⟩ ∈ blocksB g'.body ∧ tookI T ρ σ (.jdecl j ps b :: is') t' is t = true) ∧
    (Near (σ.off ++ T.flags) none H e' e ∧ NewNames T ρ e' e) ∧
    Sat Q H F top W [] α e' p ∧ chkI ⟨g'.callees, g'.sig.ret, blocksB g'.body, cert, g'.sig.held⟩ p (.jdecl j ps b :: is') t' = .ok ()
  kept := fun g x i is t H e => ∃ f g' cert T Z ρ, ∃ σ σ1 : Aside, ∃ i' is' t' e' F top W α p q, P.fns f = some g ∧ Q.fns f = some g' ∧ Taken P Q K g g' cert T Z ∧
    (pair T ρ σ i' (.inc x 1 :: i :: is) = some (σ1, is) ∧ tookB T ρ σ1 (.mk is' t') (.mk is t) = true ∧ cleanI T.flags none (i :: is) t = true) ∧
    (Near (σ.off ++ T.flags) none H e' e ∧ NewNames T ρ e' e ∧ σ.Is Q T ρ H e' e) ∧
    Sat Q H F top W [] α e' p ∧ step g'.callees findSig p i' = .ok q ∧ chkI ⟨g'.callees, g'.sig.ret, blocksB g'.body, cert, g'.sig.held⟩ q is' t' = .ok ()

/-! ## More objects, and more of them -/

theorem Heap.and_assoc (H E1 E2 : Heap) : (H.and E1).and E2 = H.and (E1.and E2) := by
  funext a; simp only [Heap.and]; cases H a <;> simp
theorem Heap.and_empty (H : Heap) : H.and (fun _ => none) = H := by funext a; simp only [Heap.and]; cases H a <;> simp
theorem Out.and_assoc (r : Out) (E1 E2 : Heap) : (r.and E1).and E2 = r.and (E1.and E2) := by cases r <;> simp [Out.and, Heap.and_assoc]
theorem Out.and_empty (r : Out) : r.and (fun _ => none) = r := by cases r <;> simp [Out.and, Heap.and_empty]
theorem Out.and_bad {r : Out} {E} (h : r ≠ .bad) : r.and E ≠ .bad := by cases r <;> simp_all [Out.and]

theorem Static.empty : Static fun _ => none := fun _ _ h => by cases h
theorem Bounded.empty : Bounded fun _ => none := ⟨0, fun _ _ => rfl⟩
theorem Above.empty (C) : Above C fun _ => none := fun _ _ => rfl

theorem Static.and {E1 E2 : Heap} (h1 : Static E1) (h2 : Static E2) : Static (E1.and E2) := by
  intro a c hc
  cases h : E1 a with
  | some d =>
    rw [Heap.and_some h] at hc; cases hc
    exact ⟨(h1 a _ h).1, fun b hb => by obtain ⟨x, hx⟩ := (h1 a _ h).2 b hb; exact ⟨x, Heap.and_some hx⟩⟩
  | none =>
    rw [Heap.and_none h] at hc
    refine ⟨(h2 a c hc).1, fun b hb => ?_⟩
    obtain ⟨x, hx⟩ := (h2 a c hc).2 b hb
    cases h3 : E1 b with
    | some y => exact ⟨y, Heap.and_some h3⟩
    | none => exact ⟨x, by rw [Heap.and_none h3]; exact hx⟩

theorem Bounded.and {E1 E2 : Heap} (h1 : Bounded E1) (h2 : Bounded E2) : Bounded (E1.and E2) := by
  obtain ⟨t1, h1⟩ := h1
  obtain ⟨t2, h2⟩ := h2
  exact ⟨max t1 t2, fun a ha => by rw [Heap.and_none (h1 a (by omega))]; exact h2 a (by omega)⟩

theorem Above.and {C} {E1 E2 : Heap} (h1 : Above C E1) (h2 : Above C E2) : Above C (E1.and E2) := fun a ha => by
  rw [Heap.and_none (h1 a ha)]; exact h2 a ha

/-- A run of the old code from `c` that ends as `r` does, but for more objects, which nobody counts, as far up as one likes; and of the new code's `m` functions and join points it enters
at least one in `K + 1`, but for `n`. -/
def With (P : Prog) (M : CodePlaces) (K n m : Nat) (c : Conf) (r : Out) : Prop :=
  ∀ C, ∃ E m', Above C E ∧ Static E ∧ Bounded E ∧ RunC P M m' c (r.and E) ∧ m ≤ (K + 1) * m' + n

section
variable {P Q : Prog} {M : CodePlaces} {K n m : Nat} {c c' : Conf} {r : Out}

theorem With.same (h : ∃ m', RunC P M m' c r ∧ m ≤ (K + 1) * m' + n) : With P M K n m c r := fun C => by
  obtain ⟨m', h1, h2⟩ := h
  exact ⟨_, m', Above.empty C, Static.empty, Bounded.empty, by rw [Out.and_empty]; exact h1, h2⟩

/-- More objects were there already. -/
theorem With.after (h1 : ∀ C, ∃ E1, Above C E1 ∧ Static E1 ∧ Bounded E1 ∧ With P M K n m c (r.and E1)) : With P M K n m c r := fun C => by
  obtain ⟨E1, h2, h3, h4, h5⟩ := h1 C
  obtain ⟨E2, m', h6, h7, h8, h9, h10⟩ := h5 C
  exact ⟨E1.and E2, m', h2.and h6, h3.and h7, h4.and h8, by rw [← Out.and_assoc]; exact h9, h10⟩

theorem With.map {n' m1} (h : With P M K n m c r) (k : Nat → Nat) (f : ∀ m' r', RunC P M m' c r' → RunC P M (k m') c' r')
    (hm : ∀ m', m ≤ (K + 1) * m' + n → m1 ≤ (K + 1) * k m' + n') : With P M K n' m1 c' r := fun C => by
  obtain ⟨E, m', h1, h2, h3, h4, h5⟩ := h C
  exact ⟨E, k m', h1, h2, h3, f _ _ h4, hm _ h5⟩

end

/-! ## The old code's instructions -/

section
variable {P Q : Prog} {K : Nat} {H H1 : Heap} {F : Nat → List V} {W : Outside} {top : Nat} {α : Nat → V} {e e0 e1 : Env} {p q : St} {g g' : Fn}
  {cert : List (Nat × St)} {T : Marks} {Z ρ : List Nat} {ins : Instr} {r : Out} {m : Nat}

/-- An expression does the same in both. -/
theorem eval_old (hw : Elsewhere P Q) {ex} (h : Eval Q H e ex r) (hb : r ≠ .bad) : Eval P H e ex r := by
  have h1 := congrFun hw.const
  have h2 := congrFun hw.interp
  have h3 := congrFun hw.lit
  cases h with
  | const => rw [h1]; exact .const
  | interp => rw [h2]; exact .interp
  | papOnce => rw [h1]; exact .papOnce
  | leafOnce => rw [h1]; exact .leafOnce
  | pap h => rw [h3]; exact .pap h
  | leaf h => rw [h3]; exact .leaf h
  | imm => exact .imm
  | ctor h => exact .ctor h
  | frame h => exact .frame h
  | reuseNew a b c => exact .reuseNew a b c
  | reuse a b c d e => exact .reuse a b c d e
  | proj a b c => exact .proj a b c
  | projNone a b c => exact .projNone a b c
  | projImm a => exact .projImm a
  | elem a b c d => exact .elem a b c d
  | elemElse a b c d => exact .elemElse a b c d
  | elemImm a => exact .elemImm a
  | scalar a b => exact .scalar a b
  | scalarImm a => exact .scalarImm a
  | scalarNone a => exact .scalarNone a
  | boxed a b c => exact .boxed a b c
  | boxedPtr a => exact .boxedPtr a
  | unbox a b c => exact .unbox a b c
  | unboxOther a b c => exact .unboxOther a b c
  | unboxImm a => exact .unboxImm a
  | num => exact .num
  | small a => exact .small a
  | smallPtr a => exact .smallPtr a
  | isShared a b => exact .isShared a b
  | isSharedImm a => exact .isSharedImm a
  | reuseBad | reuseNone | reuseOther | projDead | elemElseDead | elemDead | scalarDead | papHeld | unboxDead | isSharedDead => exact absurd rfl hb

/-- What calls do in runs where fields may hold copies. -/
abbrev CallsC (P : Prog) (M : CodePlaces) : Nat → String → Heap → List V → Out → Prop := fun n f H vs r => RunC P M n (.call f H vs) r

/-- What's shown of a call of `m` steps. -/
def CallWith (P Q : Prog) (K m : Nat) : Prop := ∀ {f H vs r F top W}, Run Q m (.call f H vs) r → r ≠ .bad → Pre Q H F top W (Q.sig f).params vs →
  (Q.sig f).params.length = vs.length → With P (TakenAt P Q K) K 0 m (.call f H vs) r

theorem goes_old (hw : Elsewhere P Q) (hg : FnOk Q g' cert) (h : Sat Q H F top W [] α e p) (hq : step g'.callees findSig p ins = .ok q)
    (hcalls : ∀ k, k ≤ m → CallWith P Q K k) (hs : Onwards Q (Calls Q) m H e ins H1 e1) :
    ∀ C, ∃ E m', Above C E ∧ Static E ∧ Bounded E ∧ Onwards P (CallsC P (TakenAt P Q K)) m' H e ins (H1.and E) e1 ∧ m ≤ (K + 1) * m' := by
  intro C
  have same : Onwards P (CallsC P (TakenAt P Q K)) 0 H e ins H1 e1 → m = 0 → ∃ E m', Above C E ∧ Static E ∧ Bounded E ∧
      Onwards P (CallsC P (TakenAt P Q K)) m' H e ins (H1.and E) e1 ∧ m ≤ (K + 1) * m' := fun h1 h2 =>
    ⟨_, 0, Above.empty C, Static.empty, Bounded.empty, by rw [Heap.and_empty]; exact h1, by omega⟩
  cases hs with
  | bind h1 h2 => exact same (.bind (eval_old hw h1 (by simp)) h2) rfl
  | call h1 h2 =>
    obtain ⟨F1, W1, hl, hpre, _⟩ := chk_call (fun f σ hσ => hg.callees f σ (findSig_mem hσ)) h hq
    obtain ⟨E, m', h3, h4, h5, h6, h7⟩ := hcalls _ (Nat.le_refl _) h1 (by simp) hpre hl C
    exact ⟨E, m', h3, h4, h5, .call h6 h2, h7⟩
  | apply h1 h2 =>
    obtain ⟨E, h3, h4, h5, h6⟩ := hw.apply h1 C
    exact ⟨E, 0, h3, h4, h5, .apply h6 h2, by omega⟩
  | jdecl => exact same .jdecl rfl
  | set h1 h2 h3 h4 => exact same (.set h1 h2 h3 h4) rfl
  | setTag h1 h2 h3 => exact same (.setTag h1 h2 h3) rfl
  | sset h1 h2 h3 h4 h5 => exact same (.sset h1 h2 h3 h4 h5) rfl
  | incImm h1 => exact same (.incImm h1) rfl
  | incPers h1 h2 h3 => exact same (.incPers h1 h2 h3) rfl
  | inc h1 h2 h3 => exact same (.inc h1 h2 h3) rfl
  | dec h1 => exact same (.dec h1) rfl
  | delImm h1 => exact same (.delImm h1) rfl
  | del h1 h2 h3 => exact same (.del h1 h2 h3) rfl

theorem halts_old (hw : Elsewhere P Q) (hg : FnOk Q g' cert) (h : Sat Q H F top W [] α e p) (hq : step g'.callees findSig p ins = .ok q)
    (hcalls : ∀ k, k ≤ m → CallWith P Q K k) (hs : Halts Q (Calls Q) m H e ins r) :
    ∃ m', Halts P (CallsC P (TakenAt P Q K)) m' H e ins r ∧ m ≤ (K + 1) * m' := by
  have sig := fun f σ hσ => hg.callees f σ (findSig_mem hσ)
  cases hs with
  | stop => exact ⟨0, .stop, by omega⟩
  | confused h1 => exact ⟨0, .confused (eval_old hw h1 (by simp)), by omega⟩
  | mistyped h1 h2 => exact ⟨0, .mistyped (eval_old hw h1 (by simp)) h2, by omega⟩
  | callConfused h1 =>
    obtain ⟨F1, W1, hl, hpre, _⟩ := chk_call sig h hq
    obtain ⟨E, m', _, _, _, h6, h7⟩ := hcalls _ (Nat.le_refl _) h1 (by simp) hpre hl 0
    exact ⟨m', .callConfused h6, h7⟩
  | callMore h1 =>
    obtain ⟨F1, W1, hl, hpre, _⟩ := chk_call sig h hq
    obtain ⟨E, m', _, _, _, h6, h7⟩ := hcalls _ (Nat.le_refl _) h1 (by simp) hpre hl 0
    exact ⟨m', .callMore h6, h7⟩
  | callMistyped h1 h2 =>
    obtain ⟨F1, W1, hl, hpre, _⟩ := chk_call sig h hq
    obtain ⟨E, m', _, _, _, h6, h7⟩ := hcalls _ (Nat.le_refl _) h1 (by simp) hpre hl 0
    exact ⟨m', .callMistyped h6 h2, h7⟩
  | applyMistyped h1 h2 => obtain ⟨E, _, _, _, h6⟩ := hw.apply h1 0; exact ⟨0, .applyMistyped h6 h2, by omega⟩
  | setConfused h1 => exact ⟨0, .setConfused h1, by omega⟩
  | setTagImm h1 => exact ⟨0, .setTagImm h1, by omega⟩
  | ssetConfused h1 => exact ⟨0, .ssetConfused h1, by omega⟩
  | ssetImm h1 => exact ⟨0, .ssetImm h1, by omega⟩

theorem Out.and_stop {r : Out} {E} (h : ∀ H v, r ≠ .ok H v) : r.and E = r := by cases r <;> simp_all [Out.and]
theorem Halts.no_ok {R : Nat → String → Heap → List V → Out → Prop} (h : Halts P R m H e ins r) : ∀ H v, r ≠ .ok H v := by cases h <;> simp

/-! ## The code -/

/-- What's known of a function and its new code, taken apart. -/
theorem Taken.parts (k : Taken P Q K g g' cert T Z) : g'.sig = g.sig ∧ tookB T [] {} g'.body g.body = true ∧ (∀ b, b ∈ blocksB g'.body → cleanB Z b.body = true) ∧
    cleanB T.flags g.body = true ∧ (∀ b, b ∈ blocksB g.body → cleanB T.flags b.body = true) ∧
    ((∀ j s, (j, s) ∈ T.fields → siteOk ⟨g'.callees, g'.sig.ret, blocksB g'.body, cert, g'.sig.held⟩ Z j s = true) ∧
      (∀ j s, (j, s) ∈ T.slots → slotOk ⟨g'.callees, g'.sig.ret, blocksB g'.body, cert, g'.sig.held⟩ T.arrays j s = true) ∧ arraysOk g'.callees T.arrays = true) ∧
    spotsB ⟨g'.callees, g'.sig.ret, blocksB g'.body, cert, g'.sig.held⟩ T.fields (start {} g'.sig.params) g'.body = true ∧
    ∀ j q b, (j, q) ∈ cert → (blocksB g'.body).find? (·.j == j) = some b → spotsB ⟨g'.callees, g'.sig.ret, blocksB g'.body, cert, g'.sig.held⟩ T.fields q b.body = true := by
  have h := k.checked
  simp only [takesOk, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h9, h10⟩, h7⟩, h8⟩ := h
  refine ⟨h1, h2, h3, h4, h5, ⟨fun j s hm => h6 (j, s) hm, fun j s hm => h9 (j, s) hm, h10⟩, h7, fun j q b hm hb => ?_⟩
  have := h8 (j, q) hm
  simp only [hb] at this; exact this

theorem not_off {xs ys : List Nat} {x} (h1 : xs.contains x = false) (h2 : ys.contains x = false) : (xs ++ ys).contains x = false := by
  simp only [List.contains_eq_any_beq, List.any_append, Bool.or_eq_false_iff] at *; exact ⟨h1, h2⟩

theorem of_off {xs ys : List Nat} {x} (h : (xs ++ ys).contains x = false) : xs.contains x = false ∧ ys.contains x = false := by
  simpa only [List.contains_eq_any_beq, List.any_append, Bool.or_eq_false_iff] using h

/-- What's shown of a run of `m` steps of a piece of the new code. -/
def CodeWith (P Q : Prog) (K : Nat) (g g' : Fn) (cert : List (Nat × St)) (T : Marks) (m : Nat) (is' : List Instr) (t' : Term) : Prop :=
  ∀ {ρ σ is t H F top W α e e0 p r now}, Run Q m (.code g' H e is' t') r → r ≠ .bad → Sat Q H F top W [] α e p →
    chkI ⟨g'.callees, g'.sig.ret, blocksB g'.body, cert, g'.sig.held⟩ p is' t' = .ok () → tookI T ρ σ is' t' is t = true →
    spotsI ⟨g'.callees, g'.sig.ret, blocksB g'.body, cert, g'.sig.held⟩ T.fields p is' t' = true → cleanI T.flags now is t = true → Near (σ.off ++ T.flags) now H e e0 → NewNames T ρ e e0 →
    σ.Is Q T ρ H e e0 → (∀ b, b ∈ blocksI is' ++ blocksT t' → b ∈ blocksB g'.body) → With P (TakenAt P Q K) K (sitesI T is' t') m (.code g H e0 is t) r

theorem spotsB_mk {c : Ctx} {T p b} : spotsB c T p b = spotsI c T p b.is b.tm := by cases b; simp [spotsB, Body.is, Body.tm]

/-! ## Where no call is between the two codes -/

theorem closed_ok {σ : Aside} (h : σ.closed = true) : σ.early = [] ∧ σ.kept = [] ∧ σ.ahead = [] := by
  simp only [Aside.closed, Bool.and_eq_true, List.isEmpty_iff] at h; exact ⟨h.1.1, h.1.2, h.2⟩

theorem Aside.Is.closed {σ : Aside} (h : σ.closed = true) {T ρ H e e0} : σ.Is Q T ρ H e e0 := by
  obtain ⟨h1, h2, h3⟩ := closed_ok h
  exact { early := fun l hl => (by rw [h1] at hl; cases hl), kept := fun l hl => (by rw [h2] at hl; cases hl), ahead := fun l hl => (by rw [h3] at hl; cases hl),
          lens := fun l hl => (by rw [h1, h3] at hl; cases hl) }

/-- There's nothing that only the old code has. -/
theorem skips_closed {A} {σ : Aside} (h : σ.closed = true) (is) : skips A σ is = (σ, is) := by
  obtain ⟨_, h2, h3⟩ := closed_ok h
  cases is with
  | nil => rfl
  | cons i is =>
    have : σ.skip A i = none := by
      cases i <;> simp only [Aside.skip, h2, h3, List.not_mem_nil, and_false, ite_false] <;> split <;> rfl
    simp only [skips, this]

theorem aside_closed (T : Marks) (j) : (T.aside j).closed = true := rfl

theorem tookB_mk {T F σ b' b} (h : σ.closed = true) : tookB T F σ b' b = tookI T F σ b'.is b'.tm b.is b.tm := by
  cases b; cases b'; simp [tookB, Body.is, Body.tm, skips_closed h]
theorem sitesB_mk {T b} : sitesB T b = sitesI T b.is b.tm := by cases b; simp [sitesB, Body.is, Body.tm]
theorem blocksB_mk {b : Body} : blocksB b = blocksI b.is ++ blocksT b.tm := by cases b; simp [blocksB, Body.is, Body.tm]

theorem spotsA_mem {c : Ctx} {T y w names} : ∀ {as : List Alt}, spotsA c T p y w names as = true →
    (∀ k r b q, Alt.ctor k r b ∈ as → enter p y w names (some (k, r)) = .ok (some q) → spotsB c T q b = true) ∧
    ∀ b q, Alt.default b ∈ as → enter p y w names none = .ok (some q) → spotsB c T q b = true
  | [], _ => ⟨fun _ _ _ _ h => (by cases h), fun _ _ h => (by cases h)⟩
  | .ctor k r b :: as, h => by
    simp only [spotsA, Bool.and_eq_true] at h
    obtain ⟨h1, h2⟩ := spotsA_mem h.2
    refine ⟨fun k r b q hm hq => ?_, fun b q hm hq => ?_⟩
    · rcases List.mem_cons.1 hm with e | hm
      · cases e; have := h.1; rw [hq] at this; exact this
      · exact h1 k r b q hm hq
    · rcases List.mem_cons.1 hm with e | hm
      · cases e
      · exact h2 b q hm hq
  | .default b :: as, h => by
    simp only [spotsA, Bool.and_eq_true] at h
    obtain ⟨h1, h2⟩ := spotsA_mem h.2
    refine ⟨fun k r b q hm hq => ?_, fun b q hm hq => ?_⟩
    · rcases List.mem_cons.1 hm with e | hm
      · cases e
      · exact h1 k r b q hm hq
    · rcases List.mem_cons.1 hm with e | hm
      · cases e; have := h.1; rw [hq] at this; exact this
      · exact h2 b q hm hq

/-- The alternatives for one tag are each other's. -/
theorem took_pick {σ : Aside} {t} : ∀ {as' as : List Alt}, tookA T ρ σ as' as = true → (pick t as' = none → pick t as = none) ∧
    (∀ k r b', pick t as' = some (.ctor k r b') → ∃ b, pick t as = some (.ctor k r b) ∧ tookB T ρ σ b' b = true) ∧
    ∀ b', pick t as' = some (.default b') → ∃ b, pick t as = some (.default b) ∧ tookB T ρ σ b' b = true
  | [], as, h => by
    simp only [tookA, List.isEmpty_iff] at h; subst h
    exact ⟨fun _ => rfl, fun _ _ _ h => (by cases h), fun _ h => (by cases h)⟩
  | .ctor k r b' :: as', as, h => by
    cases as with
    | nil => simp [tookA] at h
    | cons a as => cases a with
      | default _ => simp [tookA] at h
      | ctor k0 r0 b =>
        simp only [tookA, Bool.and_eq_true, decide_eq_true_eq] at h
        obtain ⟨⟨⟨rfl, rfl⟩, h3⟩, h4⟩ := h
        have ih := took_pick (t := t) h4
        simp only [pick]
        split
        · exact ⟨fun h => (by cases h), fun k r b1 h => (by cases h; exact ⟨b, rfl, h3⟩), fun b1 h => (by cases h)⟩
        · exact ih
  | .default b' :: as', as, h => by
    cases as with
    | nil => simp [tookA] at h
    | cons a as => cases a with
      | ctor _ _ _ => simp [tookA] at h
      | default b =>
        simp only [tookA, Bool.and_eq_true] at h
        obtain ⟨h3, h4⟩ := h
        obtain ⟨i1, i2, i3⟩ := took_pick (t := t) h4
        simp only [pick]
        cases h5 : pick t as' with
        | none => rw [i1 h5]; exact ⟨fun h => (by cases h), fun k r b1 h => (by cases h), fun b1 h => (by cases h; exact ⟨b, rfl, h3⟩)⟩
        | some a =>
          cases a with
          | ctor k r b1 =>
            obtain ⟨b2, h6, h7⟩ := i2 k r b1 h5
            rw [h6]; exact ⟨fun h => (by cases h), fun k r b1 h => (by cases h; exact ⟨b2, rfl, h7⟩), fun b1 h => (by cases h)⟩
          | default b1 =>
            obtain ⟨b2, h6, h7⟩ := i3 b1 h5
            rw [h6]; exact ⟨fun h => (by cases h), fun k r b1 h => (by cases h), fun b1 h => (by cases h; exact ⟨b2, rfl, h7⟩)⟩

theorem sites_ctor {k r b} : ∀ {as : List Alt}, Alt.ctor k r b ∈ as → sitesB T b ≤ sitesA T as
  | .ctor _ _ _ :: as, h | .default _ :: as, h => by
    simp only [sitesA]
    rcases List.mem_cons.1 h with e | h
    · cases e <;> omega
    · have := sites_ctor h; omega
theorem sites_default {b} : ∀ {as : List Alt}, Alt.default b ∈ as → sitesB T b ≤ sitesA T as
  | .ctor _ _ _ :: as, h | .default _ :: as, h => by
    simp only [sitesA]
    rcases List.mem_cons.1 h with e | h
    · cases e <;> omega
    · have := sites_default h; omega
theorem blocks_ctor {k r b} : ∀ {as : List Alt}, Alt.ctor k r b ∈ as → ∀ b', b' ∈ blocksB b → b' ∈ blocksA as
  | .ctor _ _ _ :: as, h, b', hb | .default _ :: as, h, b', hb => by
    simp only [blocksA, List.mem_append]
    rcases List.mem_cons.1 h with e | h
    · cases e <;> exact .inl hb
    · exact .inr (blocks_ctor h b' hb)
theorem blocks_default {b} : ∀ {as : List Alt}, Alt.default b ∈ as → ∀ b', b' ∈ blocksB b → b' ∈ blocksA as
  | .ctor _ _ _ :: as, h, b', hb | .default _ :: as, h, b', hb => by
    simp only [blocksA, List.mem_append]
    rcases List.mem_cons.1 h with e | h
    · cases e <;> exact .inl hb
    · exact .inr (blocks_default h b' hb)

theorem Near.refl {Z : List Nat} {now H e} : Near Z now H e e := ⟨fun _ _ => rfl, fun _ _ => .inl rfl⟩

/-! ## The place -/

variable {ts : List (Nat × Nat × List (Nat × Nat))} {c : Cell} {i a : Nat} {u : V}

theorem Cell.put_put (c : Cell) (i u v) : (c.put i u).put i v = c.put i v := by simp [Cell.put, List.set_set]
theorem Cell.put_comm (c : Cell) {i j} (h : i ≠ j) (u v) : (c.put i u).put j v = (c.put j v).put i u := by simp [Cell.put, List.set_comm _ _ h]
theorem Cell.put_self {c : Cell} {i u} (h : c.fields[i]? = some u) : c.put i u = c := by
  obtain ⟨h1, h2⟩ := List.getElem?_eq_some_iff.1 h
  simp only [Cell.put]; rw [← h2, List.set_getElem_self]

theorem zeros_len : (zeros c ts).fields.length = c.fields.length := by
  induction ts with
  | nil => rfl
  | cons t ts ih => simp only [zeros, Cell.put_len, ih]
theorem zeros_count : (zeros c ts).count = c.count := by
  induction ts with
  | nil => rfl
  | cons t ts ih => exact ih
theorem zeros_put (h : i ∉ ts.map (·.2.1)) : zeros (c.put i u) ts = (zeros c ts).put i u := by
  induction ts with
  | nil => rfl
  | cons t ts ih =>
    simp only [List.map_cons, List.mem_cons, not_or] at h
    simp only [zeros, ih h.2]; exact Cell.put_comm _ h.1 _ _
theorem zeros_last {t} : zeros c (ts ++ [t]) = zeros (c.put t.2.1 (.imm 0)) ts := by
  induction ts with
  | nil => rfl
  | cons t' ts ih => simp only [List.cons_append, zeros, ih]

/-- The way of an object that nobody else holds: the fields are emptied one after the other. -/
theorem clears_run (hP : ProgOk Q) (hg : FnOk Q g' cert) {x j} : ∀ {ts : List (Nat × Nat × List (Nat × Nat))} {n H F top W α p c r}, Run Q n (.code g' H e (clears x ts) (.jmp j [])) r → r ≠ .bad →
    Sat Q H F top W [] α e p → chkI ⟨g'.callees, g'.sig.ret, blocksB g'.body, cert, g'.sig.held⟩ p (clears x ts) (.jmp j []) = .ok () →
    e x = .ptr a → H a = some c → (∀ t, t ∈ ts → t.2.1 < c.fields.length) →
    (n = 0 ∧ r = .more) ∨ ∃ F' top' α' p' c', ∃ L : Nat → Nat, (∃ us, us.Perm ts ∧ c' = zeros c us) ∧ Run Q n (.code g' (H.set a (some c')) e [] (.jmp j [])) r ∧
      Sat Q (H.set a (some c')) F' top' ⟨fun a => W.rest a + L a, W.priv⟩ [] α' e p' ∧
      chkI ⟨g'.callees, g'.sig.ret, blocksB g'.body, cert, g'.sig.held⟩ p' [] (.jmp j []) = .ok ()
  | [], n, H, F, top, W, α, p, c, r, hr, _, h, hq, _, hc, _ => by
    refine .inr ⟨F, top, α, p, c, fun _ => 0, ⟨[], .refl _, rfl⟩, ?_, ?_, hq⟩
    · rw [Heap.set_self hc]; exact hr
    · rw [Heap.set_self hc]; exact h
  | t :: ts, n, H, F, top, W, α, p, c, r, hr, hb, h, hq, hx, hc, hi => by
    simp only [clears, List.map_cons] at hr hq
    simp only [chkI] at hq
    obtain ⟨q, h1, hq⟩ := bind_ok hq
    rcases run_first hr hb with ⟨m, n', H1, e1, h2, h3, h4⟩ | h2
    · obtain ⟨F1, top1, α1, L, s1, _⟩ := goes_ok hP hg h h1 h3
      cases h3 with
      | set h5 h6 h7 h8 =>
        rw [hx] at h5; cases h5
        rw [hc] at h6; cases h6
        have e2 : ({ c with fields := c.fields.set t.2.1 (Env.arg e .erased) } : Cell) = c.put t.2.1 (.imm 0) := rfl
        rw [e2] at h4 s1
        rcases clears_run hP hg h4 hb s1 hq hx (Heap.set_same ..) (fun t' ht => by rw [Cell.put_len]; exact hi t' (List.mem_cons_of_mem _ ht)) with ⟨h9, h10⟩ | ⟨F2, top2, α2, p2, c2, L2, ⟨us, h9, h10⟩, h11, h12, h13⟩
        · exact .inl ⟨by omega, h10⟩
        · rw [Heap.set_set] at h11 h12
          refine .inr ⟨F2, top2, α2, p2, c2, fun a => L a + L2 a, ⟨us ++ [t], (List.perm_append_singleton t us).trans (h9.cons t), by rw [zeros_last]; exact h10⟩, by rw [h2, Nat.zero_add]; exact h11, ?_, h13⟩
          have : (fun a => W.rest a + (L a + L2 a)) = fun a => W.rest a + L a + L2 a := by funext a; omega
          rw [this]; exact h12
    · cases h2 with
      | stop => exact .inl ⟨rfl, rfl⟩
      | setConfused h3 => have := h3 _ _ hx hc; have := hi t (List.mem_cons_self ..); omega

theorem zeros_perm {us : List (Nat × Nat × List (Nat × Nat))} (h : us.Perm ts) (hn : (ts.map (·.2.1)).Nodup) : zeros c us = zeros c ts := by
  induction h with
  | nil => rfl
  | cons t _ ih => simp only [zeros]; rw [ih (by simp only [List.map_cons, List.nodup_cons] at hn; exact hn.2)]
  | swap t1 t2 l =>
    simp only [List.map_cons, List.nodup_cons, List.mem_cons, not_or] at hn
    simp only [zeros]; exact Cell.put_comm _ hn.1.1 _ _
  | trans h1 h2 ih1 ih2 => exact (ih1 ((h2.map _).nodup_iff.2 hn)).trans (ih2 hn)

/-- What one gets to from an object that's there and whole, where only the function holds `a`, isn't `a`; and it's all there. -/
theorem from_whole {s b : Nat} (h : Sat Q H F top W [] α e p) (hs : s < p.objs.length) (ha : α s = .ptr a) (hc : H a = some c) (h1 : c.count = 1) (h2 : 0 < (p.get s).own)
    {y} (hy : e y = .ptr b) (ho : other p s y = true) (hw : ∀ r, lookup y p.env = some (.ref r) → (p.get r).opened = false) {z} (hz : From H [.ptr b] z) :
    z ≠ a ∧ ∃ d, H z = some d := by
  obtain ⟨un, _⟩ := h.unseen hs ha hc h1 h2
  have hba : b ≠ a := fun e1 => other_ok h hs ha hc h1 h2 ho (by rw [hy, e1])
  obtain ⟨r, hr, hal⟩ : ∃ r, lookup y p.env = some (.ref r) ∧ Alive p r := by
    simp only [other] at ho
    split at ho
    · rename_i t ht; simp only [Bool.and_eq_true] at ho; exact ⟨t, ht, alive_sound ho.2⟩
    · rename_i k ht; have := h.env y _ ht; rw [hy] at this; cases k <;> simp [VRel, isPtr] at this
    · rename_i t ht; have := h.env y _ ht; rw [hy] at this; simp [VRel] at this
    · cases ho
  obtain ⟨hlt, hrb⟩ := h.env y _ hr
  have hrb : α r = .ptr b := hrb.symm.trans hy
  have whole : ∀ d, H b = some d → F b = d.fields := fun d hd => Classical.byContradiction fun hne => by
    rcases h.full b d hd hne with ⟨_, h3⟩ | ⟨t, h3, h4⟩
    · exact h3 r hlt hrb
    · obtain ⟨d', h5, h6, _⟩ := h.opened_one h3 h4
      have := h.alone (h.opened_lt h3) h4 h5 h6 (h.opened_own h3) hal hrb (.refl b)
      subst this; rw [hw _ hr] at h3; cases h3
  suffices h3 : (z ≠ a ∧ ∀ d, H z = some d → F z = d.fields) ∧ ∃ d, H z = some d from ⟨h3.1.1, h3.2⟩
  induction hz with
  | root h3 => cases List.mem_singleton.1 h3; exact ⟨⟨hba, whole⟩, h.live hal hrb⟩
  | step _ hz hm ih =>
    refine ⟨un.shut _ _ ih.1 hz _ hm _ rfl, ?_⟩
    rw [← ih.1.2 _ hz] at hm; exact h.inv.field hm

/-- **The copies.** From the new code's run behind a place, where the fields are empty, to the old code's before the counts, where they hold what they held: each count after another, a copy
comes into the field that's counted. -/
theorem fills (hP : ProgOk Q) (hL : Reached Q) (hW : Wide Q.toWorld) {f} (hf : P.fns f = some g) (hf' : Q.fns f = some g') (k : Taken P Q K g g' cert T Z) {j s b qj N rest t}
    (hj : lookup j T.fields = some s) (hbl : (blocksB g'.body).find? (·.j == j) = some b) (hqj : (j, qj) ∈ cert) (hset : wholeThere qj s = true) {σ : Aside} (hσ : σ.closed = true) (htook : tookB T ρ σ b.body (.mk rest t) = true)
    (hx0 : T.flags.contains s.x = false) (hoff : ∀ x, x ∈ s.x :: s.takes.map (·.1) → σ.off.contains x = false) (hTm : (j, s) ∈ T.fields) (ih : CodeWith P Q K g g' cert T N b.body.is b.body.tm) :
    ∀ (ts pre : List (Nat × Nat × List (Nat × Nat))), s.takes = pre ++ ts → (ts.map (·.2.1)).Nodup → ∀ {H F top W α c r now e0}, H a = some c → c.count = 1 → e s.x = .ptr a →
      (∀ t', t' ∈ ts → c.fields[t'.2.1]? = some (e t'.1)) → Run Q N (.code g' (H.set a (some (zeros c ts))) e b.body.is b.body.tm) r → r ≠ .bad →
      Sat Q (H.set a (some (zeros c ts))) F top W [] α e qj → cleanI T.flags now (counts ts ++ rest) t = true → Near (σ.off ++ T.flags) now H e e0 → NewNames T ρ e e0 →
      With P (TakenAt P Q K) K (sitesB T b.body) N (.code g H e0 (counts ts ++ rest) t) r := by
  obtain ⟨_, _, hz, _, _, ⟨hsites, _⟩, _, hspots⟩ := k.parts
  have hsite := hsites j s hTm
  simp only [siteOk, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hsite
  obtain ⟨⟨_, hhid⟩, _⟩ := hsite
  have hbm := List.mem_of_find?_eq_some hbl
  have hchk := k.ok.block hqj hbl
  simp only [wholeThere] at hset
  split at hset
  case h_2 => cases hset
  rename_i o ho
  obtain ⟨ho1, ho2⟩ := holder_ok ho
  simp only [Bool.and_eq_true, Bool.not_eq_true', List.all_eq_true] at hset
  obtain ⟨hop, hall⟩ := hset
  intro ts
  induction ts with
  | nil =>
    intro pre _ _ H F top W α c r now e0 hc h1 hx _ hr hb h hcl hn hnm
    simp only [zeros] at hr h
    rw [Heap.set_self hc] at hr h
    simp only [counts, List.map_nil, List.nil_append] at hcl ⊢
    rw [sitesB_mk]
    exact ih hr hb h hchk (by rw [tookB_mk hσ] at htook; exact htook) (by rw [← spotsB_mk]; exact hspots j qj b hqj hbl) hcl hn hnm (.closed hσ)
      (fun b' hb' => blocksB_sub hbm (by rw [blocksB_mk]; exact hb'))
  | cons t1 ts iht =>
    obtain ⟨y, i, C⟩ := t1
    intro pre hts hnd H F top W α c r now e0 hc h1 hx hval hr hb h hcl hn hnm
    simp only [List.map_cons, List.nodup_cons] at hnd
    simp only [counts, List.map_cons, List.cons_append, cleanI, Bool.and_eq_true] at hcl
    have hyF : T.flags.contains y = false := by
      rcases Bool.or_eq_true_iff.1 hcl.1 with h2 | h2
      · simpa [Instr.vars] using h2
      · simp only [frees, Bool.and_eq_true, Option.isSome_iff_exists, beq_iff_eq] at h2; obtain ⟨⟨_, h3⟩, h4⟩ := h2; rw [← h4] at h3; cases h3
    have hin : (y, i, C) ∈ s.takes := by rw [hts]; exact List.mem_append_right _ (List.mem_cons_self ..)
    have hey : e0 y = e y := hn.rest y (not_off (hoff y (List.mem_cons_of_mem _ (List.mem_map_of_mem (f := (·.1)) hin))) hyF)
    have hex : e0 s.x = .ptr a := (hn.rest _ (not_off (hoff _ (List.mem_cons_self ..)) hx0)).trans hx
    have hv : c.fields[i]? = some (e y) := hval _ (List.mem_cons_self ..)
    have hyi := hall _ hin
    simp only [Option.isNone_iff_eq_none] at hyi
    obtain ⟨⟨hslot, hoth⟩, hwhole⟩ := hyi
    obtain ⟨hCm, hhC⟩ := hhid _ hin
    have hlt : i < c.fields.length := (List.getElem?_eq_some_iff.1 hv).1
    -- the object as the new code has it, and what's known of it
    let cz := zeros c ts
    have hz1 : zeros c ((y, i, C) :: ts) = cz.put i (.imm 0) := rfl
    rw [hz1] at hr h
    have hcza : (H.set a (some (cz.put i (.imm 0)))) a = some (cz.put i (.imm 0)) := Heap.set_same ..
    have hone : (cz.put i (.imm 0)).count = 1 := by show cz.count = 1; rw [zeros_count]; exact h1
    have hnum : (cz.put i (.imm 0)).fields[i]? = some (.imm 0) := Cell.put_same (by rw [zeros_len]; exact hlt)
    have hαo : α o = .ptr a := by rw [← (h.env _ _ ho1).2]; exact hx
    have hol := (h.env _ _ ho1).1
    -- with `u` in the field, and `E1` more objects
    have go : ∀ (E1 : Heap) (u : V), Static E1 → Bounded E1 → (∀ z z', H z = some z' → E1 z = none) →
        Run Q N (.code g' ((H.set a (some (cz.put i (.imm 0)))).and E1) e b.body.is b.body.tm) (r.and E1) → Uncounted ((H.set a (some (cz.put i (.imm 0)))).and E1) u →
        With P (TakenAt P Q K) K (sitesB T b.body) N (.code g ((H.and E1).set a (some (c.put i u))) e0 (counts ts ++ rest) t) (r.and E1) := by
      intro E1 u hE1 hE2 hE4 hr1 hu
      obtain ⟨top1, s1⟩ := h.more hE1 hE2 (fun b c hb => by
        by_cases e1 : b = a
        · subst e1; exact hE4 b _ hc
        · rw [Heap.set_ne _ _ e1] at hb; exact hE4 b c hb)
      have hca : ((H.set a (some (cz.put i (.imm 0)))).and E1) a = some (cz.put i (.imm 0)) := Heap.and_some hcza
      have hhide : hidI ⟨g'.callees, g'.sig.ret, blocksB g'.body, cert, g'.sig.held⟩ C Z i s.x qj b.body.is b.body.tm = true := by
        have h3 := List.all_eq_true.1 hhC _ hCm
        simp only [hbl, List.all_eq_true] at h3
        have h4 := h3 _ hqj
        rw [notThere_ok h hx] at h4
        simpa [hidB_mk] using h4
      have hr2 := unread hP hL k.ok hz hhC N b.body.is b.body.tm (n := 0) (a := a) (u := u) hr1 (Out.and_bad hb) s1 hchk hhide
        (by rw [← cleanB_mk]; exact hz b hbm) (Near.refl) hx hca hone hnum hu
      have s2 := s1.fill hol hαo hca hone ho2 hop hnum hslot hu
      have heq : ((H.set a (some (cz.put i (.imm 0)))).and E1).set a (some ((cz.put i (.imm 0)).put i u)) =
          ((H.and E1).set a (some (c.put i u))).set a (some (zeros (c.put i u) ts)) := by
        rw [Heap.and_set, Heap.set_set, Heap.set_set, Cell.put_put, zeros_put hnd.1]
      rw [heq] at hr2 s2
      refine iht (pre ++ [(y, i, C)]) (by rw [hts]; simp) hnd.2 (Heap.set_same ..) h1 hx (fun t' ht' => ?_) hr2 (Out.and_bad hb) s2 hcl.2 (hn.none _) hnm
      have hne : t'.2.1 ≠ i := fun e1 => hnd.1 (by rw [← e1]; exact List.mem_map_of_mem ht')
      rw [Cell.put_get hne]; exact hval t' (List.mem_cons_of_mem _ ht')
    have hrE : ∀ {u}, With P (TakenAt P Q K) K (sitesB T b.body) N (.code g ((H.and fun _ => none).set a (some (c.put i u))) e0 (counts ts ++ rest) t) (r.and fun _ => none) →
        c.fields[i]? = some u → With P (TakenAt P Q K) K (sitesB T b.body) N (.code g H e0 (counts ts ++ rest) t) r := by
      intro u h3 h4
      rwa [Heap.and_empty, Out.and_empty, Cell.put_self h4, Heap.set_self hc] at h3
    have step : ∀ {r'} (_ : Onwards P (CallsC P (TakenAt P Q K)) 0 H e0 (.inc y 1) H e0),
        With P (TakenAt P Q K) K (sitesB T b.body) N (.code g H e0 (counts ts ++ rest) t) r' → With P (TakenAt P Q K) K (sitesB T b.body) N (.code g H e0 (.inc y 1 :: (counts ts ++ rest)) t) r' := by
      intro r' h3 h4
      refine h4.map id (fun m' r'' h5 => ?_) fun _ h => h
      have := RunC.goes h3 h5; rwa [Nat.zero_add] at this
    show With P (TakenAt P Q K) K (sitesB T b.body) N (.code g H e0 (.inc y 1 :: (counts ts ++ rest)) t) r
    cases hy : e y with
    | imm n =>
      refine step (.incImm (hey.trans hy)) (hrE (u := .imm n) ?_ (hy ▸ hv))
      exact go _ _ Static.empty Bounded.empty (fun _ _ _ => rfl) (by rw [Heap.and_empty, Out.and_empty]; exact hr) fun b hb => by cases hb
    | ptr b0 =>
      have fr := fun z hz => from_whole h hol hαo hcza hone ho2 hy hoth (fun r hr => by rw [hr] at hwhole; simpa using hwhole) (z := z) hz
      obtain ⟨hba, d, hd⟩ := fr b0 (.root (List.mem_singleton.2 rfl))
      have hd' : H b0 = some d := by rw [Heap.set_ne _ _ hba] at hd; exact hd
      by_cases h0 : d.count = 0
      · refine step (.incPers (hey.trans hy) hd' h0) (hrE (u := .ptr b0) ?_ (hy ▸ hv))
        refine go _ _ Static.empty Bounded.empty (fun _ _ _ => rfl) (by rw [Heap.and_empty, Out.and_empty]; exact hr) fun b hb => ?_
        cases hb; exact ⟨d, by rw [Heap.and_empty]; exact hd, h0⟩
      · -- what's in the field goes on in a copy
        have fr' : ∀ z, From H [.ptr b0] z → From (H.set a (some (cz.put i (.imm 0)))) [.ptr b0] z := by
          intro z hz
          induction hz with
          | root h3 => exact .root h3
          | step _ h4 h5 ih => exact .step ih (by rw [Heap.set_ne _ _ (fr _ ih).1]; exact h4) h5
        have there : ∀ z, From H [.ptr b0] z → ∃ c, H z = some c := fun z hz => by
          obtain ⟨h3, x, h4⟩ := fr z (fr' z hz); rw [Heap.set_ne _ _ h3] at h4; exact ⟨x, h4⟩
        intro D
        have hBz : Bounded (H.set a (some (cz.put i (.imm 0)))) := ⟨top, h.inv.bound⟩
        obtain ⟨tz, htz⟩ := hBz
        obtain ⟨_, B, hB⟩ := more hW hr hb ⟨tz, htz⟩
        have hH : ∀ a', max D (max tz B) ≤ a' → H a' = none := fun a' ha' => by
          have := htz a' (by omega)
          by_cases e1 : a' = a
          · subst e1; simp at this
          · rw [Heap.set_ne _ _ e1] at this; exact this
        let E1 := copy H b0 (max D (max tz B))
        have hE1 : Above (max D (max tz B)) E1 := copy_above
        have hdis : ∀ z z', H z = some z' → E1 z = none := fun z z' hz => hE1 z (by
          rcases Nat.lt_or_ge z (max D (max tz B)) with h3 | h3
          · exact h3
          · rw [hH z h3] at hz; cases hz)
        have hcp : copy H b0 (max D (max tz B)) (b0 + max D (max tz B)) = some ⟨0, d.tag, d.fields.map (shift (max D (max tz B))), d.nums⟩ := copy_at (.root (List.mem_singleton.2 rfl)) hd'
        have hnb : H (b0 + max D (max tz B)) = none := hH _ (Nat.le_add_left ..)
        have h3 := go E1 (.ptr (b0 + max D (max tz B))) (copy_static there) (copy_bounded ⟨max D (max tz B), hH⟩) hdis (hB E1 (hE1.mono (by omega))) fun b hb => by
              cases hb
              exact ⟨_, by rw [Heap.and_none (htz _ (by omega))]; exact hcp, rfl⟩
        obtain ⟨E2, m', h4, h5, h6, h7, h8⟩ := h3 D
        refine ⟨E1.and E2, m', (hE1.mono (by omega)).and h4, (copy_static there).and h5, (copy_bounded ⟨max D (max tz B), hH⟩).and h6, ?_, h8⟩
        rw [← Out.and_assoc]
        exact .apart (d := d) ⟨f, g', cert, T, Z, ρ, σ, j, s, pre, y, C, ts, rest, b, qj, e, a, c, F, top, W, α, hf, hf', k, ⟨hj, rfl, hts, rfl⟩, ⟨hbl, hσ, htook, hcl.2⟩,
          ⟨hn.none _, hnm, hx, hc⟩, h, hqj, hchk⟩ hex hc h1 (hy ▸ hv) (hey.trans hy) hd' h0
          (copy_static there) (copy_bounded ⟨max D (max tz B), hH⟩) hdis (copy_same there hH) (by rw [hcp]; simp) h7

/-- **The copy in a slot.** From the new code's run behind a place, where the slot is empty and what was there is released, to the old code's before it, where the slot holds what it held: a
copy comes into the slot. -/
theorem fillsS (hP : ProgOk Q) (hL : Reached Q) (hW : Wide Q.toWorld) (k : Taken P Q K g g' cert T Z) {j b qj N is t} {s : Slot}
    (hj : lookup j T.slots = some s) (hbl : (blocksB g'.body).find? (·.j == j) = some b) (hqj : (j, qj) ∈ cert) {σ : Aside} (hσ : σ.closed = true) (htook : tookB T (j :: ρ) σ b.body (.mk is t) = true)
    (ih : CodeWith P Q K g g' cert T N b.body.is b.body.tm) {H F top W α c r e e0 i old H1} (hc : H a = some c) (h1 : c.count = 1) (hx : e s.e = .ptr a) (hk : e s.k = .imm i)
    (hold : c.fields[i]? = some old) (hd : Drop (H.set a (some (c.put i (.imm 0)))) [old] (some H1)) (hca : H1 a = some (c.put i (.imm 0)))
    (there : ∀ z, From H [old] z → z ≠ a ∧ ∃ d, H z = some d) (hH : Bounded H)
    (hr : Run Q N (.code g' H1 e b.body.is b.body.tm) r) (hb : r ≠ .bad) (h : Sat Q H1 F top W [] α e qj)
    (hcl : cleanI T.flags none is t = true) (hn : Near (σ.off ++ T.flags) none H e e0) (hnm : NewNames T (j :: ρ) e e0) (hgx : e0 s.g = .ptr a) (hgk : e0 s.k = .imm i)
    (hM : (TakenAt P Q K).slots g s.g s.k is t H e0) :
    With P (TakenAt P Q K) K (sitesB T b.body) N (.code g H e0 is t) r := by
  obtain ⟨_, _, _, _, _, ⟨_, hslots, _⟩, _, hspots⟩ := k.parts
  have hslot := hslots j s (lookup_mem hj)
  simp only [slotOk, Bool.and_eq_true, List.contains_iff_mem] at hslot
  obtain ⟨⟨hin, hhid⟩, hentry⟩ := hslot
  have hbm := List.mem_of_find?_eq_some hbl
  have hchk := k.ok.block hqj hbl
  have hset := List.all_eq_true.1 hentry _ hqj
  simp only [bne_self_eq_false, Bool.false_or, wholeS] at hset
  split at hset
  case h_2 => cases hset
  rename_i o ho
  obtain ⟨ho1, ho2⟩ := holder_ok ho
  simp only [Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_iff] at hset
  obtain ⟨hop, hnone⟩ := hset
  have hlt : i < c.fields.length := (List.getElem?_eq_some_iff.1 hold).1
  have hnum : (c.put i (.imm 0)).fields[i]? = some (.imm 0) := Cell.put_same hlt
  have hαo : α o = .ptr a := by rw [← (h.env _ _ ho1).2]; exact hx
  have hol := (h.env _ _ ho1).1
  have hhide : hidSI ⟨g'.callees, g'.sig.ret, blocksB g'.body, cert, g'.sig.held⟩ T.arrays s.before s.e s.k qj b.body.is b.body.tm = true := by
    have h3 := List.all_eq_true.1 hhid _ hin
    simp only [hbl, List.all_eq_true] at h3
    simpa [hidSB_mk] using h3 _ hqj
  -- with `u` in the slot, and `E1` more objects
  have go : ∀ (E1 : Heap) (u : V), Static E1 → Bounded E1 → (∀ z z', H1 z = some z' → E1 z = none) →
      Run Q N (.code g' (H1.and E1) e b.body.is b.body.tm) (r.and E1) → Uncounted (H1.and E1) u →
      With P (TakenAt P Q K) K (sitesB T b.body) N (.code g ((H1.and E1).set a (some (c.put i u))) e0 is t) (r.and E1) := by
    intro E1 u hE1 hE2 hE4 hr1 hu
    obtain ⟨top1, s1⟩ := h.more hE1 hE2 hE4
    have hca1 : (H1.and E1) a = some (c.put i (.imm 0)) := Heap.and_some hca
    have hr2 := unreadS hP hL k.arrays k.ok hhid N b.body.is b.body.tm (n := 0) (a := a) (u := u) hr1 (Out.and_bad hb) s1 hchk hhide hx hk hca1 h1 hnum hu
    have s2 := s1.fill hol hαo hca1 h1 ho2 hop hnum (by rw [hnone]; rfl) hu
    rw [Cell.put_put] at hr2 s2
    rw [sitesB_mk]
    exact ih hr2 (Out.and_bad hb) s2 hchk (by rw [tookB_mk hσ] at htook; exact htook) (by rw [← spotsB_mk]; exact hspots j qj b hqj hbl) hcl (hn.none _) hnm (.closed hσ)
      (fun b' hb' => blocksB_sub hbm (by rw [blocksB_mk]; exact hb'))
  -- what's there stays there, where nobody counts it
  have stay : H1 = H.set a (some (c.put i (.imm 0))) → Uncounted H1 old → With P (TakenAt P Q K) K (sitesB T b.body) N (.code g H e0 is t) r := by
    intro e1 hu
    have h3 := go _ old Static.empty Bounded.empty (fun _ _ _ => rfl) (by rw [Heap.and_empty, Out.and_empty]; exact hr) (by rw [Heap.and_empty]; exact hu)
    rwa [Heap.and_empty, Out.and_empty, e1, Heap.set_set, Cell.put_self hold, Heap.set_self hc] at h3
  cases old with
  | imm n =>
    cases hd with
    | imm hd => cases hd; exact stay rfl fun b hb => by cases hb
  | ptr b0 =>
    obtain ⟨hba, d, hd0⟩ := there b0 (.root (List.mem_singleton.2 rfl))
    by_cases h0 : d.count = 0
    · have hz : (H.set a (some (c.put i (.imm 0)))) b0 = some d := by rw [Heap.set_ne _ _ hba]; exact hd0
      have hu : Uncounted (H.set a (some (c.put i (.imm 0)))) (.ptr b0) := fun b hb => by cases hb; exact ⟨d, hz, h0⟩
      have e1 := (drop_nobodys hu).1 hd
      exact stay e1 (e1 ▸ hu)
    · -- what's in the slot goes on in a copy
      intro D
      obtain ⟨tH, htH⟩ := hH
      have htz : ∀ z, top ≤ z → H1 z = none := h.inv.bound
      obtain ⟨_, B, hB⟩ := more hW hr hb ⟨top, htz⟩
      let M := max D (max tH (max top B))
      have hHM : ∀ a', M ≤ a' → H a' = none := fun a' ha' => htH a' (by omega)
      have hH1 : ∀ a', M ≤ a' → H1 a' = none := fun a' ha' => htz a' (by omega)
      let E1 := copy H b0 M
      have hE1 : Above M E1 := copy_above
      have far : ∀ {X : Heap}, (∀ a', M ≤ a' → X a' = none) → ∀ z z', X z = some z' → E1 z = none := fun hX z z' hz => hE1 z (by
        rcases Nat.lt_or_ge z M with h3 | h3
        · exact h3
        · rw [hX z h3] at hz; cases hz)
      have there' : ∀ z, From H [.ptr b0] z → ∃ c, H z = some c := fun z hz => (there z hz).2
      have hcp : copy H b0 M (b0 + M) = some ⟨0, d.tag, d.fields.map (shift M), d.nums⟩ := copy_at (.root (List.mem_singleton.2 rfl)) hd0
      have hnb : H1 (b0 + M) = none := hH1 _ (Nat.le_add_left ..)
      have h3 := go E1 (.ptr (b0 + M)) (copy_static there') (copy_bounded ⟨tH, htH⟩) (far hH1) (hB E1 (hE1.mono (by omega))) fun b hb => by
        cases hb; exact ⟨_, by rw [Heap.and_none hnb]; exact hcp, rfl⟩
      obtain ⟨E2, m', h4, h5, h6, h7, h8⟩ := h3 D
      refine ⟨E1.and E2, m', (hE1.mono (by omega)).and h4, (copy_static there').and h5, (copy_bounded ⟨tH, htH⟩).and h6, ?_, h8⟩
      rw [← Out.and_assoc]
      exact .slot hM hgx hc h1 hgk hold hd
        (copy_static there') (copy_bounded ⟨tH, htH⟩) (far hHM) (copy_same there' hHM) (by rw [hcp]; simp) h7

end

end Own
