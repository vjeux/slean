import Own.Sound

/-! # A free moved to where the cell is reused changes no result -/

namespace Own

/-! ## The check -/

def sameI : Instr → Instr → Bool
  | .set x i y, .set x' i' y' => decide (x = x') && decide (i = i') && decide (y = y')
  | .setTag x k, .setTag x' k' => decide (x = x') && decide (k = k')
  | .sset x k y, .sset x' k' y' => decide (x = x') && decide (k = k') && decide (y = y')
  | .inc x n, .inc x' n' => decide (x = x') && decide (n = n')
  | .dec x n, .dec x' n' => decide (x = x') && decide (n = n')
  | _, _ => false

/-- The cells that wait at join point `j`, as the certificate `J` says. -/
def waiting (J : List (Nat × List Nat)) (j : Nat) : List Nat := (lookup j J).getD []

/-- The same variables. -/
def same (P R : List Nat) : Bool := decide R.Nodup && R.all P.contains && P.all R.contains

/-- Whether `let x := e` is a call whose result is returned at once: one that takes no more stack, as long as
nothing is done in between. -/
def tailCall (x : Nat) (e : Expr) (is : List Instr) (t : Term) : Bool :=
  (match e with | .call _ (_ :: _) | .ap .. => true | _ => false) && is.isEmpty &&
  (match t with | .ret (.var y) => decide (x = y) | _ => false)

section
variable (J : List (Nat × List Nat))

mutual
/-- Whether `js; u` is `is; t` with frees moved later, some to a constructor that writes the cell. `pend`:
the variables whose cells the old code has freed and the new one has not, yet; `J`: those at each join point.
None may be left at a tail call: it would no longer be one. -/
def movedI (pend : List Nat) : List Instr → Term → List Instr → Term → Bool
  | .del x :: is, t, .del y :: js, u =>
    if x = y then movedI pend is t js u
    else if pend.contains y then movedI (pend.erase y) (.del x :: is) t js u
    else !pend.contains x && movedI (x :: pend) is t (.del y :: js) u
  | .del x :: is, t, js, u => !pend.contains x && movedI (x :: pend) is t js u
  | is, t, .del y :: js, u => pend.contains y && movedI (pend.erase y) is t js u
  | .vdecl x o e :: is, t, .vdecl x' o' e' :: js, u =>
    decide (x = x') && decide (o = o') && !pend.contains x && (pend.isEmpty || !tailCall x e is t) &&
    (if e = e' then movedI pend is t js u else
     match e, e' with
     | .ctor k true ys, .reuse y k' ys' _ =>
       decide (k = k') && decide (ys = ys') && pend.contains y && movedI (pend.erase y) is t js u
     | _, _ => false)
  | .jdecl j ps b :: is, t, .jdecl j' ps' b' :: js, u =>
    decide (j = j') && decide (ps = ps') && (ps.all fun p => !(waiting J j).contains p.x) &&
    movedB (waiting J j) b b' && movedI pend is t js u
  | i :: is, t, i' :: js, u => sameI i i' && movedI pend is t js u
  | [], t, [], u => movedT pend t u
  | _, _, _, _ => false
termination_by is t js u => sizeOf is + sizeOf t + sizeOf js + sizeOf u
def movedT (pend : List Nat) : Term → Term → Bool
  | .ret a, .ret a' => decide (a = a') && pend.isEmpty
  | .jmp j ys, .jmp j' ys' => decide (j = j') && decide (ys = ys') && same pend (waiting J j)
  | .unreachable, .unreachable => true
  | .case x as, .case x' as' => decide (x = x') && movedA pend as as'
  | _, _ => false
termination_by t u => sizeOf t + sizeOf u
def movedA (pend : List Nat) : List Alt → List Alt → Bool
  | [], [] => true
  | .ctor k r b :: as, .ctor k' r' b' :: as' => decide (k = k') && decide (r = r') && movedB pend b b' && movedA pend as as'
  | .default b :: as, .default b' :: as' => movedB pend b b' && movedA pend as as'
  | _, _ => false
termination_by as as' => sizeOf as + sizeOf as'
def movedB (pend : List Nat) : Body → Body → Bool
  | .mk is t, .mk js u => movedI pend is t js u
termination_by b b' => sizeOf b + sizeOf b'
end
end

theorem sameI_eq {i j} (h : sameI i j = true) : i = j := by
  cases i <;> cases j <;> simp_all [sameI]

/-! ## What a step of the check says -/

/-- The old code's `del` that the new one has not come to. -/
theorem moved_del {J pend x is t js u} (h : movedI J pend (.del x :: is) t js u = true) :
    (∃ js', js = .del x :: js' ∧ movedI J pend is t js' u = true) ∨
    (∃ y js', js = .del y :: js' ∧ y ∈ pend ∧ movedI J (pend.erase y) (.del x :: is) t js' u = true) ∨
    (x ∉ pend ∧ (∀ y js', js = .del y :: js' → y ≠ x ∧ y ∉ pend) ∧ movedI J (x :: pend) is t js u = true) := by
  cases js with
  | nil => rw [movedI] at h <;> simp_all
  | cons j js =>
    by_cases hj : ∃ y, j = .del y
    · obtain ⟨y, e⟩ := hj
      subst e
      rw [movedI] at h
      split at h
      · rename_i e; subst e; exact .inl ⟨js, rfl, h⟩
      · split at h
        · rename_i hy; exact .inr (.inl ⟨y, js, rfl, by simpa using hy, h⟩)
        · rename_i hx hy
          simp only [Bool.and_eq_true, Bool.not_eq_true', List.contains_eq_mem, decide_eq_false_iff_not] at h
          exact .inr (.inr ⟨h.1, fun y' js' e => by cases e; exact ⟨fun e => hx e.symm, by simpa using hy⟩, h.2⟩)
    · rw [movedI] at h
      · simp only [Bool.and_eq_true, Bool.not_eq_true', List.contains_eq_mem, decide_eq_false_iff_not] at h
        exact .inr (.inr ⟨h.1, fun y js' e => by cases e; exact absurd ⟨y, rfl⟩ hj, h.2⟩)
      · intro y js' e; cases e; exact hj ⟨y, rfl⟩

theorem moved_del' {J pend is t y js u} (hn : ∀ x is', is ≠ .del x :: is')
    (h : movedI J pend is t (.del y :: js) u = true) : y ∈ pend ∧ movedI J (pend.erase y) is t js u = true := by
  rw [movedI] at h
  · simpa using h
  · intro x is' e; exact hn x is' e

theorem moved_let {J pend is t x o e' js u} (hn : ∀ x is', is ≠ .del x :: is')
    (h : movedI J pend is t (.vdecl x o e' :: js) u = true) :
    ∃ e is', is = .vdecl x o e :: is' ∧ x ∉ pend ∧ ((e = e' ∧ movedI J pend is' t js u = true) ∨
      ∃ k y ys l, e = .ctor k true ys ∧ e' = .reuse y k ys l ∧ y ∈ pend ∧ movedI J (pend.erase y) is' t js u = true) := by
  cases is with
  | nil => rw [movedI] at h <;> simp_all
  | cons i is =>
    cases i with
    | del x => exact absurd rfl (hn x is)
    | vdecl x1 o1 e1 =>
      by_cases hr : ∃ k ys y k' ys' l, e1 = .ctor k true ys ∧ e' = .reuse y k' ys' l
      · obtain ⟨k, ys, y, k', ys', l, e1, e2⟩ := hr
        subst e1; subst e2
        rw [movedI] at h
        simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true', List.contains_eq_mem,
          decide_eq_false_iff_not, reduceCtorEq, ite_false] at h
        obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, _⟩, ⟨⟨h5, h6⟩, h7⟩, h8⟩ := h
        subst h1; subst h2; subst h5; subst h6
        exact ⟨_, is, rfl, h3, .inr ⟨k, y, ys, l, rfl, rfl, h7, h8⟩⟩
      · rw [movedI] at h
        · simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true', List.contains_eq_mem,
            decide_eq_false_iff_not] at h
          obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, _⟩, h4⟩ := h
          subst h1; subst h2
          refine ⟨e1, is, rfl, h3, ?_⟩
          split at h4
          · rename_i e; exact .inl ⟨e, h4⟩
          · cases h4
        · intro k ys y k' ys' l e1 e2; exact hr ⟨k, ys, y, k', ys', l, e1, e2⟩
    | _ => rw [movedI] at h <;> simp_all [sameI]

theorem moved_jdecl {J pend is t j ps b' js u} (hn : ∀ x is', is ≠ .del x :: is')
    (h : movedI J pend is t (.jdecl j ps b' :: js) u = true) :
    ∃ b is', is = .jdecl j ps b :: is' ∧ (∀ p, p ∈ ps → p.x ∉ waiting J j) ∧ movedB J (waiting J j) b b' = true ∧
      movedI J pend is' t js u = true := by
  cases is with
  | nil => rw [movedI] at h <;> simp_all
  | cons i is =>
    cases i with
    | del x => exact absurd rfl (hn x is)
    | jdecl j1 ps1 b1 =>
      rw [movedI] at h
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      obtain ⟨⟨⟨⟨h1, h2⟩, h5⟩, h3⟩, h4⟩ := h
      subst h1; subst h2
      exact ⟨b1, is, rfl, fun p hp => by simpa using List.all_eq_true.1 h5 p hp, h3, h4⟩
    | _ => rw [movedI] at h <;> simp_all [sameI]

/-- An instruction that is no `let`, join point or `del`. -/
def simple : Instr → Bool
  | .vdecl .. | .jdecl .. | .del .. => false
  | _ => true

theorem moved_simple {J pend is t i js u} (hs : simple i = true) (hn : ∀ x is', is ≠ .del x :: is')
    (h : movedI J pend is t (i :: js) u = true) :
    ∃ is', is = i :: is' ∧ movedI J pend is' t js u = true := by
  cases is with
  | nil => cases i <;> simp [simple] at hs <;> rw [movedI] at h <;> simp_all
  | cons i1 is =>
    have key : sameI i1 i = true ∧ movedI J pend is t js u = true := by
      cases i1 with
      | del x => exact absurd rfl (hn x is)
      | _ => cases i <;> simp [simple] at hs <;> rw [movedI] at h <;> simp_all [sameI]
    exact ⟨is, by rw [sameI_eq key.1], key.2⟩

theorem moved_nil {J pend is t u} (hn : ∀ x is', is ≠ .del x :: is') (h : movedI J pend is t [] u = true) :
    is = [] ∧ movedT J pend t u = true := by
  cases is with
  | nil => rw [movedI] at h; exact ⟨rfl, h⟩
  | cons i is =>
    cases i with
    | del x => exact absurd rfl (hn x is)
    | _ => rw [movedI] at h <;> simp_all

/-! ## Their join points -/

/-- The same join point, its body moved. -/
def BlockOk (J : List (Nat × List Nat)) (b b' : Block) : Prop :=
  b.j = b'.j ∧ b.params = b'.params ∧ (∀ p, p ∈ b.params → p.x ∉ waiting J b.j) ∧
    movedB J (waiting J b.j) b.body b'.body = true

inductive BlocksOk (J : List (Nat × List Nat)) : List Block → List Block → Prop where
  | nil : BlocksOk J [] []
  | cons {b b' l l'} : BlockOk J b b' → BlocksOk J l l' → BlocksOk J (b :: l) (b' :: l')

theorem BlocksOk.append {J l l' m m'} (h : BlocksOk J l l') (h' : BlocksOk J m m') : BlocksOk J (l ++ m) (l' ++ m') := by
  induction h with
  | nil => exact h'
  | cons h1 _ ih => exact .cons h1 ih

theorem BlocksOk.find {J l l' j b'} (h : BlocksOk J l l') (hf : l'.find? (·.j == j) = some b') :
    ∃ b, l.find? (·.j == j) = some b ∧ BlockOk J b b' := by
  induction h with
  | nil => cases hf
  | @cons b1 b1' l l' h1 _ ih =>
    simp only [List.find?_cons] at hf ⊢
    rw [h1.1]
    cases he : (b1'.j == j) with
    | true => rw [he] at hf; cases hf; exact ⟨b1, rfl, h1⟩
    | false => rw [he] at hf; exact ih hf

theorem BlocksOk.find' {J l l' j b} (h : BlocksOk J l l') (hf : l.find? (·.j == j) = some b) :
    ∃ b', l'.find? (·.j == j) = some b' ∧ BlockOk J b b' := by
  induction h with
  | nil => cases hf
  | @cons b1 b1' l l' h1 _ ih =>
    simp only [List.find?_cons] at hf ⊢
    rw [← h1.1]
    cases he : (b1.j == j) with
    | true => rw [he] at hf; cases hf; exact ⟨b1', rfl, h1⟩
    | false => rw [he] at hf; exact ih hf

theorem blocksI_cons {i is} (hs : simple i = true) : blocksI (i :: is) = blocksI is := by
  cases i <;> simp [simple] at hs <;> rw [blocksI]

mutual
theorem blocks_movedI {J pend is t js u} (h : movedI J pend is t js u = true) :
    BlocksOk J (blocksI is ++ blocksT t) (blocksI js ++ blocksT u) := by
  by_cases hd : ∃ x is', is = .del x :: is'
  · obtain ⟨x, is', e⟩ := hd
    subst e
    rcases moved_del h with ⟨js', e, h1⟩ | ⟨y, js', e, _, h1⟩ | ⟨_, _, h1⟩
    · subst e; have := blocks_movedI h1; simpa only [blocksI] using this
    · subst e; have := blocks_movedI h1; simpa only [blocksI] using this
    · have := blocks_movedI h1; simpa only [blocksI] using this
  · have hn : ∀ x is', is ≠ .del x :: is' := fun x is' e => hd ⟨x, is', e⟩
    match js, h with
    | [], h =>
      obtain ⟨e, h1⟩ := moved_nil hn h
      subst e; have := blocks_movedT h1; simpa only [blocksI, List.nil_append] using this
    | .del y :: js, h => have := blocks_movedI (moved_del' hn h).2; simpa only [blocksI] using this
    | .vdecl x o e' :: js, h =>
      obtain ⟨e, is', e1, _, ⟨_, h1⟩ | ⟨k, y, ys, _, _, _, _, h1⟩⟩ := moved_let hn h <;> subst e1 <;>
        (have := blocks_movedI h1; simpa only [blocksI] using this)
    | .jdecl j ps b' :: js, h =>
      obtain ⟨b, is', e1, h0, h1, h2⟩ := moved_jdecl hn h
      subst e1
      simp only [blocksI, List.cons_append, List.append_assoc]
      exact .cons ⟨rfl, rfl, h0, h1⟩ (.append (blocks_movedB h1) (blocks_movedI h2))
    | .set x i y :: js, h | .setTag x k :: js, h | .sset x k y :: js, h | .inc x n :: js, h | .dec x n :: js, h =>
      obtain ⟨is', e1, h1⟩ := moved_simple (by rfl) hn h
      subst e1
      rw [blocksI_cons (by rfl), blocksI_cons (by rfl)]; exact blocks_movedI h1
termination_by sizeOf is + sizeOf t + sizeOf js + sizeOf u
theorem blocks_movedT {J pend t u} (h : movedT J pend t u = true) : BlocksOk J (blocksT t) (blocksT u) := by
  match t, h with
  | .ret a, h => cases u <;> simp_all [movedT, blocksT, BlocksOk.nil]
  | .jmp .., h => cases u <;> simp_all [movedT, blocksT, BlocksOk.nil]
  | .unreachable, h => cases u <;> simp_all [movedT, blocksT, BlocksOk.nil]
  | .case x as, h =>
    match u, h with
    | .case x' as', h =>
      simp only [movedT, Bool.and_eq_true] at h
      simpa only [blocksT] using blocks_movedA h.2
    | .ret _, h => simp [movedT] at h
    | .jmp .., h => simp [movedT] at h
    | .unreachable, h => simp [movedT] at h
termination_by sizeOf t + sizeOf u
theorem blocks_movedA {J pend as as'} (h : movedA J pend as as' = true) : BlocksOk J (blocksA as) (blocksA as') := by
  match as, as', h with
  | [], [], _ => simpa [blocksA] using BlocksOk.nil
  | .ctor k r b :: as, .ctor k' r' b' :: as', h =>
    simp only [movedA, Bool.and_eq_true] at h
    simpa only [blocksA] using BlocksOk.append (blocks_movedB h.1.2) (blocks_movedA h.2)
  | .default b :: as, .default b' :: as', h =>
    simp only [movedA, Bool.and_eq_true] at h
    simpa only [blocksA] using BlocksOk.append (blocks_movedB h.1) (blocks_movedA h.2)
  | [], _ :: _, h => simp [movedA] at h
  | .ctor .. :: _, [], h => simp [movedA] at h
  | .default _ :: _, [], h => simp [movedA] at h
  | .ctor .. :: _, .default _ :: _, h => simp [movedA] at h
  | .default _ :: _, .ctor .. :: _, h => simp [movedA] at h
termination_by sizeOf as + sizeOf as'
theorem blocks_movedB {J pend b b'} (h : movedB J pend b b' = true) : BlocksOk J (blocksB b) (blocksB b') := by
  match b, b', h with
  | .mk is t, .mk js u, h =>
    simp only [movedB] at h
    simpa only [blocksB] using blocks_movedI h
termination_by sizeOf b + sizeOf b'
end

/-! ## The two heaps -/

/-- `G` is `H` without some of its objects. -/
def Less (G H : Heap) : Prop := ∀ a, G a = none ∨ G a = H a

/-- What a step leaves alone: the objects only `H` has, but for those at `at_`. -/
def Still (G H : Heap) (at_ : Nat → Prop) (G' H' : Heap) : Prop :=
  ∀ a, G a = none → H a ≠ none → ¬ at_ a → H' a = H a ∧ G' a = none

/-- The cells of the variables `pend`: there in the new run, freed in the old one, each its own. -/
structure Pend (G H : Heap) (e : Env) (pend : List Nat) : Prop where
  gone : ∀ x, x ∈ pend → ∀ a, e x = .ptr a → G a = none ∧ H a ≠ none
  apart : ∀ x y, x ∈ pend → y ∈ pend → x ≠ y → ∀ a, e x = .ptr a → e y ≠ .ptr a
  nodup : pend.Nodup

def cells (e : Env) (pend : List Nat) (a : Nat) : Prop := ∃ x, x ∈ pend ∧ e x = .ptr a

theorem Less.some {G H a c} (h : Less G H) (hc : G a = some c) : H a = some c := by
  rcases h a with h1 | h1
  · rw [hc] at h1; cases h1
  · rw [← h1, hc]

theorem Less.none {G H a} (h : Less G H) (hc : H a = none) : G a = none := by
  rcases h a with h1 | h1
  · exact h1
  · rw [h1, hc]

theorem Less.set {G H a} (h : Less G H) (x) : Less (G.set a x) (H.set a x) := by
  intro b
  by_cases e : b = a
  · subst e; right; simp
  · rw [Heap.set_ne _ _ e, Heap.set_ne _ _ e]; exact h b

/-- A step that changes one object both heaps have, or makes one. -/
theorem still_set {G H a x at_} (h : G a ≠ none ∨ H a = none) : Still G H at_ (G.set a x) (H.set a x) := by
  intro b h1 h2 _
  have e : b ≠ a := fun e => by subst e; rcases h with h | h <;> simp_all
  rw [Heap.set_ne _ _ e, Heap.set_ne _ _ e]; exact ⟨rfl, h1⟩

theorem Still.refl {G H at_} : Still G H at_ G H := fun _ h1 _ _ => ⟨rfl, h1⟩

theorem Still.trans {G H G1 H1 G2 H2 at_ at1} (h : Still G H at_ G1 H1) (h' : Still G1 H1 at1 G2 H2)
    (hat : ∀ a, G a = none → H a ≠ none → ¬ at_ a → ¬ at1 a) : Still G H at_ G2 H2 := by
  intro a h1 h2 h3
  obtain ⟨h4, h5⟩ := h a h1 h2 h3
  obtain ⟨h6, h7⟩ := h' a h5 (by rw [h4]; exact h2) (hat a h1 h2 h3)
  exact ⟨h6.trans h4, h7⟩

theorem Pend.still {G H e pend G' H'} (h : Pend G H e pend) (hs : Still G H (fun _ => False) G' H') :
    Pend G' H' e pend := by
  refine ⟨fun x hx a ha => ?_, h.apart, h.nodup⟩
  obtain ⟨h1, h2⟩ := h.gone x hx a ha
  obtain ⟨h3, h4⟩ := hs a h1 h2 (fun h => h)
  exact ⟨h4, by rw [h3]; exact h2⟩

theorem Pend.bind {G H e pend x v} (h : Pend G H e pend) (hx : x ∉ pend) : Pend G H (upd e x v) pend := by
  have he : ∀ y, y ∈ pend → upd e x v y = e y := fun y hy => upd_ne _ _ fun e => hx (by subst e; exact hy)
  refine ⟨fun y hy a ha => h.gone y hy a (by rw [← he y hy]; exact ha), fun y z hy hz hyz a ha => ?_, h.nodup⟩
  rw [he z hz]; exact h.apart y z hy hz hyz a (by rw [← he y hy]; exact ha)

theorem cells_bind {e pend x v} (hx : x ∉ pend) (a) : cells (upd e x v) pend a ↔ cells e pend a := by
  have he : ∀ y, y ∈ pend → upd e x v y = e y := fun y hy => upd_ne _ _ fun e => hx (by subst e; exact hy)
  exact ⟨fun ⟨y, hy, h⟩ => ⟨y, hy, by rw [← he y hy]; exact h⟩, fun ⟨y, hy, h⟩ => ⟨y, hy, by rw [he y hy]; exact h⟩⟩

theorem Pend.bindAll {G H pend} : ∀ {ps : List Param} {vs e}, Pend G H e pend → (∀ p, p ∈ ps → p.x ∉ pend) →
    Pend G H (Own.bindAll e ps vs) pend ∧ ∀ a, cells (Own.bindAll e ps vs) pend a ↔ cells e pend a
  | [], vs, e, h, _ => by simpa [Own.bindAll] using h
  | p :: ps, [], e, h, _ => by simpa [Own.bindAll] using h
  | p :: ps, v :: vs, e, h, hp => by
    obtain ⟨h1, h2⟩ := (h.bind (v := v) (hp p (List.mem_cons_self ..))).bindAll (ps := ps) (vs := vs)
      fun q hq => hp q (List.mem_cons_of_mem _ hq)
    exact ⟨h1, fun a => (h2 a).trans (cells_bind (hp p (List.mem_cons_self ..)) a)⟩

theorem Pend.same {G H e P R} (h : Pend G H e P) (hs : Own.same P R = true) :
    Pend G H e R ∧ ∀ a, cells e R a → cells e P a := by
  simp only [Own.same, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.contains_eq_mem] at hs
  obtain ⟨⟨h1, h2⟩, _⟩ := hs
  exact ⟨⟨fun x hx => h.gone x (h2 x hx), fun x y hx hy => h.apart x y (h2 x hx) (h2 y hy), h1⟩,
    fun a ⟨x, hx, ha⟩ => ⟨x, h2 x hx, ha⟩⟩

/-- The old run frees the cell of `x`. -/
theorem Pend.add {G H e pend x a} (h : Pend G H e pend) (hx : x ∉ pend) (he : e x = .ptr a) (hg : G a ≠ none)
    (hh : H a ≠ none) : Pend (G.set a none) H e (x :: pend) := by
  have key : ∀ y, y ∈ pend → e y ≠ .ptr a := fun y hy e1 => hg (h.gone y hy a e1).1
  refine ⟨fun y hy b hb => ?_, fun y z hy hz hyz b hb hb' => ?_, List.nodup_cons.2 ⟨hx, h.nodup⟩⟩
  · rcases List.mem_cons.1 hy with e1 | hy
    · subst e1; rw [he] at hb; cases hb; exact ⟨by simp, hh⟩
    · obtain ⟨h1, h2⟩ := h.gone y hy b hb
      refine ⟨?_, h2⟩
      by_cases e1 : b = a
      · subst e1; simp
      · rw [Heap.set_ne _ _ e1]; exact h1
  · rcases List.mem_cons.1 hy with e1 | hy1 <;> rcases List.mem_cons.1 hz with e2 | hz1
    · exact hyz (by rw [e1, e2])
    · rw [e1, he] at hb; cases hb; exact key z hz1 hb'
    · rw [e2, he] at hb'; cases hb'; exact key y hy1 hb
    · exact h.apart y z hy1 hz1 hyz b hb hb'

theorem Pend.addImm {G H e pend x n} (h : Pend G H e pend) (hx : x ∉ pend) (he : e x = .imm n) :
    Pend G H e (x :: pend) := by
  refine ⟨fun y hy b hb => ?_, fun y z hy hz hyz b hb hb' => ?_, List.nodup_cons.2 ⟨hx, h.nodup⟩⟩
  · rcases List.mem_cons.1 hy with e1 | hy
    · subst e1; rw [he] at hb; cases hb
    · exact h.gone y hy b hb
  · rcases List.mem_cons.1 hy with e1 | hy <;> rcases List.mem_cons.1 hz with e2 | hz
    · exact hyz (by rw [e1, e2])
    · subst e1; rw [he] at hb; cases hb
    · subst e2; rw [he] at hb'; cases hb'
    · exact h.apart y z hy hz hyz b hb hb'

/-- The new run comes to the cell of `y`, frees it or writes it. -/
theorem Pend.take {G H e pend y G' H'} (h : Pend G H e pend) (hy : y ∈ pend)
    (hs : Still G H (fun a => e y = .ptr a) G' H') : Pend G' H' e (pend.erase y) := by
  have hm : ∀ x, x ∈ pend.erase y → x ∈ pend ∧ x ≠ y := fun x hx =>
    ⟨List.mem_of_mem_erase hx, fun e => by subst e; exact (h.nodup.not_mem_erase) hx⟩
  refine ⟨fun x hx a ha => ?_, fun x z hx hz => h.apart x z (hm x hx).1 (hm z hz).1, h.nodup.erase y⟩
  obtain ⟨h1, h2⟩ := h.gone x (hm x hx).1 a ha
  obtain ⟨h3, h4⟩ := hs a h1 h2 (h.apart x y (hm x hx).1 hy (hm x hx).2 a ha)
  exact ⟨h4, by rw [h3]; exact h2⟩

theorem cells_erase {e pend y a} (hc : ¬ cells e pend a) : ¬ cells e (pend.erase y) a :=
  fun ⟨x, hx, ha⟩ => hc ⟨x, List.mem_of_mem_erase hx, ha⟩

/-! ## One step in both -/

theorem drop_less {H vs r} (d : Drop H vs r) : ∀ {G}, Less G H → ∀ {H'}, r = some H' →
    ∃ r', Drop G vs r' ∧ (r' = none ∨ ∃ G', r' = some G' ∧ Less G' H' ∧ Still G H (fun _ => False) G' H') := by
  induction d with
  | nil H => intro G h H' e; cases e; exact ⟨_, .nil G, .inr ⟨G, rfl, h, .refl⟩⟩
  | imm _ ih => intro G h H' e; obtain ⟨r', h1, h2⟩ := ih h e; exact ⟨r', .imm h1, h2⟩
  | dead _ => intro G h H' e; cases e
  | @pers H a vs c r ha h0 _ ih =>
    intro G h H' e
    rcases h a with h1 | h1
    · exact ⟨none, .dead h1, .inl rfl⟩
    · obtain ⟨r', h2, h3⟩ := ih h e; exact ⟨r', .pers (h1.trans ha) h0 h2, h3⟩
  | @dec H a vs c k r ha hk _ ih =>
    intro G h H' e
    rcases h a with h1 | h1
    · exact ⟨none, .dead h1, .inl rfl⟩
    · obtain ⟨r', h2, h3⟩ := ih (h.set _) e
      refine ⟨r', .dec (h1.trans ha) hk h2, h3.imp_right fun ⟨G', h4, h5, h6⟩ => ⟨G', h4, h5, ?_⟩⟩
      exact (still_set (at_ := fun _ => False) (.inl (by rw [h1, ha]; simp))).trans h6 fun _ _ _ h => h
  | @free H a vs c r ha hk _ ih =>
    intro G h H' e
    rcases h a with h1 | h1
    · exact ⟨none, .dead h1, .inl rfl⟩
    · obtain ⟨r', h2, h3⟩ := ih (h.set _) e
      refine ⟨r', .free (h1.trans ha) hk h2, h3.imp_right fun ⟨G', h4, h5, h6⟩ => ⟨G', h4, h5, ?_⟩⟩
      exact (still_set (at_ := fun _ => False) (.inl (by rw [h1, ha]; simp))).trans h6 fun _ _ _ h => h

/-- How a run of the old code ends beside one of the new. -/
def After (G H : Heap) (at_ : Nat → Prop) (r' r : Out) : Prop :=
  r' = .bad ∨ (r = .confused ∧ r' = .confused) ∨
    ∃ G' H' v, r = .ok H' v ∧ r' = .ok G' v ∧ Less G' H' ∧ Still G H at_ G' H'

theorem After.trans {G H G1 H1 at_ at0 at1 r' r} (h : Still G H at0 G1 H1) (h' : After G1 H1 at1 r' r)
    (h0 : ∀ a, at0 a → at_ a) (h1 : ∀ a, G a = none → H a ≠ none → ¬ at_ a → ¬ at1 a) : After G H at_ r' r := by
  rcases h' with h' | h' | ⟨G', H', v, e1, e2, h2, h3⟩
  · exact .inl h'
  · exact .inr (.inl h')
  · refine .inr (.inr ⟨G', H', v, e1, e2, h2, ?_⟩)
    exact Still.trans (at_ := at_) (fun a h4 h5 h6 => h a h4 h5 fun h7 => h6 (h0 a h7)) h3 h1

theorem eval_less {P Q : Prog} (hw : Q.toWorld = P.toWorld) {G H e ex r} (h : Less G H) (hr : Eval Q H e ex r)
    (hb : r ≠ .bad) : ∃ r', Eval P G e ex r' ∧ After G H (fun _ => False) r' r := by
  have ok : ∀ {H' v G'}, Less G' H' → Still G H (fun _ => False) G' H' →
      After G H (fun _ => False) (.ok G' v) (.ok H' v) := fun h1 h2 => .inr (.inr ⟨_, _, _, rfl, rfl, h1, h2⟩)
  have conf : After G H (fun _ => False) .confused .confused := .inr (.inl ⟨rfl, rfl⟩)
  cases hr with
  | imm => exact ⟨_, .imm, ok h .refl⟩
  | ctor ha => exact ⟨_, .ctor (h.none ha), ok (h.set _) (still_set (.inr ha))⟩
  | frame ha => exact ⟨_, .frame (h.none ha), ok (h.set _) (still_set (.inr ha))⟩
  | reuseNew hx hl ha => exact ⟨_, .reuseNew hx hl (h.none ha), ok (h.set _) (still_set (.inr ha))⟩
  | @reuse x t ys l a c hx hc h0 hz hl =>
    rcases h a with h1 | h1
    · exact ⟨_, .reuseBad hx (fun c hc => by rw [h1] at hc; cases hc), .inl rfl⟩
    · exact ⟨_, .reuse hx (h1.trans hc) h0 hz hl, ok (h.set _) (still_set (.inl (by rw [h1, hc]; simp)))⟩
  | reuseBad | reuseNone | reuseOther => exact absurd rfl hb
  | @proj i x a c v hx hc hv =>
    rcases h a with h1 | h1
    · exact ⟨_, .projDead hx h1, .inl rfl⟩
    · exact ⟨_, .proj hx (h1.trans hc) hv, ok h .refl⟩
  | projDead => exact absurd rfl hb
  | @projNone i x a c hx hc hv =>
    rcases h a with h1 | h1
    · exact ⟨_, .projDead hx h1, .inl rfl⟩
    · exact ⟨_, .projNone hx (h1.trans hc) hv, conf⟩
  | projImm hx => exact ⟨_, .projImm hx, conf⟩
  | @elem d x i a c n v hx hc hi hv =>
    rcases h a with h1 | h1
    · exact ⟨_, .elemDead hx h1, .inl rfl⟩
    · exact ⟨_, .elem hx (h1.trans hc) hi hv, ok h .refl⟩
  | @elemElse d x i a c H1 hx hc hi hv =>
    rcases h a with h1 | h1
    · exact ⟨_, .elemDead hx h1, .inl rfl⟩
    · cases h2 : e.arg d with
      | imm n =>
        rw [h2] at hv; cases hv
        rw [← h2]; exact ⟨_, .elemElse hx (h1.trans hc) hi (by rw [h2]; rfl), ok h .refl⟩
      | ptr b =>
        rw [h2] at hv; simp only [oneMore, Option.map_eq_some_iff] at hv
        obtain ⟨k, hk, hv⟩ := hv
        rcases h b with h3 | h3
        · exact ⟨_, .elemElseDead hx (h1.trans hc) hi (by rw [h2]; simp [oneMore, h3]), .inl rfl⟩
        · have h4 : oneMore G (e.arg d) = some (if k.count = 0 then G else G.set b (some { k with count := k.count + 1 })) := by
            rw [h2]; simp [oneMore, h3.trans hk]
          rw [← h2]
          subst hv
          split at h4 <;> rename_i h5
          · rw [ite_eq_left h5]; exact ⟨_, .elemElse hx (h1.trans hc) hi h4, ok h .refl⟩
          · rw [ite_eq_right h5]
            exact ⟨_, .elemElse hx (h1.trans hc) hi h4, ok (h.set _) (still_set (.inl (by rw [h3, hk]; simp)))⟩
  | elemElseDead => exact absurd rfl hb
  | elemDead => exact absurd rfl hb
  | elemImm hx => exact ⟨_, .elemImm hx, conf⟩
  | @scalar k x a c hx hc =>
    rcases h a with h1 | h1
    · exact ⟨_, .scalarDead hx h1, .inl rfl⟩
    · exact ⟨_, .scalar hx (h1.trans hc), ok h .refl⟩
  | scalarImm hx => exact ⟨_, .scalarImm hx, ok h .refl⟩
  | scalarNone hx => exact ⟨_, .scalarNone hx, conf⟩
  | scalarDead => exact absurd rfl hb
  | @const f =>
    have : Q.const f = P.const f := by rw [hw]
    rw [this]; exact ⟨_, .const, ok h .refl⟩
  | @interp f =>
    have : Q.interp f = P.interp f := by rw [hw]
    rw [this]; exact ⟨_, .interp, ok h .refl⟩
  | @pap f _ _ ha =>
    have : Q.lit f = P.lit f := by rw [hw]
    rw [this]; exact ⟨_, .pap (h.none ha), ok (h.set _) (still_set (.inr ha))⟩
  | @leaf s a t ha =>
    have : Q.lit s = P.lit s := by rw [hw]
    rw [this]; exact ⟨_, .leaf (t := t) (h.none ha), ok (h.set _) (still_set (.inr ha))⟩
  | papHeld => exact absurd rfl hb
  | @papOnce f =>
    have : Q.const ("closure " ++ f) = P.const ("closure " ++ f) := by rw [hw]
    rw [this]; exact ⟨_, .papOnce, ok h .refl⟩
  | @leafOnce s =>
    have : Q.const ("literal " ++ s) = P.const ("literal " ++ s) := by rw [hw]
    rw [this]; exact ⟨_, .leafOnce, ok h .refl⟩
  | boxed hx ha hn => exact ⟨_, .boxed hx (h.none ha) hn, ok (h.set _) (still_set (.inr ha))⟩
  | boxedPtr hx => exact ⟨_, .boxedPtr hx, conf⟩
  | @unbox l k x a c hx hc ht =>
    rcases h a with h1 | h1
    · exact ⟨_, .unboxDead hx h1, .inl rfl⟩
    · exact ⟨_, .unbox hx (h1.trans hc) ht, ok h .refl⟩
  | unboxDead => exact absurd rfl hb
  | @unboxOther l k x a c hx hc ht =>
    rcases h a with h1 | h1
    · exact ⟨_, .unboxDead hx h1, .inl rfl⟩
    · exact ⟨_, .unboxOther hx (h1.trans hc) ht, conf⟩
  | unboxImm hx => exact ⟨_, .unboxImm hx, conf⟩
  | num => exact ⟨_, .num, ok h .refl⟩
  | small hx => exact ⟨_, .small hx, ok h .refl⟩
  | smallPtr hx => exact ⟨_, .smallPtr hx, conf⟩
  | @isShared x a c hx hc =>
    rcases h a with h1 | h1
    · exact ⟨_, .isSharedDead hx h1, .inl rfl⟩
    · exact ⟨_, .isShared hx (h1.trans hc), ok h .refl⟩
  | isSharedDead => exact absurd rfl hb
  | isSharedImm hx => exact ⟨_, .isSharedImm hx, conf⟩

/-! ## Whole runs -/

/-- Code compiled elsewhere cannot tell that an object is missing when it can't get to it from what it is
given, and leaves such an object alone. -/
structure Blind (w : World) : Prop where
  extern : ∀ {f H vs H' v G}, w.extern f H vs H' v → Less G H → (∀ a, From G vs a → G a ≠ none) →
    ∃ G', w.extern f G vs G' v ∧ Less G' H' ∧ Still G H (fun _ => False) G' H'
  apply : ∀ {H vs H' v G}, w.apply H vs H' v → Less G H → (∀ a, From G vs a → G a ≠ none) →
    ∃ G', w.apply G vs G' v ∧ Less G' H' ∧ Still G H (fun _ => False) G' H'

/-- `Q` is `P` with frees moved, in each function apart. -/
structure Newer (P Q : Prog) : Prop where
  world : Q.toWorld = P.toWorld
  fns : ∀ f, (P.fns f = none ∧ Q.fns f = none) ∨ ∃ g g', P.fns f = some g ∧ Q.fns f = some g' ∧ g'.sig = g.sig ∧
    ∃ J, movedB J [] g.body g'.body = true

/-- How a run of the old code goes beside one of the new that is stopped, or ends, after `n` steps: it goes
bad; or it comes to the same after as many. -/
def Beside (P : Prog) (n : Nat) (c : Conf) (G H : Heap) (at_ : Nat → Prop) (r : Out) : Prop :=
  (∃ m, Run P m c .bad) ∨ ∃ r', Run P n c r' ∧ ((r = .confused ∧ r' = .confused) ∨ (r = .more ∧ r' = .more) ∨
    ∃ G' H' v, r = .ok H' v ∧ r' = .ok G' v ∧ Less G' H' ∧ Still G H at_ G' H')

theorem Beside.trans {P n c G H G1 H1 at_ at0 at1 r} (h : Still G H at0 G1 H1) (h' : Beside P n c G1 H1 at1 r)
    (h0 : ∀ a, at0 a → at_ a) (h1 : ∀ a, G a = none → H a ≠ none → ¬ at_ a → ¬ at1 a) : Beside P n c G H at_ r := by
  rcases h' with h' | ⟨r', h2, h' | h' | ⟨G', H', v, e1, e2, h3, h4⟩⟩
  · exact .inl h'
  · exact .inr ⟨r', h2, .inl h'⟩
  · exact .inr ⟨r', h2, .inr (.inl h')⟩
  · refine .inr ⟨r', h2, .inr (.inr ⟨G', H', v, e1, e2, h3, ?_⟩)⟩
    exact Still.trans (at_ := at_) (fun a h4 h5 h6 => h a h4 h5 fun h7 => h6 (h0 a h7)) h4 h1

theorem Beside.mono {P n c G H at_ at1 r} (h : Beside P n c G H at_ r) (hm : ∀ a, at_ a → at1 a) :
    Beside P n c G H at1 r :=
  h.trans (at0 := fun _ => False) .refl (fun _ h => h.elim) fun a _ _ h1 h2 => h1 (hm a h2)

/-- What a run of the rest is to one of the whole. -/
theorem Beside.lift {P n c c' G H at_ r} (k : Nat → Nat) (h : Beside P n c G H at_ r)
    (f : ∀ m r', Run P m c r' → Run P (k m) c' r') : Beside P (k n) c' G H at_ r := by
  rcases h with ⟨m, h⟩ | ⟨r', h, h1⟩
  · exact .inl ⟨_, f m _ h⟩
  · exact .inr ⟨r', f n _ h, h1⟩

def Sim (P : Prog) (n : Nat) : Conf → Out → Prop
  | .call f H vs, r => ∀ G, Less G H → r ≠ .bad → Beside P n (.call f G vs) G H (fun _ => False) r
  | .code g' H e js u, r => ∀ g J is G pend t, g'.sig = g.sig → movedB J [] g.body g'.body = true → Less G H →
      Pend G H e pend → movedI J pend is t js u = true → r ≠ .bad →
      Beside P n (.code g G e is t) G H (cells e pend) r

/-- The frees the old code does first. -/
theorem lead {P : Prog} {n : Nat} {g : Fn} {J H e js u r}
    (base : ∀ is G pend t, (∀ x is', is = .del x :: is' → (∃ js', js = .del x :: js') ∨
      ∃ y js', js = .del y :: js' ∧ y ∈ pend) → Less G H → Pend G H e pend → movedI J pend is t js u = true →
      Beside P n (.code g G e is t) G H (cells e pend) r) :
    ∀ is G pend t, Less G H → Pend G H e pend → movedI J pend is t js u = true →
      Beside P n (.code g G e is t) G H (cells e pend) r := by
  intro is
  induction is with
  | nil => intro G pend t h1 h2 h3; exact base [] G pend t (fun _ _ e => by cases e) h1 h2 h3
  | cons i is ih =>
    intro G pend t h1 h2 h3
    by_cases hd : ∃ x, i = .del x
    · obtain ⟨x, e1⟩ := hd
      subst e1
      rcases moved_del h3 with ⟨js', e1, _⟩ | ⟨y, js', e1, hy, _⟩ | ⟨hx, _, h4⟩
      · exact base _ G pend t (fun x' is' e2 => by cases e2; exact .inl ⟨js', e1⟩) h1 h2 h3
      · exact base _ G pend t (fun x' is' e2 => .inr ⟨y, js', e1, hy⟩) h1 h2 h3
      · cases he : e x with
        | imm n =>
          have h6 := (ih G (x :: pend) t h1 (h2.addImm hx he) h4).lift id fun _ _ h => .delImm he h
          refine h6.trans (at0 := fun _ => False) .refl (fun _ h => h.elim) fun a _ _ h7 => ?_
          rintro ⟨y, hy, h8⟩
          rcases List.mem_cons.1 hy with e1 | hy
          · subst e1; rw [he] at h8; cases h8
          · exact h7 ⟨y, hy, h8⟩
        | ptr a =>
          by_cases hc : ∃ c, G a = some c ∧ c.count = 1
          · obtain ⟨c, hc, hn⟩ := hc
            have hl : Less (G.set a none) H := by
              intro b
              by_cases e1 : b = a
              · subst e1; left; simp
              · rw [Heap.set_ne _ _ e1]; exact h1 b
            have h6 := (ih (G.set a none) (x :: pend) t hl
              (h2.add hx he (by rw [hc]; simp) (by rw [h1.some hc]; simp)) h4).lift id fun _ _ h => .del he hc hn h
            refine h6.trans (at0 := fun _ => False) (G := G) (H := H) ?_ (fun _ h => h.elim) ?_
            · intro b h7 h8 _
              have e1 : b ≠ a := fun e => by subst e; rw [hc] at h7; cases h7
              exact ⟨rfl, by rw [Heap.set_ne _ _ e1]; exact h7⟩
            · intro b h7 h8 h9
              rintro ⟨y, hy, h10⟩
              rcases List.mem_cons.1 hy with e1 | hy
              · subst e1; rw [he] at h10; cases h10; rw [hc] at h7; cases h7
              · exact h9 ⟨y, hy, h10⟩
          · exact .inl ⟨0, .delBad he fun c h5 h6 => hc ⟨c, h5, h6⟩⟩
    · exact base _ G pend t (fun x is' e2 => by cases e2; exact absurd ⟨x, rfl⟩ hd) h1 h2 h3

theorem movedB_mk {J pend b b'} : movedB J pend b b' = movedI J pend b.is b.tm b'.is b'.tm := by
  cases b; cases b'; simp [movedB, Body.is, Body.tm]

theorem Pend.nil (G H e) : Pend G H e [] := ⟨fun x h => (by cases h), fun x _ h => (by cases h), List.nodup_nil⟩

theorem tag_less {G H v k p} (h : Less G H) (ht : tagOf H v = some (k, p)) :
    (∃ a, v = .ptr a ∧ G a = none) ∨ tagOf G v = some (k, p) := by
  cases v with
  | imm n => exact .inr ht
  | ptr a =>
    rcases h a with h1 | h1
    · exact .inl ⟨a, rfl, h1⟩
    · right; simpa only [tagOf, h1] using ht

theorem pick_moved {J pend t} : ∀ {as as' : List Alt}, movedA J pend as as' = true →
    (pick t as' = none → pick t as = none) ∧
    (∀ k r b', pick t as' = some (.ctor k r b') → ∃ b, pick t as = some (.ctor k r b) ∧ movedB J pend b b' = true) ∧
    (∀ b', pick t as' = some (.default b') → ∃ b, pick t as = some (.default b) ∧ movedB J pend b b' = true)
  | [], [], _ => ⟨fun _ => rfl, fun _ _ _ h => (by cases h), fun _ h => (by cases h)⟩
  | .ctor k r b :: as, .ctor k' r' b' :: as', h => by
    simp only [movedA, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
    subst h1; subst h2
    have ih := pick_moved (t := t) h4
    simp only [pick]
    split
    · exact ⟨fun h => (by cases h), fun k r b1 h => (by cases h; exact ⟨b, rfl, h3⟩), fun b1 h => (by cases h)⟩
    · exact ih
  | .default b :: as, .default b' :: as', h => by
    simp only [movedA, Bool.and_eq_true] at h
    obtain ⟨h3, h4⟩ := h
    obtain ⟨i1, i2, i3⟩ := pick_moved (t := t) h4
    simp only [pick]
    cases h5 : pick t as' with
    | none =>
      rw [i1 h5]
      exact ⟨fun h => (by cases h), fun k r b1 h => (by cases h), fun b1 h => (by cases h; exact ⟨b, rfl, h3⟩)⟩
    | some a =>
      cases a with
      | ctor k r b1 =>
        obtain ⟨b2, h6, h7⟩ := i2 k r b1 h5
        rw [h6]
        exact ⟨fun h => (by cases h), fun k r b1 h => (by cases h; exact ⟨b2, rfl, h7⟩), fun b1 h => (by cases h)⟩
      | default b1 =>
        obtain ⟨b2, h6, h7⟩ := i3 b1 h5
        rw [h6]
        exact ⟨fun h => (by cases h), fun k r b1 h => (by cases h), fun b1 h => (by cases h; exact ⟨b2, rfl, h7⟩)⟩
  | [], _ :: _, h => by simp [movedA] at h
  | .ctor .. :: _, [], h => by simp [movedA] at h
  | .default _ :: _, [], h => by simp [movedA] at h
  | .ctor .. :: _, .default _ :: _, h => by simp [movedA] at h
  | .default _ :: _, .ctor .. :: _, h => by simp [movedA] at h

/-- Every run of the new program that ends well, or on a confused value, is one of the old program, or the
old one goes bad. -/
theorem sim {P Q : Prog} (hB : Blind P.toWorld) (hN : Newer P Q) {n c r} (hr : Run Q n c r) :
    Sim P n c r := by
  have hsig : ∀ f, Q.sig f = P.sig f := fun f => by rw [hN.world]
  -- the head of the old code is no `del` when that of the new is none
  have nodel : ∀ {pend : List Nat} {is js : List Instr}, (∀ x is', is = .del x :: is' → (∃ js', js = .del x :: js') ∨
      ∃ y js', js = .del y :: js' ∧ y ∈ pend) → (∀ y js', js ≠ .del y :: js') → ∀ x is', is ≠ .del x :: is' := by
    intro pend is js h1 h2 x is' e
    rcases h1 x is' e with ⟨js', h3⟩ | ⟨y, js', h3, _⟩
    · exact h2 _ _ h3
    · exact h2 _ _ h3
  -- a step that leaves `v` in `x`, and the rest
  have next : ∀ {n : Nat} {g' : Fn} {H1 e x v js u r} {g : Fn} {J is G H G1 pend t}, Sim P n (.code g' H1 (upd e x v) js u) r →
      g'.sig = g.sig → movedB J [] g.body g'.body = true → Less G1 H1 → Still G H (fun _ => False) G1 H1 →
      Pend G H e pend → x ∉ pend → movedI J pend is t js u = true → r ≠ .bad →
      Beside P n (.code g G1 (upd e x v) is t) G H (cells e pend) r := by
    intro n g' H1 e x v js u r g J is G H G1 pend t ih h1 h2 h3 h4 h5 h6 h7 h8
    exact (ih g J is G1 pend t h1 h2 h3 ((h5.still h4).bind h6) h7 h8).trans h4 (fun _ h => h.elim)
      fun a _ _ h11 h12 => h11 ((cells_bind h6 a).1 h12)
  -- a step on an object both have, and the rest
  have step : ∀ {n : Nat} {g' : Fn} {H1 e js u r} {g : Fn} {J is G H G1 pend t}, Sim P n (.code g' H1 e js u) r →
      g'.sig = g.sig → movedB J [] g.body g'.body = true → Less G1 H1 → Still G H (fun _ => False) G1 H1 →
      Pend G H e pend → movedI J pend is t js u = true → r ≠ .bad →
      Beside P n (.code g G1 e is t) G H (cells e pend) r := by
    intro n g' H1 e js u r g J is G H G1 pend t ih h1 h2 h3 h4 h5 h7 h8
    exact (ih g J is G1 pend t h1 h2 h3 (h5.still h4) h7 h8).trans h4 (fun _ h => h.elim) fun a _ _ h11 h12 => h11 h12
  -- the new code writes a cell the old one has freed
  have reuse : ∀ {G H e pend y k ys l H1 v}, Less G H → Pend G H e pend → y ∈ pend →
      Eval Q H e (.reuse y k ys l) (.ok H1 v) → ∃ G1, Eval P G e (.ctor k true ys) (.ok G1 v) ∧ Less G1 H1 ∧
        Still G H (fun a => e y = .ptr a) G1 H1 := by
    intro G H e pend y k ys l H1 v h1 h2 hy he
    cases he with
    | reuseNew hx _ ha =>
      exact ⟨_, .ctor (h1.none ha), h1.set _, fun b h3 h4 _ => still_set (at_ := fun _ => False) (.inr ha) b h3 h4 id⟩
    | @reuse _ _ _ _ a c hx hc _ _ _ =>
      refine ⟨_, .ctor (h2.gone y hy a hx).1, h1.set _, fun b h3 h4 h5 => ?_⟩
      have e1 : b ≠ a := fun e => h5 (by rw [e]; exact hx)
      rw [Heap.set_ne _ _ e1, Heap.set_ne _ _ e1]; exact ⟨rfl, h3⟩
  induction hr with
  | @stop c =>
    cases c with
    | call f H vs => intro G _ _; exact .inr ⟨_, .stop, .inr (.inl ⟨rfl, rfl⟩)⟩
    | code g' H e js u => intro g J is G pend t _ _ _ _ _ _; exact .inr ⟨_, .stop, .inr (.inl ⟨rfl, rfl⟩)⟩
  | @fn n f H vs g' r hf hl ha _ ih =>
    intro G hG hr
    rcases hN.fns f with ⟨_, h1⟩ | ⟨g, g1, h1, h2, h3, J, h4⟩
    · rw [hf] at h1; cases h1
    · rw [hf] at h2; cases h2
      have h6 := ih g J g.body.is G [] g.body.tm h3 h4 hG (.nil ..) (by rw [← movedB_mk]; exact h4) hr
      rw [h3] at h6 hl
      exact (h6.lift (· + 1) fun _ _ h => .fn h1 hl (by rw [← hsig]; exact ha) h).mono fun a ⟨x, hx, _⟩ => by cases hx
  | dangling | unheld => intro _ _ h; exact absurd rfl h
  | misgiven ha => intro G _ _; exact .inr ⟨_, .misgiven (by rw [← hsig]; exact ha), .inl ⟨rfl, rfl⟩⟩
  | miscounted hl => intro G _ _; exact .inr ⟨_, .miscounted (by rw [← hsig]; exact hl), .inl ⟨rfl, rfl⟩⟩
  | @extern f H vs H' v hf ha hl hh hx =>
    intro G hG _
    have h0 : P.fns f = none := by
      rcases hN.fns f with ⟨h1, _⟩ | ⟨g, g1, _, h2, _⟩
      · exact h1
      · rw [hf] at h2; cases h2
    by_cases hc : ∃ a, From G vs a ∧ G a = none
    · obtain ⟨a, h1, h2⟩ := hc
      exact .inl ⟨0, .dangling (by rw [← hsig]; exact ha) (by rw [← hsig]; exact hl) h1 h2⟩
    · have hx : P.extern f H vs H' v := by rw [← hN.world]; exact hx
      obtain ⟨G', h1, h2, h3⟩ := hB.extern hx hG fun a h4 h5 => hc ⟨a, h4, h5⟩
      have hh : HeldIn G (heldV (P.sig f).params vs) := fun a hm => by
        rw [hsig] at hh
        obtain ⟨c, h4, h5⟩ := hh a hm
        rcases hG a with h6 | h6
        · exact absurd ⟨a, .root (heldV_mem hm), h6⟩ hc
        · exact ⟨c, h6.trans h4, h5⟩
      exact .inr ⟨_, .extern h0 (by rw [← hsig]; exact ha) (by rw [← hsig]; exact hl) hh h1,
        .inr (.inr ⟨G', H', v, rfl, rfl, h2, h3⟩)⟩
  | bad => intro _ _ _ _ _ _ _ _ _ _ _ h; exact absurd rfl h
  | @confused g' H e x o ex js u hx =>
    intro g J is G pend t h1 h2 hG hp hm _
    refine lead (fun is G pend t hd hG hp hm => ?_) is G pend t hG hp hm
    obtain ⟨e1, is', e2, h3, ⟨e3, _⟩ | ⟨_, _, _, _, _, e3, _⟩⟩ := moved_let (nodel hd fun _ _ e => by cases e) hm
    · subst e2; subst e3
      obtain ⟨r', h5, h6⟩ := eval_less hN.world hG hx (by simp)
      rcases h6 with e4 | ⟨_, e4⟩ | ⟨_, _, _, e4, _⟩
      · subst e4; exact .inl ⟨0, .bad h5⟩
      · subst e4; exact .inr ⟨_, .confused h5, .inl ⟨rfl, rfl⟩⟩
      · cases e4
    · subst e3; cases hx
  | @bind n g' H e x js u H1 v r o ex hx ho _ ih =>
    intro g J is G pend t h1 h2 hG hp hm hr
    refine lead (fun is G pend t hd hG hp hm => ?_) is G pend t hG hp hm
    obtain ⟨e1, is', e2, h3, ⟨e3, h4⟩ | ⟨k, y, ys, l, e3, e4, hy, h4⟩⟩ := moved_let (nodel hd fun _ _ e => by cases e) hm
    · subst e2; subst e3
      obtain ⟨r', h5, h6⟩ := eval_less hN.world hG hx (by simp)
      rcases h6 with e4 | ⟨e4, _⟩ | ⟨G1, H2, v', e4, e5, h7, h8⟩
      · subst e4; exact .inl ⟨0, .bad h5⟩
      · cases e4
      · cases e4; subst e5
        exact (next ih h1 h2 h7 h8 hp h3 h4 hr).lift id fun _ _ h => .bind h5 ho h
    · subst e2; subst e3; subst e4
      obtain ⟨G1, h5, h6, h7⟩ := reuse hG hp hy hx
      have hx' : x ∉ pend.erase y := fun h => h3 (List.mem_of_mem_erase h)
      have h10 := (ih g J is' G1 (pend.erase y) t h1 h2 h6 ((hp.take hy h7).bind hx') h4 hr).lift id
        fun _ _ h => .bind h5 ho h
      refine h10.trans h7 (fun a ha => ⟨y, hy, ha⟩) fun a _ _ h11 h12 => ?_
      exact cells_erase h11 ((cells_bind hx' a).1 h12)
  | callBad => intro _ _ _ _ _ _ _ _ _ _ _ h; exact absurd rfl h
  | @callConfused n g' H e x o f ys js u _ ih =>
    intro g J is G pend t h1 h2 hG hp hm _
    refine lead (fun is G pend t hd hG hp hm => ?_) is G pend t hG hp hm
    obtain ⟨e1, is', e2, h3, ⟨e3, _⟩ | ⟨_, _, _, _, _, e3, _⟩⟩ := moved_let (nodel hd fun _ _ e => by cases e) hm
    · subst e2; subst e3
      rcases ih G hG (by simp) with ⟨m, h5⟩ | ⟨r', h5, ⟨_, e4⟩ | ⟨e4, _⟩ | ⟨_, _, _, e4, _⟩⟩
      · exact .inl ⟨m, .callBad h5⟩
      · subst e4; exact .inr ⟨_, .callConfused h5, .inl ⟨rfl, rfl⟩⟩
      · cases e4
      · cases e4
    · cases e3
  | @callMore n g' H e x o f ys js u _ ih =>
    intro g J is G pend t h1 h2 hG hp hm _
    refine lead (fun is G pend t hd hG hp hm => ?_) is G pend t hG hp hm
    obtain ⟨e1, is', e2, h3, ⟨e3, _⟩ | ⟨_, _, _, _, _, e3, _⟩⟩ := moved_let (nodel hd fun _ _ e => by cases e) hm
    · subst e2; subst e3
      rcases ih G hG (by simp) with ⟨m, h5⟩ | ⟨r', h5, ⟨e4, _⟩ | ⟨_, e4⟩ | ⟨_, _, _, e4, _⟩⟩
      · exact .inl ⟨m, .callBad h5⟩
      · cases e4
      · subst e4; exact .inr ⟨_, .callMore h5, .inr (.inl ⟨rfl, rfl⟩)⟩
      · cases e4
    · cases e3
  | @call n g' H e x f ys js u H1 v r o m _ ho _ ih1 ih2 =>
    intro g J is G pend t h1 h2 hG hp hm hr
    refine lead (fun is G pend t hd hG hp hm => ?_) is G pend t hG hp hm
    obtain ⟨e1, is', e2, h3, ⟨e3, h4⟩ | ⟨_, _, _, _, _, e3, _⟩⟩ := moved_let (nodel hd fun _ _ e => by cases e) hm
    · subst e2; subst e3
      rcases ih1 G hG (by simp) with ⟨m, h5⟩ | ⟨r', h5, ⟨e4, _⟩ | ⟨e4, _⟩ | ⟨G1, H2, v', e4, e5, h7, h8⟩⟩
      · exact .inl ⟨m, .callBad h5⟩
      · cases e4
      · cases e4
      · cases e4; subst e5
        exact (next ih2 h1 h2 h7 h8 hp h3 h4 hr).lift (m + ·) fun _ _ h => .call h5 ho h
    · cases e3
  | @callMistyped n g' H e x f ys js u H1 v _ hv ih =>
    intro g J is G pend t h1 h2 hG hp hm _
    refine lead (fun is G pend t hd hG hp hm => ?_) is G pend t hG hp hm
    obtain ⟨e1, is', e2, h3, ⟨e3, h4⟩ | ⟨_, _, _, _, _, e3, _⟩⟩ := moved_let (nodel hd fun _ _ e => by cases e) hm
    · subst e2; subst e3
      rcases ih G hG (by simp) with ⟨m, h5⟩ | ⟨r', h5, ⟨e4, _⟩ | ⟨e4, _⟩ | ⟨G1, H2, v', e4, e5, h7, h8⟩⟩
      · exact .inl ⟨m, .callBad h5⟩
      · cases e4
      · cases e4
      · cases e4; subst e5; exact .inr ⟨_, .callMistyped h5 hv, .inl ⟨rfl, rfl⟩⟩
    · cases e3
  | @apply n g' H e x y ys js u H1 v r o hx ho _ ih =>
    intro g J is G pend t h1 h2 hG hp hm hr
    refine lead (fun is G pend t hd hG hp hm => ?_) is G pend t hG hp hm
    obtain ⟨e1, is', e2, h3, ⟨e3, h4⟩ | ⟨_, _, _, _, _, e3, _⟩⟩ := moved_let (nodel hd fun _ _ e => by cases e) hm
    · subst e2; subst e3
      by_cases hc : ∃ a, From G ((Arg.var y :: ys).map e.arg) a ∧ G a = none
      · obtain ⟨a, h5, h6⟩ := hc; exact .inl ⟨0, .applyDangling h5 h6⟩
      · have hx : P.apply H ((Arg.var y :: ys).map e.arg) H1 v := by rw [← hN.world]; exact hx
        obtain ⟨G1, h5, h7, h8⟩ := hB.apply hx hG fun a h4 h5 => hc ⟨a, h4, h5⟩
        exact (next ih h1 h2 h7 h8 hp h3 h4 hr).lift id fun _ _ h => .apply h5 ho h
    · cases e3
  | applyDangling => intro _ _ _ _ _ _ _ _ _ _ _ h; exact absurd rfl h
  | @applyMistyped g' H e x y ys js u H1 v hx hv =>
    intro g J is G pend t h1 h2 hG hp hm _
    refine lead (fun is G pend t hd hG hp hm => ?_) is G pend t hG hp hm
    obtain ⟨e1, is', e2, h3, ⟨e3, h4⟩ | ⟨_, _, _, _, _, e3, _⟩⟩ := moved_let (nodel hd fun _ _ e => by cases e) hm
    · subst e2; subst e3
      by_cases hc : ∃ a, From G ((Arg.var y :: ys).map e.arg) a ∧ G a = none
      · obtain ⟨a, h5, h6⟩ := hc; exact .inl ⟨0, .applyDangling h5 h6⟩
      · have hx : P.apply H ((Arg.var y :: ys).map e.arg) H1 v := by rw [← hN.world]; exact hx
        obtain ⟨G1, h5, h7, h8⟩ := hB.apply hx hG fun a h4 h5 => hc ⟨a, h4, h5⟩
        exact .inr ⟨_, .applyMistyped h5 hv, .inl ⟨rfl, rfl⟩⟩
    · cases e3
  | @mistyped g' H e x ex js u H1 v hx hv =>
    intro g J is G pend t h1 h2 hG hp hm _
    refine lead (fun is G pend t hd hG hp hm => ?_) is G pend t hG hp hm
    obtain ⟨e1, is', e2, h3, ⟨e3, h4⟩ | ⟨k, y, ys, l, e3, e4, hy, h4⟩⟩ := moved_let (nodel hd fun _ _ e => by cases e) hm
    · subst e2; subst e3
      obtain ⟨r', h5, h6⟩ := eval_less hN.world hG hx (by simp)
      rcases h6 with e4 | ⟨e4, _⟩ | ⟨G1, H2, v', e4, e5, h7, h8⟩
      · subst e4; exact .inl ⟨0, .bad h5⟩
      · cases e4
      · cases e4; subst e5; exact .inr ⟨_, .mistyped h5 hv, .inl ⟨rfl, rfl⟩⟩
    · subst e2; subst e3; subst e4
      obtain ⟨G1, h5, _⟩ := reuse hG hp hy hx
      exact .inr ⟨_, .mistyped h5 hv, .inl ⟨rfl, rfl⟩⟩
  | @jdecl n g' H e j ps b' js u r _ ih =>
    intro g J is G pend t h1 h2 hG hp hm hr
    refine lead (fun is G pend t hd hG hp hm => ?_) is G pend t hG hp hm
    obtain ⟨b, is', e1, _, _, h4⟩ := moved_jdecl (nodel hd fun _ _ e => by cases e) hm
    subst e1
    exact (step ih h1 h2 hG .refl hp h4 hr).lift id fun _ _ h => .jdecl h
  | @set n g' H e x i y js u a c r hx hc hn hi _ ih =>
    intro g J is G pend t h1 h2 hG hp hm hr
    refine lead (fun is G pend t hd hG hp hm => ?_) is G pend t hG hp hm
    obtain ⟨is', e1, h4⟩ := moved_simple (by rfl) (nodel hd fun _ _ e => by cases e) hm
    subst e1
    rcases hG a with h5 | h5
    · exact .inl ⟨0, .setBad hx (fun c h6 => by rw [h5] at h6; cases h6)⟩
    · exact (step ih h1 h2 (hG.set _) (still_set (.inl (by rw [h5, hc]; simp))) hp h4 hr).lift id fun _ _ h => .set hx (h5.trans hc) hn hi h
  | setBad => intro _ _ _ _ _ _ _ _ _ _ _ h; exact absurd rfl h
  | @setConfused g' H e x i y js u hx =>
    intro g J is G pend t h1 h2 hG hp hm _
    refine lead (fun is G pend t hd hG hp hm => ?_) is G pend t hG hp hm
    obtain ⟨is', e1, h4⟩ := moved_simple (by rfl) (nodel hd fun _ _ e => by cases e) hm
    subst e1
    exact .inr ⟨_, .setConfused fun a c h5 h6 => hx a c h5 (hG.some h6), .inl ⟨rfl, rfl⟩⟩
  | @setTag n g' H e x k js u a c r hx hc hn _ ih =>
    intro g J is G pend t h1 h2 hG hp hm hr
    refine lead (fun is G pend t hd hG hp hm => ?_) is G pend t hG hp hm
    obtain ⟨is', e1, h4⟩ := moved_simple (by rfl) (nodel hd fun _ _ e => by cases e) hm
    subst e1
    rcases hG a with h5 | h5
    · exact .inl ⟨0, .setTagBad hx (fun c h6 => by rw [h5] at h6; cases h6)⟩
    · exact (step ih h1 h2 (hG.set _) (still_set (.inl (by rw [h5, hc]; simp))) hp h4 hr).lift id fun _ _ h => .setTag hx (h5.trans hc) hn h
  | setTagBad => intro _ _ _ _ _ _ _ _ _ _ _ h; exact absurd rfl h
  | @sset n g' H e x k y js u a c m w r hx hc hn hy hw _ ih =>
    intro g J is G pend t h1 h2 hG hp hm hr
    refine lead (fun is G pend t hd hG hp hm => ?_) is G pend t hG hp hm
    obtain ⟨is', e1, h4⟩ := moved_simple (by rfl) (nodel hd fun _ _ e => by cases e) hm
    subst e1
    rcases hG a with h5 | h5
    · exact .inl ⟨0, .ssetBad hx (fun c h6 => by rw [h5] at h6; cases h6)⟩
    · exact (step ih h1 h2 (hG.set _) (still_set (.inl (by rw [h5, hc]; simp))) hp h4 hr).lift id fun _ _ h => .sset hx (h5.trans hc) hn hy hw h
  | ssetBad => intro _ _ _ _ _ _ _ _ _ _ _ h; exact absurd rfl h
  | @ssetConfused g' H e x k y js u a hy =>
    intro g J is G pend t h1 h2 hG hp hm _
    refine lead (fun is G pend t hd hG hp hm => ?_) is G pend t hG hp hm
    obtain ⟨is', e1, h4⟩ := moved_simple (by rfl) (nodel hd fun _ _ e => by cases e) hm
    subst e1
    exact .inr ⟨_, .ssetConfused hy, .inl ⟨rfl, rfl⟩⟩
  | @setTagImm g' H e x k js u m hx =>
    intro g J is G pend t h1 h2 hG hp hm _
    refine lead (fun is G pend t hd hG hp hm => ?_) is G pend t hG hp hm
    obtain ⟨is', e1, h4⟩ := moved_simple (by rfl) (nodel hd fun _ _ e => by cases e) hm
    subst e1
    exact .inr ⟨_, .setTagImm hx, .inl ⟨rfl, rfl⟩⟩
  | @ssetImm g' H e x k y js u m hx =>
    intro g J is G pend t h1 h2 hG hp hm _
    refine lead (fun is G pend t hd hG hp hm => ?_) is G pend t hG hp hm
    obtain ⟨is', e1, h4⟩ := moved_simple (by rfl) (nodel hd fun _ _ e => by cases e) hm
    subst e1
    exact .inr ⟨_, .ssetImm hx, .inl ⟨rfl, rfl⟩⟩
  | @incImm n g' H e x n0 js u m r hx _ ih =>
    intro g J is G pend t h1 h2 hG hp hm hr
    refine lead (fun is G pend t hd hG hp hm => ?_) is G pend t hG hp hm
    obtain ⟨is', e1, h4⟩ := moved_simple (by rfl) (nodel hd fun _ _ e => by cases e) hm
    subst e1
    exact (step ih h1 h2 hG .refl hp h4 hr).lift id fun _ _ h => .incImm hx h
  | @incPers n g' H e x n0 js u a c r hx hc hn _ ih =>
    intro g J is G pend t h1 h2 hG hp hm hr
    refine lead (fun is G pend t hd hG hp hm => ?_) is G pend t hG hp hm
    obtain ⟨is', e1, h4⟩ := moved_simple (by rfl) (nodel hd fun _ _ e => by cases e) hm
    subst e1
    rcases hG a with h5 | h5
    · exact .inl ⟨0, .incBad hx h5⟩
    · exact (step ih h1 h2 hG .refl hp h4 hr).lift id fun _ _ h => .incPers hx (h5.trans hc) hn h
  | @inc n g' H e x n0 js u a c r hx hc hn _ ih =>
    intro g J is G pend t h1 h2 hG hp hm hr
    refine lead (fun is G pend t hd hG hp hm => ?_) is G pend t hG hp hm
    obtain ⟨is', e1, h4⟩ := moved_simple (by rfl) (nodel hd fun _ _ e => by cases e) hm
    subst e1
    rcases hG a with h5 | h5
    · exact .inl ⟨0, .incBad hx h5⟩
    · exact (step ih h1 h2 (hG.set _) (still_set (.inl (by rw [h5, hc]; simp))) hp h4 hr).lift id fun _ _ h => .inc hx (h5.trans hc) hn h
  | incBad => intro _ _ _ _ _ _ _ _ _ _ _ h; exact absurd rfl h
  | @dec n g' H e x n0 js u H1 r hd _ ih =>
    intro g J is G pend t h1 h2 hG hp hm hr
    refine lead (fun is G pend t hd' hG hp hm => ?_) is G pend t hG hp hm
    obtain ⟨is', e1, h4⟩ := moved_simple (by rfl) (nodel hd' fun _ _ e => by cases e) hm
    subst e1
    obtain ⟨r1, h5, h6⟩ := drop_less hd hG rfl
    rcases h6 with e2 | ⟨G1, e2, h7, h8⟩
    · subst e2; exact .inl ⟨0, .decBad h5⟩
    · subst e2
      exact (step ih h1 h2 h7 h8 hp h4 hr).lift id fun _ _ h => .dec h5 h
  | decBad => intro _ _ _ _ _ _ _ _ _ _ _ h; exact absurd rfl h
  | @delImm n g' H e x js u m r hx _ ih =>
    intro g J is G pend t h1 h2 hG hp hm hr
    refine lead (fun is G pend t hd hG hp hm => ?_) is G pend t hG hp hm
    -- the new code comes to a cell of `pend`
    have there : x ∈ pend → movedI J (pend.erase x) is t js u = true →
        Beside P n (.code g G e is t) G H (cells e pend) r := by
      intro hy h4
      exact (ih g J is G _ t h1 h2 hG (hp.take hy fun a h _ _ => ⟨rfl, h⟩) h4 hr).mono
        fun a ⟨y, h7, h8⟩ => ⟨y, List.mem_of_mem_erase h7, h8⟩
    by_cases h3 : ∃ x0 is', is = .del x0 :: is'
    · obtain ⟨x0, is', e1⟩ := h3
      subst e1
      rcases moved_del hm with ⟨js', e2, h4⟩ | ⟨y, js', e2, hy, h4⟩ | ⟨_, h5, _⟩
      · cases e2
        exact (step ih h1 h2 hG .refl hp h4 hr).lift id fun _ _ h => .delImm hx h
      · cases e2; exact there hy h4
      · obtain ⟨h6, h7⟩ := h5 x js rfl
        rcases hd _ _ rfl with ⟨js', e2⟩ | ⟨y, js', e2, hy⟩
        · cases e2; exact absurd rfl h6
        · cases e2; exact absurd hy h7
    · obtain ⟨hy, h4⟩ := moved_del' (fun x0 is' e => h3 ⟨x0, is', e⟩) hm
      exact there hy h4
  | @del n g' H e x js u a c r hx hc hn _ ih =>
    intro g J is G pend t h1 h2 hG hp hm hr
    refine lead (fun is G pend t hd hG hp hm => ?_) is G pend t hG hp hm
    have there : x ∈ pend → movedI J (pend.erase x) is t js u = true →
        Beside P n (.code g G e is t) G H (cells e pend) r := by
      intro hy h4
      have hl : Less G (H.set a none) := by
        intro b
        by_cases e1 : b = a
        · subst e1; exact .inl (hp.gone x hy b hx).1
        · rw [Heap.set_ne _ _ e1]; exact hG b
      have hs : Still G H (fun b => e x = .ptr b) G (H.set a none) := by
        intro b h5 _ h7
        have e1 : b ≠ a := fun e => h7 (by rw [e]; exact hx)
        rw [Heap.set_ne _ _ e1]; exact ⟨rfl, h5⟩
      exact (ih g J is G _ t h1 h2 hl (hp.take hy hs) h4 hr).trans hs (fun b h => ⟨x, hy, h⟩) fun b _ _ h7 => cells_erase h7
    by_cases h3 : ∃ x0 is', is = .del x0 :: is'
    · obtain ⟨x0, is', e1⟩ := h3
      subst e1
      rcases moved_del hm with ⟨js', e2, h4⟩ | ⟨y, js', e2, hy, h4⟩ | ⟨_, h5, _⟩
      · cases e2
        rcases hG a with h5 | h5
        · exact .inl ⟨0, .delBad hx (fun c h6 => by rw [h5] at h6; cases h6)⟩
        · exact (step ih h1 h2 (hG.set _) (still_set (.inl (by rw [h5, hc]; simp))) hp h4 hr).lift id fun _ _ h => .del hx (h5.trans hc) hn h
      · cases e2; exact there hy h4
      · obtain ⟨h6, h7⟩ := h5 x js rfl
        rcases hd _ _ rfl with ⟨js', e2⟩ | ⟨y, js', e2, hy⟩
        · cases e2; exact absurd rfl h6
        · cases e2; exact absurd hy h7
    · obtain ⟨hy, h4⟩ := moved_del' (fun x0 is' e => h3 ⟨x0, is', e⟩) hm
      exact there hy h4
  | delBad => intro _ _ _ _ _ _ _ _ _ _ _ h; exact absurd rfl h
  | @ret g' H e a ho =>
    intro g J is G pend t h1 h2 hG hp hm _
    refine lead (fun is G pend t hd hG hp hm => ?_) is G pend t hG hp hm
    obtain ⟨e1, h4⟩ := moved_nil (nodel hd fun _ _ e => by cases e) hm
    subst e1
    cases t with
    | ret a' =>
      simp only [movedT, Bool.and_eq_true, decide_eq_true_eq] at h4
      obtain ⟨e2, _⟩ := h4; subst e2
      exact .inr ⟨_, .ret (by rw [← h1]; exact ho), .inr (.inr ⟨G, H, _, rfl, rfl, hG, .refl⟩)⟩
    | _ => simp [movedT] at h4
  | @retConfused g' H e a ha ho =>
    intro g J is G pend t h1 h2 hG hp hm _
    refine lead (fun is G pend t hd hG hp hm => ?_) is G pend t hG hp hm
    obtain ⟨e1, h4⟩ := moved_nil (nodel hd fun _ _ e => by cases e) hm
    subst e1
    cases t with
    | ret a' =>
      simp only [movedT, Bool.and_eq_true, decide_eq_true_eq] at h4
      obtain ⟨e2, _⟩ := h4; subst e2
      exact .inr ⟨_, .retConfused ha (by rw [← h1]; exact ho), .inl ⟨rfl, rfl⟩⟩
    | _ => simp [movedT] at h4
  | @unreachable g' H e =>
    intro g J is G pend t h1 h2 hG hp hm _
    refine lead (fun is G pend t hd hG hp hm => ?_) is G pend t hG hp hm
    obtain ⟨e1, h4⟩ := moved_nil (nodel hd fun _ _ e => by cases e) hm
    subst e1
    cases t with
    | unreachable => exact .inr ⟨_, .unreachable, .inl ⟨rfl, rfl⟩⟩
    | _ => simp [movedT] at h4
  | @jmp n g' H e j ys b' r hb hl _ ih =>
    intro g J is G pend t h1 h2 hG hp hm hr
    refine lead (fun is G pend t hd hG hp hm => ?_) is G pend t hG hp hm
    obtain ⟨e1, h4⟩ := moved_nil (nodel hd fun _ _ e => by cases e) hm
    subst e1
    cases t with
    | jmp j1 ys1 =>
      simp only [movedT, Bool.and_eq_true, decide_eq_true_eq] at h4
      obtain ⟨⟨e2, e3⟩, h4⟩ := h4; subst e2; subst e3
      obtain ⟨b, h5, h8, h6, h10, h7⟩ := (blocks_movedB h2).find hb
      have hj : b.j = j1 := by simpa using List.find?_some h5
      rw [hj, h6] at h10
      rw [hj] at h7
      obtain ⟨hp1, hc1⟩ := hp.same h4
      obtain ⟨hp2, hc2⟩ := hp1.bindAll (vs := ys1.map (Env.arg e)) h10
      have h9 := ih g J b.body.is G _ b.body.tm h1 h2 hG hp2 (by rw [← movedB_mk]; exact h7) hr
      refine (h9.lift (· + 1) fun _ _ h => .jmp h5 (by rw [h6]; exact hl) (by rw [h6]; exact h)).mono
        fun a h => hc1 a ((hc2 a).1 h)
    | _ => simp [movedT] at h4
  | @lost g' H e j ys hb =>
    intro g J is G pend t h1 h2 hG hp hm _
    refine lead (fun is G pend t hd hG hp hm => ?_) is G pend t hG hp hm
    obtain ⟨e1, h4⟩ := moved_nil (nodel hd fun _ _ e => by cases e) hm
    subst e1
    cases t with
    | jmp j1 ys1 =>
      simp only [movedT, Bool.and_eq_true, decide_eq_true_eq] at h4
      obtain ⟨⟨e2, e3⟩, _⟩ := h4; subst e2; subst e3
      refine .inr ⟨_, .lost fun b h5 => ?_, .inl ⟨rfl, rfl⟩⟩
      obtain ⟨b', h6, h7⟩ := (blocks_movedB h2).find' h5
      rw [h7.2.1]; exact hb b' h6
    | _ => simp [movedT] at h4
  | caseBad => intro _ _ _ _ _ _ _ _ _ _ _ h; exact absurd rfl h
  | @caseCtor n g' H e x as p k b' r ht hk _ ih =>
    intro g J is G pend t h1 h2 hG hp hm hr
    refine lead (fun is G pend t hd hG hp hm => ?_) is G pend t hG hp hm
    obtain ⟨e1, h4⟩ := moved_nil (nodel hd fun _ _ e => by cases e) hm
    subst e1
    cases t with
    | case x1 as1 =>
      simp only [movedT, Bool.and_eq_true, decide_eq_true_eq] at h4
      obtain ⟨e2, h4⟩ := h4; subst e2
      rcases tag_less hG ht with ⟨a, h5, h6⟩ | h5
      · exact .inl ⟨0, .caseBad h5 h6⟩
      · obtain ⟨b, h6, h7⟩ := (pick_moved h4).2.1 _ _ _ hk
        exact (step ih h1 h2 hG .refl hp (by rw [← movedB_mk]; exact h7) hr).lift id fun _ _ h => .caseCtor h5 h6 h
    | _ => simp [movedT] at h4
  | @caseDefault n g' H e x as k p b' r ht hk _ ih =>
    intro g J is G pend t h1 h2 hG hp hm hr
    refine lead (fun is G pend t hd hG hp hm => ?_) is G pend t hG hp hm
    obtain ⟨e1, h4⟩ := moved_nil (nodel hd fun _ _ e => by cases e) hm
    subst e1
    cases t with
    | case x1 as1 =>
      simp only [movedT, Bool.and_eq_true, decide_eq_true_eq] at h4
      obtain ⟨e2, h4⟩ := h4; subst e2
      rcases tag_less hG ht with ⟨a, h5, h6⟩ | h5
      · exact .inl ⟨0, .caseBad h5 h6⟩
      · obtain ⟨b, h6, h7⟩ := (pick_moved h4).2.2 _ hk
        exact (step ih h1 h2 hG .refl hp (by rw [← movedB_mk]; exact h7) hr).lift id fun _ _ h => .caseDefault h5 h6 h
    | _ => simp [movedT] at h4
  | @caseNone g' H e x as k p ht hk =>
    intro g J is G pend t h1 h2 hG hp hm _
    refine lead (fun is G pend t hd hG hp hm => ?_) is G pend t hG hp hm
    obtain ⟨e1, h4⟩ := moved_nil (nodel hd fun _ _ e => by cases e) hm
    subst e1
    cases t with
    | case x1 as1 =>
      simp only [movedT, Bool.and_eq_true, decide_eq_true_eq] at h4
      obtain ⟨e2, h4⟩ := h4; subst e2
      rcases tag_less hG ht with ⟨a, h5, h6⟩ | h5
      · exact .inl ⟨0, .caseBad h5 h6⟩
      · exact .inr ⟨_, .caseNone h5 ((pick_moved h4).1 hk), .inl ⟨rfl, rfl⟩⟩
    | _ => simp [movedT] at h4
  | @caseKind g' H e x as k p k' q b' ht hk hne =>
    intro g J is G pend t h1 h2 hG hp hm _
    refine lead (fun is G pend t hd hG hp hm => ?_) is G pend t hG hp hm
    obtain ⟨e1, h4⟩ := moved_nil (nodel hd fun _ _ e => by cases e) hm
    subst e1
    cases t with
    | case x1 as1 =>
      simp only [movedT, Bool.and_eq_true, decide_eq_true_eq] at h4
      obtain ⟨e2, h4⟩ := h4; subst e2
      rcases tag_less hG ht with ⟨a, h5, h6⟩ | h5
      · exact .inl ⟨0, .caseBad h5 h6⟩
      · obtain ⟨b, h6, _⟩ := (pick_moved h4).2.1 _ _ _ hk
        exact .inr ⟨_, .caseKind h5 h6 hne, .inl ⟨rfl, rfl⟩⟩
    | _ => simp [movedT] at h4

/-- **The new version returns nothing the old one could not.** `Q` is `P` with some functions changed as the second
check allows. If the code of `P` does not go bad on this call, whatever `Q` returns `P` can return, with the same
objects in memory. (That the old code does not go bad is what Lean's compiler is trusted for, or `never_bad`
says of a `P` whose functions the first check accepts.) -/
theorem same_result {P Q : Prog} (hB : Blind P.toWorld) (hN : Newer P Q) {n f H vs H' v}
    (hr : Run Q n (.call f H vs) (.ok H' v)) (hg : ∀ m, ¬ Run P m (.call f H vs) .bad) :
    ∃ G', Run P n (.call f H vs) (.ok G' v) ∧ Less G' H' := by
  rcases sim hB hN hr H (fun a => .inr rfl) (by simp) with ⟨m, h1⟩ | ⟨r', h1, ⟨h2, _⟩ | ⟨h2, _⟩ | ⟨G', H1, v', h2, h3, h4, _⟩⟩
  · exact absurd h1 (hg m)
  · cases h2
  · cases h2
  · cases h2; subst h3; exact ⟨G', h1, h4⟩

/-- **It ends when the original does.** If a call of `Q` can still be running after entering `n` functions
and join points, so can the same call of `P`, unless that goes bad. So where every run of `P` is over by then, so is
every run of `Q`. -/
theorem same_length {P Q : Prog} (hB : Blind P.toWorld) (hN : Newer P Q) {n f H vs}
    (hr : Run Q n (.call f H vs) .more) (hg : ∀ m, ¬ Run P m (.call f H vs) .bad) : Run P n (.call f H vs) .more := by
  rcases sim hB hN hr H (fun a => .inr rfl) (by simp) with ⟨m, h1⟩ | ⟨r', h1, ⟨h2, _⟩ | ⟨_, h2⟩ | ⟨G', H1, v', h2, h3, h4, _⟩⟩
  · exact absurd h1 (hg m)
  · cases h2
  · subst h2; exact h1
  · cases h2

end Own

#print axioms Own.same_result
#print axioms Own.same_length
