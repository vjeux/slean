import Own.Forget

/-! # A field that a function never reads again, but to release it -/

namespace Own

/-! ## The check -/

/-- The object that `x` holds in state `p`, if the function has a reference to it. -/
def holder (p : St) (x : Nat) : Option Nat :=
  match lookup x p.env with
  | some (.ref s) => if 0 < (p.get s).own then some s else none
  | _ => none

/-- Whether `y` holds object `s`. -/
def itself (p : St) (s y : Nat) : Bool := lookup y p.env == some (.ref s)

/-- Whether `y` holds something that's there and isn't `s`. -/
def other (p : St) (s y : Nat) : Bool :=
  match lookup y p.env with
  | some (.ref t) => t != s && alive p t
  | some (.imm _) | some (.flag _) => true
  | _ => false

/-- The variables whose objects an expression looks at. -/
def Expr.looks : Expr → List Nat
  | .reuse x _ _ _ | .proj _ x | .scalar _ x | .unbox _ _ x | .isShared x => [x]
  | .elem d x _ => x :: argVar d
  | _ => []

/-- Whether the function has its reference to `s` still while a call runs, where the arguments are given away. -/
def keeps (c : Ctx) (p : St) (s : Nat) (f : String) (ys : List Arg) : Bool :=
  match findSig f c.callees with
  | some σ => match call (tidy p) σ ys with
    | .ok q => decide (0 < (q.get s).own)
    | .error _ => false
  | none => false

/-- What an instruction does with object `s`, whose field `i` nobody may read: `some true`: that's so after it, too; `some false`: the object is gone, or has another field `i`;
`none`: it may read the field. A variable of `Z` may get what's in the field. -/
def hides (c : Ctx) (Z : List Nat) (i x : Nat) (p : St) (s : Nat) : Instr → Option Bool
  | .vdecl z o ex => if z = x then none else match ex with
    | .call f ys => if (ys.flatMap argVar).all (other p s) && keeps c p s f ys then some true else none
    | .ap f ys => if (f :: ys.flatMap argVar).all (other p s) then some true else none
    | .proj k y => if other p s y || (itself p s y && (k != i || (o && Z.contains z))) then some true else none
    | .isShared y | .scalar _ y => if other p s y || itself p s y then some true else none
    | .reuse y _ _ l => if itself p s y then (if l.fields.contains i then none else some false) else if other p s y then some true else none
    | ex => if ex.looks.all (other p s) then some true else none
  | .jdecl .. => some true
  | .set y k _ => if itself p s y then some (k != i) else if other p s y then some true else none
  | .setTag y _ | .sset y _ _ => if other p s y || itself p s y then some true else none
  | .inc y _ => if other p s y then some true else none
  | .dec y n => if itself p s y then (if n = 1 then some false else none) else if other p s y then some true else none
  | .del y => if itself p s y then some false else if other p s y then some true else none

/-- What a block's variable `x` holds after a jump with these arguments; `d`, if it's none of the block's parameters. -/
def landed : List Param → List Arg → Arg → Nat → Arg
  | p :: ps, y :: ys, d, x => landed ps ys (if p.x = x then y else d) x
  | _, _, d, _ => d

/-- Whether `x` holds a number, or a tagged scalar. -/
def notThere (p : St) (x : Nat) : Bool :=
  match lookup x p.env with
  | some (.imm _) => true
  | some (.ref s) => (p.get s).immediate
  | _ => false

mutual
/-- Whether the code from here on, in state `p`, never reads field `i` of the object of `x` but to release it, until the object is gone or has another field `i`.
`C`: the variable that holds the object at a join point. -/
def hidI (c : Ctx) (C : List (Nat × Nat)) (Z : List Nat) (i x : Nat) (p : St) : List Instr → Term → Bool
  | [], t => hidT c C Z i x p t
  | a :: is, t =>
    match holder p x, step c.callees findSig p a with
    | some s, .ok q => match hides c Z i x p s a with
      | some true => decide (0 < (q.get s).own) && hidI c C Z i x q is t
      | some false => true
      | none => false
    | _, _ => false
termination_by is t => sizeOf is + sizeOf t
def hidT (c : Ctx) (C : List (Nat × Nat)) (Z : List Nat) (i x : Nat) (p : St) : Term → Bool
  | .ret _ => false
  | .unreachable => true
  | .case y as => match holder p x, p.var y with
    | some s, .ok w => (other p s y || itself p s y) && hidA c C Z i x p y w (named as) as
    | _, _ => false
  | .jmp j ys => match holder p x, c.blocks.find? (·.j == j) with
    | some s, some b => C.any fun (k, x') => k == j && match landed b.params ys (.var x') x' with
      | .var y => itself p s y
      | .erased => false
    | _, _ => false
termination_by t => sizeOf t
/-- The same of each alternative that's entered with an object in `x`. -/
def hidA (c : Ctx) (C : List (Nat × Nat)) (Z : List Nat) (i x : Nat) (p : St) (y : Nat) (w : Val) (names : List Nat) : List Alt → Bool
  | [] => true
  | .ctor k r b :: as => (match enter p y w names (some (k, r)) with | .ok (some q) => notThere q x || hidB c C Z i x q b | _ => true) && hidA c C Z i x p y w names as
  | .default b :: as => (match enter p y w names none with | .ok (some q) => notThere q x || hidB c C Z i x q b | _ => true) && hidA c C Z i x p y w names as
termination_by as => sizeOf as
def hidB (c : Ctx) (C : List (Nat × Nat)) (Z : List Nat) (i x : Nat) (p : St) : Body → Bool
  | .mk is t => hidI c C Z i x p is t
termination_by b => sizeOf b
end

/-- Whether that's so of each join point of `C`, in each state that it's entered in with an object in that variable. -/
def hidden (c : Ctx) (C : List (Nat × Nat)) (Z : List Nat) (i : Nat) : Bool :=
  C.all fun (j, x) => match c.blocks.find? (·.j == j) with
    | none => true
    | some b => c.cert.all fun (k, q) => k != j || notThere q x || hidB c C Z i x q b.body

theorem notThere_ok {P : Prog} {H : Heap} {F : Nat → List V} {top : Nat} {W : Outside} {gv : List V} {α : Nat → V} {e : Env} {p : St} (h : Sat P H F top W gv α e p) {x a}
    (hx : e x = .ptr a) : notThere p x = false := by
  cases hn : notThere p x with
  | false => rfl
  | true =>
    simp only [notThere] at hn
    split at hn
    · rename_i k hk; have := h.env _ _ hk; rw [hx] at this; cases k <;> simp [VRel, isPtr] at this
    · rename_i s hs
      obtain ⟨h1, h2⟩ := h.env _ _ hs
      obtain ⟨n, h3, _⟩ := (h.objs s h1).imm hn
      rw [hx, h3] at h2; cases h2
    · cases hn

theorem hidB_mk {c C Z i x p b} : hidB c C Z i x p b = hidI c C Z i x p b.is b.tm := by cases b; simp [hidB, Body.is, Body.tm]

/-! ## An object that nobody else gets to -/

section
variable {P : Prog} {H H1 : Heap} {F : Nat → List V} {W : Outside} {top : Nat} {gv : List V} {α : Nat → V} {e e' e1 : Env} {p q : St} {g : Fn} {cert : List (Nat × St)}
  {Z : List Nat} {s a : Nat} {c : Cell}

theorem Heap.set_set (H : Heap) (a x y) : (H.set a x).set a y = H.set a y := by funext z; simp only [Heap.set]; split <;> rfl

/-- What the function holds alone, nobody gets to from anywhere else: not from what it gives away either. -/
theorem Sat.unseen (h : Sat P H F top W gv α e p) (hs : s < p.objs.length) (ha : α s = .ptr a) (hc : H a = some c) (h1 : c.count = 1) (h2 : 0 < (p.get s).own) :
    Unseen P (fun b => b ≠ a ∧ ∀ d, H b = some d → F b = d.fields) H a c ∧ V.ptr a ∉ gv := by
  obtain ⟨_, hr, hw, _, hg⟩ := h.one hs ha hc h1 h2
  refine ⟨⟨fun b x hb hx v hv z hz => ?_, fun f z hz => ?_, fun f z hz => ?_, fun hb => hb.1 rfl, hc⟩, fun hm => by have := cnt_pos.2 hm; omega⟩
  · subst hz
    rw [← hb.2 x hx] at hv
    exact ⟨fun e => by subst e; have := h.inv.refs_of_mem hv; omega, fun d hd => h.plain_field hv hd⟩
  · obtain ⟨d, hd, h0⟩ := h.const.pers f z hz
    refine ⟨fun e => by subst e; rw [hc] at hd; cases hd; omega, fun d' hd' => ?_⟩
    rw [hd] at hd'; cases hd'
    exact Classical.byContradiction fun hne => (h.inv.full z d hd hne).2 h0
  · obtain ⟨h3, h4⟩ := h.const.held f z hz
    refine ⟨fun e => by subst e; omega, fun d hd => Classical.byContradiction fun hne => ?_⟩
    rcases h.full z d hd hne with ⟨h5, _⟩ | ⟨t, h5, h6⟩
    · exact h4 h5
    · obtain ⟨_, _, _, _, _, _, h7, _⟩ := h.opened_one h5 h6; omega

theorem itself_ok (h : Sat P H F top W gv α e p) (ha : α s = .ptr a) {y} (hy : itself p s y = true) : e y = .ptr a := by
  obtain ⟨_, h1⟩ := h.env y _ (by simpa [itself] using hy); rw [h1, ha]

theorem other_ok (h : Sat P H F top W gv α e p) (hs : s < p.objs.length) (ha : α s = .ptr a) (hc : H a = some c) (h1 : c.count = 1) (h2 : 0 < (p.get s).own)
    {y} (hy : other p s y = true) : e y ≠ .ptr a := by
  intro he
  simp only [other] at hy
  split at hy
  · rename_i t ht
    simp only [Bool.and_eq_true, bne_iff_ne, ne_eq] at hy
    obtain ⟨_, h3⟩ := h.env y _ ht
    exact hy.1 (h.alone hs ha hc h1 h2 (alive_sound hy.2) (h3.symm.trans he) (.refl a))
  · rename_i k ht
    have := h.env y _ ht; rw [he] at this; cases k <;> simp [VRel, isPtr] at this
  · rename_i t ht
    have := h.env y _ ht; rw [he] at this; simp [VRel] at this
  · cases hy

/-- An expression that doesn't look at an object does the same whatever that is, and leaves it as it is. -/
theorem eval_at {ex r} (hc : H a = some c) (hl : ∀ x, x ∈ ex.looks → e x ≠ .ptr a) (h : Eval P H e ex r) (hnb : r ≠ .bad) (d) :
    Eval P (H.set a (some d)) e ex (r.at a d) ∧ ∀ H' v, r = .ok H' v → H' a = some c := by
  have get : ∀ {b : Nat} {x : Nat}, x ∈ ex.looks → e x = .ptr b → b ≠ a := fun hx h1 e1 => hl _ hx (by rw [h1, e1])
  have new : ∀ {b : Nat} {n : Cell}, H b = none → (H.set a (some d)) b = none ∧ (H.set a (some d)).set b (some n) = (H.set b (some n)).set a (some d) ∧
      ∀ H' v, Out.ok (H.set b (some n)) (.ptr b) = .ok H' v → H' a = some c := by
    intro b n hb
    have hne : b ≠ a := fun e1 => by subst e1; rw [hc] at hb; cases hb
    exact ⟨by rw [Heap.set_ne _ _ hne]; exact hb, Heap.set_comm _ (Ne.symm hne) _ _, fun H' v e1 => by cases e1; rw [Heap.set_ne _ _ (Ne.symm hne)]; exact hc⟩
  have same : ∀ {v}, ∀ H' v', Out.ok H v = .ok H' v' → H' a = some c := fun H' v' e1 => by cases e1; exact hc
  have conf : ∀ H' v, Out.confused = .ok H' v → H' a = some c := fun _ _ e => by cases e
  cases h with
  | imm => exact ⟨.imm, same⟩
  | ctor h1 => obtain ⟨h2, h3, h4⟩ := new h1; exact ⟨by simp only [Out.at, ← h3]; exact .ctor h2, h4⟩
  | frame h1 => obtain ⟨h2, h3, h4⟩ := new h1; exact ⟨by simp only [Out.at, ← h3]; exact .frame h2, h4⟩
  | reuseNew h1 h2 h3 => obtain ⟨h4, h5, h6⟩ := new h3; exact ⟨by simp only [Out.at, ← h5]; exact .reuseNew h1 h2 h4, h6⟩
  | @reuse x t ys l b c' h1 h2 h3 h4 h5 =>
    have hb := get (by simp [Expr.looks]) h1
    refine ⟨?_, fun H' v e1 => by cases e1; rw [Heap.set_ne _ _ (Ne.symm hb)]; exact hc⟩
    simp only [Out.at]
    rw [← Heap.set_comm _ (Ne.symm hb)]
    exact .reuse h1 (by rw [Heap.set_ne _ _ hb]; exact h2) h3 h4 h5
  | proj h1 h2 h3 => exact ⟨.proj h1 (by rw [Heap.set_ne _ _ (get (by simp [Expr.looks]) h1)]; exact h2) h3, same⟩
  | projNone h1 h2 h3 => exact ⟨.projNone h1 (by rw [Heap.set_ne _ _ (get (by simp [Expr.looks]) h1)]; exact h2) h3, conf⟩
  | projImm h1 => exact ⟨.projImm h1, conf⟩
  | elem h1 h2 h3 h4 => exact ⟨.elem h1 (by rw [Heap.set_ne _ _ (get (by simp [Expr.looks]) h1)]; exact h2) h3 h4, same⟩
  | @elemElse dd x i b c' H1 h1 h2 h3 h4 =>
    have hb := get (by simp [Expr.looks]) h1
    cases dd with
    | erased => simp only [Env.arg, oneMore] at h4; cases h4; exact ⟨.elemElse h1 (by rw [Heap.set_ne _ _ hb]; exact h2) h3 rfl, same⟩
    | var y =>
      cases hy : e y with
      | imm n =>
        simp only [Env.arg, hy, oneMore] at h4; cases h4
        exact ⟨.elemElse h1 (by rw [Heap.set_ne _ _ hb]; exact h2) h3 (by simp [Env.arg, hy, oneMore]), same⟩
      | ptr z =>
        have hz := get (x := y) (by simp [Expr.looks, argVar]) hy
        simp only [Env.arg, hy, oneMore, Option.map_eq_some_iff] at h4
        obtain ⟨k, h5, h6⟩ := h4
        have h7 : (H.set a (some d)) z = some k := by rw [Heap.set_ne _ _ hz]; exact h5
        subst h6
        refine ⟨.elemElse h1 (by rw [Heap.set_ne _ _ hb]; exact h2) h3 ?_, fun H' v e1 => ?_⟩
        · simp only [Env.arg, hy, oneMore, h7, Option.map_some, Option.some.injEq]
          split
          · rfl
          · exact Heap.set_comm _ (Ne.symm hz) _ _
        · cases e1; split
          · exact hc
          · rw [Heap.set_ne _ _ (Ne.symm hz)]; exact hc
  | elemImm h1 => exact ⟨.elemImm h1, conf⟩
  | scalar h1 h2 => exact ⟨.scalar h1 (by rw [Heap.set_ne _ _ (get (by simp [Expr.looks]) h1)]; exact h2), same⟩
  | scalarImm h1 => exact ⟨.scalarImm h1, same⟩
  | scalarNone h1 => exact ⟨.scalarNone h1, conf⟩
  | const => exact ⟨.const, same⟩
  | interp => exact ⟨.interp, same⟩
  | pap h1 => obtain ⟨h2, h3, h4⟩ := new h1; exact ⟨by simp only [Out.at, ← h3]; exact .pap h2, h4⟩
  | papOnce => exact ⟨.papOnce, same⟩
  | leaf h1 => obtain ⟨h2, h3, h4⟩ := new h1; exact ⟨by simp only [Out.at, ← h3]; exact .leaf h2, h4⟩
  | leafOnce => exact ⟨.leafOnce, same⟩
  | boxed h1 h2 h3 => obtain ⟨h4, h5, h6⟩ := new h2; exact ⟨by simp only [Out.at, ← h5]; exact .boxed h1 h4 h3, h6⟩
  | boxedPtr h1 => exact ⟨.boxedPtr h1, conf⟩
  | unbox h1 h2 h3 => exact ⟨.unbox h1 (by rw [Heap.set_ne _ _ (get (by simp [Expr.looks]) h1)]; exact h2) h3, same⟩
  | unboxOther h1 h2 h3 => exact ⟨.unboxOther h1 (by rw [Heap.set_ne _ _ (get (by simp [Expr.looks]) h1)]; exact h2) h3, conf⟩
  | unboxImm h1 => exact ⟨.unboxImm h1, conf⟩
  | num => exact ⟨.num, same⟩
  | small h1 => exact ⟨.small h1, same⟩
  | smallPtr h1 => exact ⟨.smallPtr h1, conf⟩
  | isShared h1 h2 => exact ⟨.isShared h1 (by rw [Heap.set_ne _ _ (get (by simp [Expr.looks]) h1)]; exact h2), same⟩
  | isSharedImm h1 => exact ⟨.isSharedImm h1, conf⟩
  | reuseBad | reuseNone | reuseOther | projDead | elemElseDead | elemDead | scalarDead | papHeld | unboxDead | isSharedDead => exact absurd rfl hnb

/-- Another thing that nobody counts in the place of a number is released without a trace, too. -/
theorem drop_put {vs r} (h : Drop H vs r) : ∀ {H'}, r = some H' → ∀ {i n u}, vs[i]? = some (.imm n) → Uncounted H u → Drop H (vs.set i u) (some H') := by
  induction h with
  | nil => intro H' _ i n u hi; simp at hi
  | @imm H m vs r h1 ih =>
    intro H' e1 i n u hi hu
    cases i with
    | zero =>
      subst e1; simp only [List.set_cons_zero]
      cases u with
      | imm k => exact .imm h1
      | ptr b => obtain ⟨d, h2, h3⟩ := hu b rfl; exact .pers h2 h3 h1
    | succ i => simp only [List.set_cons_succ]; exact .imm (ih e1 (by simpa using hi) hu)
  | dead _ => intro H' e1; cases e1
  | pers h1 h2 _ ih =>
    intro H' e1 i n u hi hu
    cases i with
    | zero => simp at hi
    | succ i => simp only [List.set_cons_succ]; exact .pers h1 h2 (ih e1 (by simpa using hi) hu)
  | @dec H a vs c k r h1 h2 _ ih =>
    intro H' e1 i n u hi hu
    cases i with
    | zero => simp at hi
    | succ i =>
      simp only [List.set_cons_succ]
      refine .dec h1 h2 (ih e1 (by simpa using hi) fun b hb => ?_)
      obtain ⟨d, h3, h4⟩ := hu b hb
      exact ⟨d, by rw [Heap.set_ne _ _ fun e => by subst e; rw [h1] at h3; cases h3; omega]; exact h3, h4⟩
  | @free H a vs c r h1 h2 _ ih =>
    intro H' e1 i n u hi hu
    cases i with
    | zero => simp at hi
    | succ i =>
      simp only [List.set_cons_succ]
      refine .free h1 h2 ?_
      have h3 := ih e1 (i := c.fields.length + i) (n := n) (u := u)
        (by rw [List.getElem?_append_right (Nat.le_add_right ..), Nat.add_sub_cancel_left]; simpa using hi) fun b hb => by
          obtain ⟨d, h3, h4⟩ := hu b hb
          exact ⟨d, by rw [Heap.set_ne _ _ fun e => by subst e; rw [h1] at h3; cases h3; omega]; exact h3, h4⟩
      rwa [List.set_append_right _ _ (Nat.le_add_right ..), Nat.add_sub_cancel_left] at h3

theorem Adv.uncounted {H1 F1 u} (h : Adv W H F H1 F1) (hu : Uncounted H u) : Uncounted H1 u := fun b hb => by
  obtain ⟨d, h1, h2⟩ := hu b hb
  obtain ⟨_, d', h3, _, _, h4, _⟩ := h.keep b ⟨b, .inr ⟨d, h1, h2⟩, .refl b⟩ d h1
  exact ⟨d', h3, h4.2 h2⟩

/-! ## One instruction -/

/-- The state in which a call's arguments have been given away. -/
theorem call_sat {sigs} {z o f ys} (hs : ∀ f σ, findSig f sigs = some σ → P.sig f = σ) (h : Sat P H F top W [] α e p)
    (hq : step sigs findSig p (.vdecl z o (.call f ys)) = .ok q) :
    ∃ F1 W1 p1, findSig f sigs = some (P.sig f) ∧ call (tidy p) (P.sig f) ys = .ok p1 ∧ Sat P H F1 top W (ownedV (P.sig f).params (ys.map e.arg)) α e p1 ∧
      Pre P H F1 top W1 (P.sig f).params (ys.map e.arg) ∧ p1.objs.length = p.objs.length := by
  obtain ⟨q1, w, h1, e1⟩ := chk_let hq
  simp only [expr] at h1
  split at h1
  · cases h1
  · rename_i σ hσ
    have hσ' := hs f σ hσ
    subst hσ'
    obtain ⟨p1, h2, h1⟩ := bind_ok h1
    obtain ⟨ws, h3, _⟩ := bind_ok h1
    obtain ⟨hl, F1, s1, a1, f1, d1, hlen, hpre, _⟩ := call_ok (tidy_ok h).1 h2 h3
    exact ⟨F1, _, p1, hσ, h2, s1, hpre, by rw [hlen, tidy_len]⟩

/-- The state in which a closure and its arguments have been given away. -/
theorem apply_sat {sigs} {z o y ys} (h : Sat P H F top W [] α e p) (hq : step sigs findSig p (.vdecl z o (.ap y ys)) = .ok q) :
    ∃ F1 W1 p1, Sat P H F1 top W ((Arg.var y :: ys).map e.arg) α e p1 ∧ Pre P H F1 top W1 (given ((Arg.var y :: ys).map e.arg)) ((Arg.var y :: ys).map e.arg) ∧
      p1.objs.length = p.objs.length ∧ ∀ s, s < p.objs.length → (q.get s).own = (p1.get s).own := by
  obtain ⟨q1, w, h2, e1⟩ := chk_let hq
  subst e1
  simp only [expr] at h2
  obtain ⟨ws, h3, h2⟩ := bind_ok h2
  obtain ⟨p1, h4, h2⟩ := bind_ok h2
  obtain ⟨rfl, rfl⟩ : q1 = (result (tidy p1) o { own := 1 }).1 ∧ w = (result (tidy p1) o { own := 1 }).2 := by
    rw [Except.ok.inj h2]; exact ⟨rfl, rfl⟩
  have h0 := (tidy_ok h).1
  have hws := args_ok h0 h3
  obtain ⟨s0, f0, o0⟩ := noFlags_ok h0
  obtain ⟨F1, s1, a1, m1⟩ := consumeAll_ok (by rw [o0]; exact hws) s0 h4
  obtain ⟨s2, m2⟩ := tidy_ok s1
  have s2 := s2.gv_congr (gv' := ownedV (given ((Arg.var y :: ys).map e.arg)) ((Arg.var y :: ys).map e.arg))
    fun a => by rw [ownedV_given]; simp
  have hpre := s2.pre (tidy_nodeps p1) (ks := []) (fun a ha => by rw [borrowedV_given] at ha; cases ha)
    (fun a ha => by have := looseV_sub ha; rw [borrowedV_given] at this; cases this) (fun _ hs => by cases hs)
    (fun v hv => by rw [heldV_given] at hv; cases hv)
  have hl : p1.objs.length = p.objs.length := by rw [m1.len, o0, tidy_len]
  refine ⟨F1, _, tidy p1, by rw [ownedV_given] at s2; exact s2, hpre, by rw [tidy_len]; exact hl, fun s hs => ?_⟩
  cases o with
  | false => rfl
  | true => simp only [result, ite_true, St.get_bind]; rw [St.get_push, tidy_len, hl]; simp [Nat.ne_of_lt hs]

/-- A call that's given nothing of an object that the function holds does the same whatever is in that. -/
theorem call_beside (hL : Reached P) {ps : List Param} {vs : List V} {F1 W1 gv m f r} (hsig : (P.sig f).params = ps) (h : Sat P H F1 top W gv α e p) (hpre : Pre P H F1 top W1 ps vs)
    (hl : ps.length = vs.length) (hs : s < p.objs.length) (ha : α s = .ptr a) (hc : H a = some c) (h1 : c.count = 1) (h2 : 0 < (p.get s).own)
    (hv : V.ptr a ∉ vs) (hr : Run P m (.call f H vs) r) (hb : r ≠ .bad) (d) :
    Run P m (.call f (H.set a (some d)) vs) (r.at a d) ∧ ∀ H' v, r = .ok H' v → H' a = some c := by
  have key : argsOk ps vs = true → Run P m (.call f (H.set a (some d)) vs) (r.at a d) ∧ ∀ H' v, r = .ok H' v → H' a = some c := by
    intro hargs
    obtain ⟨u, _⟩ := h.unseen hs ha hc h1 h2
    obtain ⟨h3, h4⟩ := frame hL hr hb _ a c u (fun v hm b hb => by
      subst hb
      refine ⟨fun e1 => hv (e1 ▸ hm), fun x hx => Classical.byContradiction fun hne => ?_⟩
      obtain ⟨h5, h6⟩ := hpre.full b x hx hne
      rcases argsOk_mem hl hargs hm with h7 | h7
      · exact (hpre.priv b h5).2.2.2.1 h7
      · exact h6 h7) d
    exact ⟨h3, fun H' v e1 => by obtain ⟨_, _, h5, _⟩ := h4 H' v e1; exact h5.cell⟩
  cases hr with
  | stop => exact ⟨.stop, fun _ _ e => by cases e⟩
  | misgiven h3 => exact ⟨.misgiven h3, fun _ _ e => by cases e⟩
  | miscounted h3 => exact ⟨.miscounted h3, fun _ _ e => by cases e⟩
  | dangling | unheld => exact absurd rfl hb
  | fn _ _ h3 _ => exact key (hsig ▸ h3)
  | extern _ h3 _ _ _ => exact key (hsig ▸ h3)

theorem args_not {ys : List Arg} (h : ∀ y, y ∈ ys.flatMap argVar → e y ≠ .ptr a) : V.ptr a ∉ ys.map e.arg := fun hm => by
  obtain ⟨y, h1, h2⟩ := List.mem_map.1 hm
  cases y with
  | var x => exact h x (List.mem_flatMap.2 ⟨_, h1, List.mem_singleton.2 rfl⟩) h2
  | erased => cases h2

variable {i x n : Nat} {u : V} {ins : Instr} {r : Out} {now : Option Nat}

/-- What's known of the object with the hidden field, and of the two heaps. -/
structure Kept1 (P : Prog) (p : St) (H : Heap) (F : Nat → List V) (top : Nat) (W : Outside) (α : Nat → V) (e : Env) (i x n s a : Nat) (c : Cell) (u : V) : Prop where
  sat : Sat P H F top W [] α e p
  var : lookup x p.env = some (.ref s)
  own : 0 < (p.get s).own
  at_ : α s = .ptr a
  cell : H a = some c
  one : c.count = 1
  num : c.fields[i]? = some (.imm n)
  copy : Uncounted H u

section
variable (k : Kept1 P p H F top W α e i x n s a c u)
include k

theorem Kept1.lt : s < p.objs.length := (k.sat.env _ _ k.var).1
theorem Kept1.holds : e x = .ptr a := by rw [(k.sat.env _ _ k.var).2]; exact k.at_
theorem Kept1.it {y} (h : itself p s y = true) : e y = .ptr a := itself_ok k.sat k.at_ h
theorem Kept1.ne {y} (h : other p s y = true) : e y ≠ .ptr a := other_ok k.sat k.lt k.at_ k.cell k.one k.own h
theorem Kept1.far {b} (h : u = .ptr b) : b ≠ a := fun e1 => by obtain ⟨d, h1, h2⟩ := k.copy b h; subst e1; rw [k.cell] at h1; cases h1; have := k.one; omega
theorem Kept1.inside : i < c.fields.length := by
  rcases Nat.lt_or_ge i c.fields.length with h | h
  · exact h
  · have := k.num; rw [List.getElem?_eq_none h] at this; cases this

/-- Expressions that don't look at the object. -/
theorem Kept1.eval {ex} (hl : ∀ y, y ∈ ex.looks → e y ≠ .ptr a) (h : Eval P H e ex r) (hb : r ≠ .bad) :
    Eval P (H.set a (some (c.put i u))) e ex (r.at a (c.put i u)) ∧ ∀ H' v, r = .ok H' v → H' a = some c := eval_at k.cell hl h hb _

end

/-- What `hides` allows of an expression that isn't a call, in one word: it doesn't look at the object, or it's one of the four that may. -/
theorem hides_let {z o ex b} (h : hides ⟨g.callees, g.sig.ret, blocksB g.body, cert, g.sig.held⟩ Z i x p s (.vdecl z o ex) = some b)
    (h1 : ∀ f ys, ex ≠ .call f ys) (h2 : ∀ f ys, ex ≠ .ap f ys) : z ≠ x ∧ ((b = true ∧ ∀ y, y ∈ ex.looks → other p s y = true) ∨
      (b = true ∧ ∃ k y, ex = .proj k y ∧ itself p s y = true ∧ (k ≠ i ∨ (o = true ∧ Z.contains z = true))) ∨
      (b = true ∧ ∃ y, (ex = .isShared y ∨ ∃ k, ex = .scalar k y) ∧ itself p s y = true) ∨
      (b = false ∧ ∃ y t ys l, ex = .reuse y t ys l ∧ itself p s y = true ∧ i ∉ l.fields)) := by
  have one : ∀ {y : Nat}, other p s y = true → ∀ z, z ∈ [y] → other p s z = true := fun h z hz => by cases List.mem_singleton.1 hz; exact h
  simp only [hides] at h
  split at h
  · cases h
  rename_i hz
  refine ⟨hz, ?_⟩
  cases ex with
  | call f ys => exact absurd rfl (h1 f ys)
  | ap f ys => exact absurd rfl (h2 f ys)
  | proj k y =>
    simp only at h
    split at h
    · cases h; rename_i h3
      simp only [Bool.or_eq_true, Bool.and_eq_true, bne_iff_ne] at h3
      rcases h3 with h3 | ⟨h3, h4⟩
      · exact .inl ⟨rfl, one h3⟩
      · exact .inr (.inl ⟨rfl, k, y, rfl, h3, h4⟩)
    · cases h
  | isShared y | scalar _ y =>
    simp only at h
    split at h
    · cases h; rename_i h3
      simp only [Bool.or_eq_true] at h3
      rcases h3 with h3 | h3
      · exact .inl ⟨rfl, one h3⟩
      · exact .inr (.inr (.inl ⟨rfl, y, by simp, h3⟩))
    · cases h
  | reuse y t ys l =>
    simp only at h
    split at h
    · rename_i h3
      split at h
      · cases h
      · rename_i h4; cases h; exact .inr (.inr (.inr ⟨rfl, y, t, ys, l, rfl, h3, by simpa using h4⟩))
    · split at h
      · rename_i h3; cases h; exact .inl ⟨rfl, one h3⟩
      · cases h
  | _ =>
    simp only at h
    split at h
    · rename_i h3; cases h; exact .inl ⟨rfl, fun y hy => List.all_eq_true.1 h3 y hy⟩
    · cases h

/-- **One instruction with a hidden field.** It does the same whatever is in the field, and hides it still, or the object is gone or has another one there. -/
theorem goes_beside (hL : Reached P) (hg : FnOk P g cert) (k : Kept1 P p H F top W α e i x n s a c u)
    (hq : step g.callees findSig p ins = .ok q) {b} (hh : hides ⟨g.callees, g.sig.ret, blocksB g.body, cert, g.sig.held⟩ Z i x p s ins = some b)
    (hown : b = true → 0 < (q.get s).own) {m} (hs : Onwards P (Calls P) m H e ins H1 e1) :
    (b = true → ∃ c1 e1', H1 a = some c1 ∧ c1.count = 1 ∧ c1.fields[i]? = some (.imm n) ∧ e1 x = .ptr a ∧
      Onwards P (Calls P) m (H.set a (some (c.put i u))) e ins (H1.set a (some (c1.put i u))) e1' ∧ Near Z ins.binds H1 e1 e1') ∧
    (b = false → ∃ e1', Onwards P (Calls P) m (H.set a (some (c.put i u))) e ins H1 e1' ∧ Near Z ins.binds H1 e1 e1') := by
  have near : ∀ {z v}, Near Z (some z) H1 (upd e z v) (upd e z v) := fun {z v} => ⟨fun _ _ => rfl, fun _ _ => .inl rfl⟩
  have near0 : ∀ {e : Env}, Near Z none H1 e e := ⟨fun _ _ => rfl, fun _ h => by cases h⟩
  have sig := fun f σ hσ => hg.callees f σ (findSig_mem hσ)
  have at_ : ∀ {y : Nat} {b : Nat}, itself p s y = true → e y = .ptr b → b = a := fun h1 h2 => by rw [k.it h1] at h2; cases h2; rfl
  have off : ∀ {y : Nat} {b : Nat}, other p s y = true → e y = .ptr b → b ≠ a := fun h1 h2 e1 => k.ne h1 (by rw [h2, e1])
  have get : ∀ {b : Nat} {d}, b ≠ a → H b = some d → (H.set a (some (c.put i u))) b = some d := fun h1 h2 => by rw [Heap.set_ne _ _ h1]; exact h2
  have keep : ∀ {b : Nat} {d}, b ≠ a → (H.set b d) a = some c := fun h1 => by rw [Heap.set_ne _ _ (Ne.symm h1)]; exact k.cell
  cases hs with
  | @bind _ _ z o ex H' v h1 h2 =>
    obtain ⟨hz, h3⟩ := hides_let hh (fun f ys e1 => by subst e1; cases h1) (fun f ys e1 => by subst e1; cases h1)
    have hx : ∀ {v}, (upd e z v) x = .ptr a := by intro v; rw [upd_ne _ _ (Ne.symm hz)]; exact k.holds
    rcases h3 with ⟨rfl, h3⟩ | ⟨rfl, j, y, rfl, h3, h4⟩ | ⟨rfl, y, h4, h3⟩ | ⟨rfl, y, t, ys, l, rfl, h3, h4⟩
    · obtain ⟨h5, h6⟩ := k.eval (fun y hy => k.ne (h3 y hy)) h1 (by simp)
      exact ⟨fun _ => ⟨c, _, h6 _ _ rfl, k.one, k.num, hx, .bind h5 h2, near⟩, fun h => by cases h⟩
    · refine ⟨fun _ => ?_, fun h => by cases h⟩
      cases h1 with
      | @proj _ _ b' c' v h5 h6 h7 =>
        have := at_ h3 h5; subst this
        rw [k.cell] at h6; cases h6
        by_cases e1 : j = i
        · subst e1
          rw [k.num] at h7; cases h7
          rcases h4 with h4 | ⟨h4, h8⟩
          · exact absurd rfl h4
          subst h4
          refine ⟨c, upd e z u, k.cell, k.one, k.num, hx, .bind (.proj h5 (Heap.set_same ..) (Cell.put_same k.inside)) (fun _ => rfl), fun y hy => ?_, fun y hy => ?_⟩
          · have : y ≠ z := fun e1 => by subst e1; rw [h8] at hy; cases hy
            rw [upd_ne _ _ this, upd_ne _ _ this]
          · cases hy; right; exact ⟨fun b hb => by simp at hb, fun b hb => k.copy b (by simpa using hb)⟩
        · exact ⟨c, _, k.cell, k.one, k.num, hx, .bind (.proj h5 (Heap.set_same ..) (by rw [Cell.put_get e1]; exact h7)) h2, near⟩
    · refine ⟨fun _ => ⟨c, _, ?_, k.one, k.num, hx, .bind ?_ h2, near⟩, fun h => by cases h⟩
      · rcases h4 with rfl | ⟨j, rfl⟩ <;> cases h1 <;> exact k.cell
      · rcases h4 with rfl | ⟨j, rfl⟩
        · cases h1 with
          | isShared h5 h6 =>
            have := at_ h3 h5; subst this
            rw [k.cell] at h6; cases h6
            exact .isShared (c := c.put i u) h5 (Heap.set_same ..)
        · cases h1 with
          | scalar h5 h6 =>
            have := at_ h3 h5; subst this
            rw [k.cell] at h6; cases h6
            exact .scalar (c := c.put i u) h5 (Heap.set_same ..)
          | scalarImm h5 => rw [k.it h3] at h5; cases h5
    · refine ⟨fun h => (by cases h), fun _ => ?_⟩
      cases h1 with
      | reuseNew h5 _ _ => rw [k.it h3] at h5; cases h5
      | reuse h5 h6 h7 h8 h9 =>
        have := at_ h3 h5; subst this
        rw [k.cell] at h6; cases h6
        have hE := Eval.reuse (P := P) (c := c.put i u) h5 (Heap.set_same H _ (some (c.put i u))) h7 h8
          ⟨h9.1, fun j hj => by rw [Cell.put_get (k := j) (i := i) fun e1 => h4 (by rw [← e1]; exact hj)]; exact h9.2 j hj⟩
        rw [Heap.set_set] at hE
        exact ⟨_, .bind hE h2, near⟩
  | @call _ _ z o f ys H' v m h1 h2 =>
    simp only [hides] at hh
    split at hh
    · cases hh
    rename_i hz
    split at hh
    · rename_i h3; cases hh
      simp only [Bool.and_eq_true] at h3
      obtain ⟨F1, W1, p1, h4, h5, s1, hpre, hl⟩ := call_sat sig k.sat hq
      have h6 : 0 < (p1.get s).own := by have := h3.2; simp only [keeps, h4, h5] at this; simpa using this
      obtain ⟨hlen, _⟩ : (P.sig f).params.length = (ys.map e.arg).length ∧ True := by
        obtain ⟨_, _, hl, _⟩ := chk_call sig k.sat hq; exact ⟨hl, trivial⟩
      obtain ⟨h7, h8⟩ := call_beside hL rfl s1 hpre hlen (by rw [hl]; exact k.lt) k.at_ k.cell k.one h6
        (args_not fun y hy => k.ne (List.all_eq_true.1 h3.1 y hy)) h1 (by simp) (c.put i u)
      exact ⟨fun _ => ⟨c, _, h8 _ _ rfl, k.one, k.num, by rw [upd_ne _ _ (Ne.symm hz)]; exact k.holds, .call h7 h2, near⟩, fun h => by cases h⟩
    · cases hh
  | @apply _ _ z o y ys H' v h1 h2 =>
    simp only [hides] at hh
    split at hh
    · cases hh
    rename_i hz
    split at hh
    · rename_i h3; cases hh
      obtain ⟨F1, W1, p1, s1, hpre, hl, h4⟩ := apply_sat k.sat hq
      have h6 : 0 < (p1.get s).own := by rw [← h4 s k.lt]; exact hown rfl
      obtain ⟨u1, hv⟩ := s1.unseen (by rw [hl]; exact k.lt) k.at_ k.cell k.one h6
      obtain ⟨h7, S', _, h8, _⟩ := hL.apply h1 u1 (fun v hm b hb => by
        subst hb
        refine ⟨fun e1 => hv (e1 ▸ hm), fun x hx => Classical.byContradiction fun hne => ?_⟩
        obtain ⟨h9, _⟩ := hpre.full b x hx hne
        exact (hpre.priv b h9).2.2.2.1 (by rw [ownedV_given]; exact hm)) (c.put i u)
      exact ⟨fun _ => ⟨c, _, h8.cell, k.one, k.num, by rw [upd_ne _ _ (Ne.symm hz)]; exact k.holds, .apply h7 h2, near⟩, fun h => by cases h⟩
    · cases hh
  | jdecl => simp only [hides] at hh; cases hh; exact ⟨fun _ => ⟨c, _, k.cell, k.one, k.num, k.holds, .jdecl, near0⟩, fun h => by cases h⟩
  | @set _ _ y j w b' c' h1 h2 h3 h4 =>
    simp only [hides] at hh
    split at hh
    · rename_i h5; cases hh
      have := at_ h5 h1; subst this
      rw [k.cell] at h2; cases h2
      have hG : Onwards P (Calls P) 0 (H.set _ (some (c.put i u))) e (.set y j w) _ e := .set h1 (Heap.set_same ..) h3 (by rw [Cell.put_len]; exact h4)
      rw [Heap.set_set] at hG
      refine ⟨fun hj => ?_, fun hj => ?_⟩
      · have hj : j ≠ i := by simpa using hj
        refine ⟨_, e, Heap.set_same .., h3, by simp only [List.getElem?_set_ne hj]; exact k.num, k.holds, ?_, near0⟩
        rw [Heap.set_set]
        simpa only [Cell.put, List.set_comm _ _ (Ne.symm hj)] using hG
      · have hj : j = i := by simpa using hj
        subst hj
        exact ⟨e, by simpa only [Cell.put, List.set_set] using hG, near0⟩
    · split at hh
      · rename_i h5; cases hh
        have hne := off h5 h1
        refine ⟨fun _ => ⟨c, e, keep hne, k.one, k.num, k.holds, ?_, near0⟩, fun h => by cases h⟩
        rw [← Heap.set_comm _ (Ne.symm hne)]; exact .set h1 (get hne h2) h3 h4
      · cases hh
  | @setTag _ _ y j b' c' h1 h2 h3 =>
    simp only [hides] at hh
    split at hh
    · rename_i h5; cases hh
      refine ⟨fun _ => ?_, fun h => by cases h⟩
      by_cases e1 : b' = a
      · subst e1; rw [k.cell] at h2; cases h2
        refine ⟨_, e, Heap.set_same .., h3, k.num, k.holds, ?_, near0⟩
        have hG : Onwards P (Calls P) 0 (H.set b' (some (c.put i u))) e (.setTag y j) _ e := .setTag h1 (Heap.set_same ..) h3
        rw [Heap.set_set] at hG ⊢; exact hG
      · refine ⟨c, e, keep e1, k.one, k.num, k.holds, ?_, near0⟩
        rw [← Heap.set_comm _ (Ne.symm e1)]; exact .setTag h1 (get e1 h2) h3
    · cases hh
  | @sset _ _ y j w b' c' m1 w1 h1 h2 h3 h4 h6 =>
    simp only [hides] at hh
    split at hh
    · rename_i h5; cases hh
      refine ⟨fun _ => ?_, fun h => by cases h⟩
      by_cases e1 : b' = a
      · subst e1; rw [k.cell] at h2; cases h2
        refine ⟨_, e, Heap.set_same .., h3, k.num, k.holds, ?_, near0⟩
        have hG : Onwards P (Calls P) 0 (H.set b' (some (c.put i u))) e (.sset y j w) _ e := .sset h1 (Heap.set_same ..) h3 h4 h6
        rw [Heap.set_set] at hG ⊢; exact hG
      · refine ⟨c, e, keep e1, k.one, k.num, k.holds, ?_, near0⟩
        rw [← Heap.set_comm _ (Ne.symm e1)]; exact .sset h1 (get e1 h2) h3 h4 h6
    · cases hh
  | incImm h1 =>
    simp only [hides] at hh
    split at hh
    · cases hh; exact ⟨fun _ => ⟨c, e, k.cell, k.one, k.num, k.holds, .incImm h1, near0⟩, fun h => by cases h⟩
    · cases hh
  | incPers h1 h2 h3 =>
    simp only [hides] at hh
    split at hh
    · rename_i h5; cases hh; exact ⟨fun _ => ⟨c, e, k.cell, k.one, k.num, k.holds, .incPers h1 (get (off h5 h1) h2) h3, near0⟩, fun h => by cases h⟩
    · cases hh
  | inc h1 h2 h3 =>
    simp only [hides] at hh
    split at hh
    · rename_i h5; cases hh
      have hne := off h5 h1
      refine ⟨fun _ => ⟨c, e, keep hne, k.one, k.num, k.holds, ?_, near0⟩, fun h => by cases h⟩
      rw [← Heap.set_comm _ (Ne.symm hne)]; exact .inc h1 (get hne h2) h3
    · cases hh
  | @dec _ _ y m1 H' h1 =>
    simp only [hides] at hh
    split at hh
    · rename_i h5
      split at hh
      · rename_i h6; cases hh; subst h6
        refine ⟨fun h => (by cases h), fun _ => ⟨e, .dec ?_, near0⟩⟩
        rw [k.it h5] at h1 ⊢
        cases h1 with
        | pers h7 h8 _ => rw [k.cell] at h7; cases h7; have := k.one; omega
        | dec h7 h8 _ => rw [k.cell] at h7; cases h7; have := k.one; omega
        | free h7 h8 h9 =>
          rw [k.cell] at h7; cases h7
          refine .free (Heap.set_same ..) k.one ?_
          rw [Heap.set_set]
          have h10 := drop_put h9 rfl (i := i) (n := n) (u := u) (by rw [List.getElem?_append_left k.inside]; exact k.num) fun b hb => by
            obtain ⟨d, h11, h12⟩ := k.copy b hb; exact ⟨d, by rw [Heap.set_ne _ _ (k.far hb)]; exact h11, h12⟩
          rwa [List.set_append_left _ _ k.inside] at h10
      · cases hh
    · split at hh
      · rename_i h5; cases hh
        -- (the state in which it's given away; what goes with it is what one gets to from there)
        simp only [step] at hq
        obtain ⟨w, h6, hq⟩ := bind_ok hq
        obtain ⟨p1, h7, hq⟩ := bind_ok hq
        cases hq
        obtain ⟨s0, f0, o0⟩ := noFlags_ok k.sat
        obtain ⟨F1, s1, a1, m2⟩ := consumeN_ok s0 (by rw [o0]; exact var_ok k.sat h6) h7
        have s1 : Sat P H F1 top W (List.replicate m1 (e y)) α e p1 := s1.gv_congr fun a => by simp
        have h8 : 0 < (p1.get s).own := by have := hown rfl; rw [tidy_get] at this; exact this
        obtain ⟨u1, _⟩ := s1.unseen (by rw [m2.len, o0]; exact k.lt) k.at_ k.cell k.one h8
        obtain ⟨h9, h10⟩ := drop_frame h1 rfl u1 (fun v hm b hb => by
          subst hb
          have h11 := List.eq_of_mem_replicate hm
          refine ⟨off h5 h11.symm, fun d hd => Classical.byContradiction fun hne => ?_⟩
          rcases s1.full b d hd hne with ⟨h12, _⟩ | ⟨t, h12, h13⟩
          · exact (s1.priv b h12).2.2.2.1 hm
          · obtain ⟨_, _, _, _, _, _, _, _, h14⟩ := s1.opened_one h12 h13; have := cnt_pos.2 hm; omega) (c.put i u)
        exact ⟨fun _ => ⟨c, e, h10.cell, k.one, k.num, k.holds, .dec h9, near0⟩, fun h => by cases h⟩
      · cases hh
  | delImm h1 =>
    simp only [hides] at hh
    split at hh
    · rename_i h5; rw [k.it h5] at h1; cases h1
    · split at hh
      · cases hh; exact ⟨fun _ => ⟨c, e, k.cell, k.one, k.num, k.holds, .delImm h1, near0⟩, fun h => by cases h⟩
      · cases hh
  | del h1 h2 h3 =>
    simp only [hides] at hh
    split at hh
    · rename_i h5; cases hh
      have := at_ h5 h1; subst this
      have hG : Onwards P (Calls P) 0 _ e (.del _) _ e := .del h1 (Heap.set_same H _ (some (c.put i u))) k.one
      rw [Heap.set_set] at hG
      exact ⟨fun h => (by cases h), fun _ => ⟨e, hG, near0⟩⟩
    · split at hh
      · rename_i h5; cases hh
        have hne := off h5 h1
        refine ⟨fun _ => ⟨c, e, keep hne, k.one, k.num, k.holds, ?_, near0⟩, fun h => by cases h⟩
        rw [← Heap.set_comm _ (Ne.symm hne)]; exact .del h1 (get hne h2) h3
      · cases hh

/-- A run that ends at an instruction ends there whatever is in the hidden field. -/
theorem halts_beside (hL : Reached P) (hg : FnOk P g cert) (k : Kept1 P p H F top W α e i x n s a c u)
    (hq : step g.callees findSig p ins = .ok q) {b} (hh : hides ⟨g.callees, g.sig.ret, blocksB g.body, cert, g.sig.held⟩ Z i x p s ins = some b)
    (hown : b = true → 0 < (q.get s).own) {m} (hs : Halts P (Calls P) m H e ins r) : Halts P (Calls P) m (H.set a (some (c.put i u))) e ins r := by
  have sig := fun f σ hσ => hg.callees f σ (findSig_mem hσ)
  have at_ : ∀ {y : Nat} {b : Nat}, itself p s y = true → e y = .ptr b → b = a := fun h1 h2 => by rw [k.it h1] at h2; cases h2; rfl
  -- a call's run beside
  have calls : ∀ {z o f ys r}, hides ⟨g.callees, g.sig.ret, blocksB g.body, cert, g.sig.held⟩ Z i x p s (.vdecl z o (.call f ys)) = some b →
      step g.callees findSig p (.vdecl z o (.call f ys)) = .ok q → Run P m (.call f H (ys.map e.arg)) r → r ≠ .bad →
      Run P m (.call f (H.set a (some (c.put i u))) (ys.map e.arg)) (r.at a (c.put i u)) := by
    intro z o f ys r hh hq h1 hb
    simp only [hides] at hh
    split at hh
    · cases hh
    split at hh
    · rename_i h3
      simp only [Bool.and_eq_true] at h3
      obtain ⟨F1, W1, p1, h4, h5, s1, hpre, hl⟩ := call_sat sig k.sat hq
      have h6 : 0 < (p1.get s).own := by have := h3.2; simp only [keeps, h4, h5] at this; simpa using this
      obtain ⟨_, _, hlen, _⟩ := chk_call sig k.sat hq
      exact (call_beside hL rfl s1 hpre hlen (by rw [hl]; exact k.lt) k.at_ k.cell k.one h6
        (args_not fun y hy => k.ne (List.all_eq_true.1 h3.1 y hy)) h1 hb (c.put i u)).1
    · cases hh
  cases hs with
  | stop => exact .stop
  | confused h1 =>
    obtain ⟨_, h3⟩ := hides_let hh (fun f ys e1 => by subst e1; cases h1) (fun f ys e1 => by subst e1; cases h1)
    rcases h3 with ⟨_, h3⟩ | ⟨_, j, y, rfl, h3, h4⟩ | ⟨_, y, h4, h3⟩ | ⟨_, y, t, ys, l, rfl, h3, h4⟩
    · exact .confused (k.eval (fun y hy => k.ne (h3 y hy)) h1 (by simp)).1
    · cases h1 with
      | projNone h5 h6 h7 =>
        have := at_ h3 h5; subst this
        rw [k.cell] at h6; cases h6
        exact .confused (.projNone h5 (Heap.set_same ..) (by rw [Cell.put_get fun e1 => by subst e1; rw [k.num] at h7; cases h7]; exact h7))
      | projImm h5 => rw [k.it h3] at h5; cases h5
    · rcases h4 with rfl | ⟨j, rfl⟩
      · cases h1 with | isSharedImm h5 => rw [k.it h3] at h5; cases h5
      · cases h1 with | scalarNone h5 => rw [k.it h3] at h5; cases h5
    · cases h1
  | @mistyped _ _ z ex H' v h1 h2 =>
    obtain ⟨_, h3⟩ := hides_let hh (fun f ys e1 => by subst e1; cases h1) (fun f ys e1 => by subst e1; cases h1)
    rcases h3 with ⟨_, h3⟩ | ⟨_, j, y, rfl, h3, h4⟩ | ⟨_, y, h4, h3⟩ | ⟨_, y, t, ys, l, rfl, h3, h4⟩
    · exact .mistyped (k.eval (fun y hy => k.ne (h3 y hy)) h1 (by simp)).1 h2
    · cases h1 with
      | proj h5 h6 h7 =>
        have := at_ h3 h5; subst this
        rw [k.cell] at h6; cases h6
        exact .mistyped (.proj h5 (Heap.set_same ..) (by rw [Cell.put_get fun e1 => by subst e1; rw [k.num] at h7; cases h7; cases h2]; exact h7)) h2
    · rcases h4 with rfl | ⟨j, rfl⟩ <;> cases h1 <;> cases h2
    · cases h1 with
      | reuseNew h5 _ _ => rw [k.it h3] at h5; cases h5
      | reuse h5 h6 h7 h8 h9 =>
        have := at_ h3 h5; subst this
        rw [k.cell] at h6; cases h6
        exact .mistyped (.reuse (c := c.put i u) h5 (Heap.set_same ..) h7 h8
          ⟨h9.1, fun j hj => by rw [Cell.put_get (k := j) (i := i) fun e1 => h4 (by rw [← e1]; exact hj)]; exact h9.2 j hj⟩) h2
  | callConfused h1 => exact .callConfused (calls hh hq h1 (by simp))
  | callMore h1 => exact .callMore (calls hh hq h1 (by simp))
  | callMistyped h1 h2 => exact .callMistyped (calls hh hq h1 (by simp)) h2
  | @applyMistyped _ _ z y ys H' v h1 h2 =>
    simp only [hides] at hh
    split at hh
    · cases hh
    split at hh
    · rename_i h3; cases hh
      obtain ⟨F1, W1, p1, s1, hpre, hl, h4⟩ := apply_sat k.sat hq
      have h6 : 0 < (p1.get s).own := by rw [← h4 s k.lt]; exact hown rfl
      obtain ⟨u1, hv⟩ := s1.unseen (by rw [hl]; exact k.lt) k.at_ k.cell k.one h6
      obtain ⟨h7, _⟩ := hL.apply h1 u1 (fun v hm b hb => by
        subst hb
        refine ⟨fun e1 => hv (e1 ▸ hm), fun x hx => Classical.byContradiction fun hne => ?_⟩
        obtain ⟨h9, _⟩ := hpre.full b x hx hne
        exact (hpre.priv b h9).2.2.2.1 (by rw [ownedV_given]; exact hm)) (c.put i u)
      exact .applyMistyped h7 h2
    · cases hh
  | setConfused h1 =>
    refine .setConfused fun b d h2 h3 => ?_
    by_cases e1 : b = a
    · subst e1; rw [Heap.set_same] at h3; cases h3; rw [Cell.put_len]; exact h1 b c h2 k.cell
    · rw [Heap.set_ne _ _ e1] at h3; exact h1 b d h2 h3
  | setTagImm h1 => exact .setTagImm h1
  | ssetConfused h1 => exact .ssetConfused h1
  | ssetImm h1 => exact .ssetImm h1

theorem Near.trans {e2 : Env} (h1 : Near Z now H e e1) (h2 : Near Z now H e1 e2) : Near Z now H e e2 where
  rest := fun y hy => (h2.rest y hy).trans (h1.rest y hy)
  now := fun y hy => by
    rcases h1.now y hy with h3 | ⟨h3, h4⟩ <;> rcases h2.now y hy with h5 | ⟨h5, h6⟩
    · exact .inl (h5.trans h3)
    · exact .inr ⟨h3 ▸ h5, h6⟩
    · exact .inr ⟨h3, h5 ▸ h4⟩
    · exact .inr ⟨h3, h6⟩

theorem landed_ok : ∀ {ps : List Param} {ys : List Arg} {e0 : Env} {d x}, e0 x = e.arg d → bindAll e0 ps (ys.map e.arg) x = e.arg (landed ps ys d x)
  | [], ys, e0, d, x, h => by cases ys <;> simpa [bindAll, landed] using h
  | p :: ps, [], e0, d, x, h => by simpa [bindAll, landed] using h
  | p :: ps, y :: ys, e0, d, x, h => by
    simp only [List.map_cons, bindAll, landed]
    refine landed_ok ?_
    by_cases h1 : p.x = x
    · subst h1; simp
    · rw [upd_ne _ _ (Ne.symm h1)]; simp only [h1, ite_false]; exact h

theorem hidA_mem {c : Ctx} {C y w names} : ∀ {as : List Alt}, hidA c C Z i x p y w names as = true →
    (∀ k r b q, Alt.ctor k r b ∈ as → enter p y w names (some (k, r)) = .ok (some q) → (notThere q x || hidB c C Z i x q b) = true) ∧
    ∀ b q, Alt.default b ∈ as → enter p y w names none = .ok (some q) → (notThere q x || hidB c C Z i x q b) = true
  | [], _ => ⟨fun _ _ _ _ h => (by cases h), fun _ _ h => (by cases h)⟩
  | .ctor k r b :: as, h => by
    simp only [hidA, Bool.and_eq_true] at h
    obtain ⟨h1, h2⟩ := hidA_mem h.2
    refine ⟨fun k r b q hm hq => ?_, fun b q hm hq => ?_⟩
    · rcases List.mem_cons.1 hm with e | hm
      · cases e; have := h.1; rw [hq] at this; exact this
      · exact h1 k r b q hm hq
    · rcases List.mem_cons.1 hm with e | hm
      · cases e
      · exact h2 b q hm hq
  | .default b :: as, h => by
    simp only [hidA, Bool.and_eq_true] at h
    obtain ⟨h1, h2⟩ := hidA_mem h.2
    refine ⟨fun k r b q hm hq => ?_, fun b q hm hq => ?_⟩
    · rcases List.mem_cons.1 hm with e | hm
      · cases e
      · exact h1 k r b q hm hq
    · rcases List.mem_cons.1 hm with e | hm
      · cases e; have := h.1; rw [hq] at this; exact this
      · exact h2 b q hm hq

theorem holder_ok {x s} (h : holder p x = some s) : lookup x p.env = some (.ref s) ∧ 0 < (p.get s).own := by
  unfold holder at h
  split at h
  · rename_i t ht
    split at h
    · cases h; exact ⟨ht, by assumption⟩
    · cases h
  · cases h

theorem tagOf_put {v} (hc : H a = some c) : tagOf (H.set a (some (c.put i u))) v = tagOf H v := by
  cases v with
  | imm n => rfl
  | ptr b =>
    simp only [tagOf]
    by_cases e1 : b = a
    · subst e1; rw [Heap.set_same, hc]; rfl
    · rw [Heap.set_ne _ _ e1]

/-- What's shown of the runs of a piece of code of `m` steps from which on nobody reads field `i`. -/
def Unread (P : Prog) (g : Fn) (cert : List (Nat × St)) (C : List (Nat × Nat)) (Z : List Nat) (i n a : Nat) (u : V) (m : Nat) (is : List Instr) (t : Term) : Prop :=
  ∀ {H : Heap} {F : Nat → List V} {top : Nat} {W : Outside} {α : Nat → V} {e e' : Env} {p : St} {now : Option Nat} {r : Out} {x : Nat} {c : Cell},
    Run P m (.code g H e is t) r → r ≠ .bad → Sat P H F top W [] α e p → chkI ⟨g.callees, g.sig.ret, blocksB g.body, cert, g.sig.held⟩ p is t = .ok () →
    hidI ⟨g.callees, g.sig.ret, blocksB g.body, cert, g.sig.held⟩ C Z i x p is t = true → cleanI Z now is t = true → Near Z now H e e' →
    e x = .ptr a → H a = some c → c.count = 1 → c.fields[i]? = some (.imm n) → Uncounted H u →
    Run P m (.code g (H.set a (some (c.put i u))) e' is t) r

/-- Of two runs, the one with fewer steps, or with less code left. -/
def Less2 (m' : Nat) (is' : List Instr) (t' : Term) (m : Nat) (is : List Instr) (t : Term) : Prop :=
  m' < m ∨ (m' ≤ m ∧ sizeOf is' + sizeOf t' < sizeOf is + sizeOf t)

theorem unread_step (hP : ProgOk P) (hL : Reached P) (hg : FnOk P g cert) {C : List (Nat × Nat)} (hz : ∀ b, b ∈ blocksB g.body → cleanB Z b.body = true)
    (hC : hidden ⟨g.callees, g.sig.ret, blocksB g.body, cert, g.sig.held⟩ C Z i = true) {m : Nat} {is : List Instr} {t : Term}
    (ih : ∀ m' is' t', Less2 m' is' t' m is t → Unread P g cert C Z i n a u m' is' t') : Unread P g cert C Z i n a u m is t := by
  intro H F top W α e e' p now r x c hr hb h hq hh hc hn hx hcell hone hnum hu
  have hu' : ∀ {H : Heap} {c : Cell}, H a = some c → c.count = 1 → ∀ {v}, Uncounted H v → Uncounted (H.set a (some (c.put i u))) v := by
    intro H c h1 h2 v h3 b hb
    obtain ⟨d, h4, h5⟩ := h3 b hb
    exact ⟨d, by rw [Heap.set_ne _ _ fun e1 => by subst e1; rw [h1] at h4; cases h4; omega]; exact h4, h5⟩
  have hn' : Near Z now (H.set a (some (c.put i u))) e e' := ⟨hn.rest, fun y hy => (hn.now y hy).imp_right fun ⟨h1, h2⟩ => ⟨hu' hcell hone h1, hu' hcell hone h2⟩⟩
  match is with
  | ins :: is' =>
    simp only [cleanI, Bool.and_eq_true] at hc
    simp only [chkI] at hq
    obtain ⟨q, h1, hq⟩ := bind_ok hq
    simp only [hidI, h1] at hh
    split at hh
    · rename_i s q' h2 h3
      cases h3
      obtain ⟨h4, h5⟩ := holder_ok h2
      have k : Kept1 P p H F top W α e i x n s a c u := ⟨h, h4, h5, by rw [← (h.env _ _ h4).2]; exact hx, hcell, hone, hnum, hu⟩
      have hbound : ∀ b, hides ⟨g.callees, g.sig.ret, blocksB g.body, cert, g.sig.held⟩ Z i x p s ins = some b → b = true → 0 < (q.get s).own := by
        intro b h6 h7; subst h7; rw [h6] at hh; simp only [Bool.and_eq_true, decide_eq_true_eq] at hh; exact hh.1
      cases h6 : hides ⟨g.callees, g.sig.ret, blocksB g.body, cert, g.sig.held⟩ Z i x p s ins with
      | none => rw [h6] at hh; cases hh
      | some b =>
        rcases run_first hr hb with ⟨m1, m2, H1, e1, h7, h8, h9⟩ | h7
        · subst h7
          obtain ⟨F1, top1, α1, L, s1, a1⟩ := goes_ok hP hg h h1 h8
          obtain ⟨h10, h11⟩ := goes_beside hL hg k h1 h6 (hbound b h6) h8
          cases b with
          | true =>
            rw [h6] at hh; simp only [Bool.and_eq_true] at hh
            obtain ⟨c1, e2, h12, h13, h14, h15, h16, h17⟩ := h10 rfl
            obtain ⟨e3, h18, h19⟩ := h16.clean hc.1 hn'
            exact h18.run (ih m2 is' t (.inr ⟨Nat.le_add_left .., by simp only [List.cons.sizeOf_spec]; omega⟩) h9 hb s1 hq hh.2 hc.2 (h17.trans (h19 _)) h15 h12 h13 h14 (a1.uncounted hu))
          | false =>
            obtain ⟨e2, h16, h17⟩ := h11 rfl
            obtain ⟨e3, h18, h19⟩ := h16.clean hc.1 hn'
            exact h18.run (forget hz h9 hb hc.2 (h17.trans (h19 _)))
        · exact ((halts_beside hL hg k h1 h6 (hbound b h6) h7).clean hc.1 hn').run
    · cases hh
  | [] =>
    simp only [cleanI] at hc
    simp only [chkI] at hq
    simp only [hidI] at hh
    match t with
    | .ret y => simp [hidT] at hh
    | .unreachable => cases hr with
      | stop => exact .stop
      | unreachable => exact .unreachable
    | .jmp j ys =>
      simp only [cleanT] at hc
      simp only [chkT] at hq
      simp only [hidT] at hh
      split at hh
      · rename_i s b h2 h3
        obtain ⟨h4, h5⟩ := holder_ok h2
        simp only [List.any_eq_true, Bool.and_eq_true, beq_iff_eq] at hh
        obtain ⟨⟨j', x'⟩, h6, h7, h8⟩ := hh
        simp only at h7 h8; subst h7
        have he := args_congr (clean_vars hc hn)
        cases hr with
        | stop => exact .stop
        | @jmp m _ _ _ _ _ b' _ h9 h10 h11 =>
          have : b' = b := by rw [h3] at h9; exact (Option.some.inj h9).symm
          subst this
          obtain ⟨q, F1, L, α', h12, _, s1⟩ := jump_ok h hq h9
          have h13 := List.all_eq_true.1 hC _ h6
          simp only [h3] at h13
          have h14 := List.all_eq_true.1 h13 _ h12
          simp only [bne_self_eq_false, Bool.false_or, hidB_mk] at h14
          have h15 : bindAll e b'.params (ys.map e.arg) x' = .ptr a := by
            rw [landed_ok (e := e) (d := .var x') rfl]
            split at h8
            · rename_i y hy; rw [hy]
              simp only [itself, beq_iff_eq] at h8
              show e y = _
              rw [(h.env _ _ h8).2, ← (h.env _ _ h4).2]; exact hx
            · cases h8
          rw [notThere_ok s1 h15, Bool.false_or] at h14
          refine .jmp h9 h10 ?_
          rw [he]
          exact ih _ _ _ (.inl (Nat.lt_succ_self _)) h11 hb s1 (hg.block h12 h9) h14 (by rw [← cleanB_mk]; exact hz b' (List.mem_of_find?_eq_some h9))
            ⟨Near.bindAll hn.rest, fun _ h => by cases h⟩ h15 hcell hone hnum hu
        | lost h9 => exact .lost h9
      · cases hh
    | .case y as =>
      simp only [cleanT, Bool.and_eq_true, Bool.not_eq_true'] at hc
      simp only [chkT] at hq
      obtain ⟨w, h1, hq⟩ := bind_ok hq
      simp only [hidT, h1] at hh
      split at hh
      · rename_i s w' h2 h3
        cases h3
        simp only [Bool.and_eq_true] at hh
        obtain ⟨h4, h5⟩ := hidA_mem hh.2
        obtain ⟨h6, h7⟩ := cleanA_mem hc.2
        have he := hn.rest y hc.1
        split at hq
        · cases hr with
          | stop => exact .stop
          | caseBad => exact absurd rfl hb
          | @caseCtor _ _ _ _ _ _ p' k b _ h8 h9 h10 =>
            have hm := (pick_ctor h9).2
            have := Alt.size_ctor hm; have := Body.size b
            obtain ⟨o, h11, h12⟩ := chkA_ctor hq hm
            obtain ⟨q, F1, e1, s1, a1⟩ := enter_ctor h (var_ok h h1) h11 h8
            subst e1
            have h13 := h12 q rfl
            rw [chkB_mk] at h13
            have h14 := h4 _ _ _ _ hm h11
            rw [notThere_ok s1 hx, Bool.false_or, hidB_mk] at h14
            exact .caseCtor (by rw [tagOf_put hcell, he]; exact h8) h9
              (ih _ _ _ (.inr ⟨Nat.le_refl _, by simp only [Term.case.sizeOf_spec]; omega⟩) h10 hb s1 h13 h14 (by rw [← cleanB_mk]; exact h6 _ _ _ hm) (hn.none H) hx hcell hone hnum hu)
          | @caseDefault _ _ _ _ _ _ k p' b _ h8 h9 h10 =>
            have hm := pick_default h9
            have := Alt.size_default hm; have := Body.size b
            have hnn : k.1 ∉ named as := fun hn => by obtain ⟨k, r, b, h2⟩ := pick_named hn; rw [h9] at h2; cases h2
            obtain ⟨o, h11, h12⟩ := chkA_default hq hm
            obtain ⟨q, F1, e1, s1, a1⟩ := enter_default h (var_ok h h1) h11 h8 hnn
            subst e1
            have h13 := h12 q rfl
            rw [chkB_mk] at h13
            have h14 := h5 _ _ hm h11
            rw [notThere_ok s1 hx, Bool.false_or, hidB_mk] at h14
            exact .caseDefault (p := p') (by rw [tagOf_put hcell, he]; exact h8) h9
              (ih _ _ _ (.inr ⟨Nat.le_refl _, by simp only [Term.case.sizeOf_spec]; omega⟩) h10 hb s1 h13 h14 (by rw [← cleanB_mk]; exact h7 _ hm) (hn.none H) hx hcell hone hnum hu)
          | caseNone h8 h9 => exact .caseNone (by rw [tagOf_put hcell, he]; exact h8) h9
          | caseKind h8 h9 h10 => exact .caseKind (by rw [tagOf_put hcell, he]; exact h8) h9 h10
        · cases hq
      · cases hh

/-- **A field that nobody reads.** From a state whose code never reads a field again but to release it, a run does the same whatever nobody counts is in that field, and ends in the
same heap: the object is gone by then, or has got another field there. -/
theorem unread (hP : ProgOk P) (hL : Reached P) (hg : FnOk P g cert) {C : List (Nat × Nat)} (hz : ∀ b, b ∈ blocksB g.body → cleanB Z b.body = true)
    (hC : hidden ⟨g.callees, g.sig.ret, blocksB g.body, cert, g.sig.held⟩ C Z i = true) (m : Nat) (is : List Instr) (t : Term) : Unread P g cert C Z i n a u m is t := by
  induction m using Nat.strongRecOn generalizing is t with
  | _ m ihm =>
    generalize hk : sizeOf is + sizeOf t = k
    induction k using Nat.strongRecOn generalizing is t with
    | _ k ihk =>
      refine unread_step hP hL hg hz hC fun m' is' t' h => ?_
      rcases h with h | ⟨h1, h2⟩
      · exact ihm m' h is' t'
      · rcases Nat.lt_or_eq_of_le h1 with h1 | h1
        · exact ihm m' h1 is' t'
        · subst h1; exact ihk _ (hk ▸ h2) is' t' rfl

end

end Own

#print axioms Own.unread
