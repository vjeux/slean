import Own.Unread

/-! # A slot of an array that nobody reads before it's written -/

namespace Own

/-- The functions that say how long an array is, that compare two numbers, and that write a slot of an array, by their names; and those that say how long an array, a string or the like is,
which is their last argument, and all others are erased, each with the functions that take such a thing as their first argument which isn't. -/
structure Arrays where
  size : List String := []
  less : List String := []
  sets : List String := []
  lens : List (String × List String) := []

/-- What a call of `f` with `ys` writes into which slot, if it's one of those: the array, the variable that holds the index, and the value. -/
def Arrays.write (A : Arrays) (f : String) : List Arg → Option (Nat × Nat × Arg)
  | .erased :: .var g :: .var k :: v :: us => if A.sets.contains f && us.all (decide <| · = .erased) then some (g, k, v) else none
  | _ => none

/-- What two cells have in common that hold the same: everything but who holds them, and which objects are in them. -/
def Cell.Alike (c c' : Cell) : Prop := c'.tag = c.tag ∧ c'.fields.length = c.fields.length ∧ c'.nums = c.nums

/-- **What these functions do**, of an array that nobody else holds and an index that lies in it (`lean_array_get_size`, `lean_nat_dec_lt`, and `lean_array_set` and
`lean_array_fset`, of Lean's runtime). -/
structure ArraysDo (P : Prog) (A : Arrays) : Prop where
  /-- They're none of the program's own. -/
  elsewhere : ∀ {f}, f ∈ A.size ∨ f ∈ A.less ∨ f ∈ A.sets ∨ f ∈ A.lens.map (·.1) → P.fns f = none
  /-- How many slots there are. Nothing is changed. -/
  size : ∀ {f H u a c H' v}, f ∈ A.size → P.extern f H [u, .ptr a] H' v → H a = some c → H' = H ∧ v = .imm c.fields.length
  /-- Whether a number is less than another one, which is no object. (Then none that is one is.) -/
  less : ∀ {f H u n H' v}, f ∈ A.less → P.extern f H [u, .imm n] H' v → H' = H ∧ (v = .imm 0 ∨ v = .imm 1 ∧ ∃ i, u = .imm i ∧ i < n)
  /-- The array is changed in place, and what was in the slot is released. -/
  set : ∀ {f H u a c i v us H' r old}, f ∈ A.sets → H a = some c → c.count = 1 → c.fields[i]? = some old →
    (P.extern f H (u :: .ptr a :: .imm i :: v :: us) H' r ↔ r = .ptr a ∧ Drop (H.set a (some (c.put i v))) [old] (some H'))
  /-- How long something is goes by the object alone, whoever holds it, and nothing is changed. (Whoever asks it of a number is told something, too: each time the same.) -/
  lens : ∀ {f}, f ∈ A.lens.map (·.1) → ∃ (len : Cell → Nat) (other : Nat → Nat), (∀ c c', c.Alike c' → len c' = len c) ∧
    (∀ {H us a c H' v}, H a = some c → (P.extern f H (us ++ [.ptr a]) H' v ↔ H' = H ∧ v = .imm (len c))) ∧
    ∀ {H us m H' v}, P.extern f H (us ++ [.imm m]) H' v ↔ H' = H ∧ v = .imm (other m)

/-! ## The check -/

/-- Whether an instruction writes a slot of array `s`; and if so, whether it's the one at the index that `k` holds, and gets something else than the array. -/
def writesIt (A : Arrays) (k : Nat) (p : St) (s : Nat) : Instr → Option Bool
  | .vdecl _ _ (.call f ys) => match A.write f ys with
    | some (g, k', v) => if itself p s g then some (decide (k' = k) && (argVar v).all (other p s)) else none
    | none => none
  | _ => none

/-- What an instruction does with array `s`, which `e` holds, and whose slot at the index that `k` holds nobody may read: `some true`: that's so after it, too; `some false`: the slot
is written; `none`: it may read it, or names the array otherwise. -/
def hidesS (c : Ctx) (A : Arrays) (e k : Nat) (p : St) (s : Nat) (i : Instr) : Option Bool :=
  if i.binds = some e ∨ i.binds = some k then none else match writesIt A k p s i with
    | some b => if b then some false else none
    | none => if i.vars.all (other p s) && decide (hides c [] 0 e p s i = some true) then some true else none

mutual
/-- Whether the code from here on, in state `p`, never reads that slot before it's written. `C`: the join points that it may come to before that. -/
def hidSI (c : Ctx) (A : Arrays) (C : List Nat) (e k : Nat) (p : St) : List Instr → Term → Bool
  | [], t => hidST c A C e k p t
  | a :: is, t =>
    match holder p e, step c.callees findSig p a with
    | some s, .ok q => match hidesS c A e k p s a with
      | some true => decide (0 < (q.get s).own) && hidSI c A C e k q is t
      | some false => true
      | none => false
    | _, _ => false
termination_by is t => sizeOf is + sizeOf t
def hidST (c : Ctx) (A : Arrays) (C : List Nat) (e k : Nat) (p : St) : Term → Bool
  | .ret _ => false
  | .unreachable => true
  | .case y as => match holder p e, p.var y with
    | some s, .ok w => other p s y && hidSA c A C e k p y w (named as) as
    | _, _ => false
  | .jmp j _ => (holder p e).isSome && C.contains j && match c.blocks.find? (·.j == j) with
    | some b => b.params.all fun q => decide (q.x ≠ e) && decide (q.x ≠ k)
    | none => false
termination_by t => sizeOf t
def hidSA (c : Ctx) (A : Arrays) (C : List Nat) (e k : Nat) (p : St) (y : Nat) (w : Val) (names : List Nat) : List Alt → Bool
  | [] => true
  | .ctor j r b :: as => (match enter p y w names (some (j, r)) with | .ok (some q) => hidSB c A C e k q b | _ => true) && hidSA c A C e k p y w names as
  | .default b :: as => (match enter p y w names none with | .ok (some q) => hidSB c A C e k q b | _ => true) && hidSA c A C e k p y w names as
termination_by as => sizeOf as
def hidSB (c : Ctx) (A : Arrays) (C : List Nat) (e k : Nat) (p : St) : Body → Bool
  | .mk is t => hidSI c A C e k p is t
termination_by b => sizeOf b
end

/-- Whether that's so of each join point of `C`, in each state that it's entered in. -/
def hiddenS (c : Ctx) (A : Arrays) (C : List Nat) (e k : Nat) : Bool :=
  C.all fun j => match c.blocks.find? (·.j == j) with
    | none => true
    | some b => c.cert.all fun (j', q) => j' != j || hidSB c A C e k q b.body

theorem hidSB_mk {c A C e k p b} : hidSB c A C e k p b = hidSI c A C e k p b.is b.tm := by cases b; simp [hidSB, Body.is, Body.tm]

/-! ## One instruction -/

section
variable {P : Prog} {H H1 : Heap} {F : Nat → List V} {W : Outside} {top : Nat} {α : Nat → V} {env env1 : Env} {p q : St} {g : Fn} {cert : List (Nat × St)}
  {A : Arrays} {s a e k : Nat} {c : Cell} {i n : Nat} {u : V} {ins : Instr} {r : Out}

theorem other_not_itself {y} (h : other p s y = true) : itself p s y = false := by
  cases h1 : itself p s y with
  | false => rfl
  | true =>
    simp only [itself, beq_iff_eq] at h1
    simp only [other, h1, Bool.and_eq_true, bne_iff_ne] at h
    exact absurd rfl h.1

/-- Which field it is doesn't matter to an instruction that doesn't name the object. -/
theorem hides_any {c Z x} (hv : ins.vars.all (other p s) = true) {j} (h : hides c [] j x p s ins = some true) : hides c Z i x p s ins = some true := by
  rw [List.all_eq_true] at hv
  cases ins with
  | vdecl z o ex =>
    simp only [hides] at h ⊢
    split at h
    · cases h
    rename_i hz
    simp only [hz, ite_false]
    cases ex with
    | proj k y => simp only [hv y (by simp [Instr.vars, Expr.vars]), Bool.true_or, ite_true]
    | reuse y t ys l =>
      have h1 := hv y (by simp [Instr.vars, Expr.vars])
      simp only [other_not_itself h1, h1, Bool.false_eq_true, ite_false, ite_true]
    | _ => exact h
  | set y k w =>
    have h1 := hv y (by simp [Instr.vars])
    simp only [hides, other_not_itself h1, h1, Bool.false_eq_true, ite_false, ite_true]
  | _ => exact h

theorem write_some {f ys g' k' v} (h : A.write f ys = some (g', k', v)) : f ∈ A.sets ∧ ∃ us, ys = .erased :: .var g' :: .var k' :: v :: us ∧ ∀ y, y ∈ us → y = .erased := by
  unfold Arrays.write at h
  split at h
  · split at h
    · rename_i h1
      cases h
      simp only [Bool.and_eq_true, List.contains_iff_mem, List.all_eq_true, decide_eq_true_eq] at h1
      exact ⟨h1.1, _, rfl, h1.2⟩
    · cases h
  · cases h

theorem hidesS_cases {ctx b} (h : hidesS ctx A e k p s ins = some b) : ins.binds ≠ some e ∧ ins.binds ≠ some k ∧
    ((b = true ∧ ∀ i Z, hides ctx Z i e p s ins = some true) ∨
      (b = false ∧ ∃ z o f g' v us, ins = .vdecl z o (.call f (.erased :: .var g' :: .var k :: v :: us)) ∧ f ∈ A.sets ∧ itself p s g' = true ∧ ∀ y, y ∈ argVar v → other p s y = true)) := by
  unfold hidesS at h
  split at h
  · cases h
  rename_i h1
  refine ⟨fun e1 => h1 (.inl e1), fun e1 => h1 (.inr e1), ?_⟩
  split at h
  · rename_i b' h2
    split at h
    · rename_i hb; subst hb; cases h
      refine .inr ⟨rfl, ?_⟩
      unfold writesIt at h2
      split at h2
      · rename_i z o f ys
        split at h2
        · rename_i g' k' v h3
          split at h2
          · rename_i h4
            simp only [Option.some.injEq, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h2
            obtain ⟨rfl, h5⟩ := h2
            obtain ⟨h6, us, rfl, _⟩ := write_some h3
            exact ⟨z, o, f, g', v, us, rfl, h6, h4, h5⟩
          · cases h2
        · cases h2
      · cases h2
    · cases h
  · split at h
    · rename_i h2
      cases h
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h2
      exact .inl ⟨rfl, fun i Z => hides_any h2.1 h2.2⟩
    · cases h

/-- The slot is written, whatever is in it, and then the heaps are the same. -/
theorem set_beside (hD : ArraysDo P A) (K : Kept1 P p H F top W α env i e n s a c u) {f w v us H' m} (hf : f ∈ A.sets)
    (h : Run P m (.call f H (w :: .ptr a :: .imm i :: v :: us)) (.ok H' r')) : Run P m (.call f (H.set a (some (c.put i u))) (w :: .ptr a :: .imm i :: v :: us)) (.ok H' r') := by
  cases h with
  | fn h3 => rw [hD.elsewhere (.inr (.inr (.inl hf)))] at h3; cases h3
  | extern h3 h4 h5 h6 h7 =>
    obtain ⟨rfl, h8⟩ := (hD.set hf K.cell K.one K.num).1 h7
    have h9 := (drop_nobodys (fun b hb => by cases hb)).1 h8
    subst h9
    refine .extern h3 h4 h5 (fun b hb => ?_) ((hD.set (c := c.put i u) hf (Heap.set_same ..) K.one (Cell.put_same K.inside)).2 ⟨rfl, ?_⟩)
    · obtain ⟨d, h10, h11⟩ := h6 b hb
      by_cases e1 : b = a
      · subst e1; exact ⟨_, Heap.set_same .., K.one⟩
      · exact ⟨d, by rw [Heap.set_ne _ _ e1]; exact h10, h11⟩
    · rw [Heap.set_set, show (c.put i u).put i v = c.put i v by simp [Cell.put, List.set_set]]
      refine (drop_nobodys fun b hb => ?_).2 rfl
      obtain ⟨d, h10, h11⟩ := K.copy b hb
      exact ⟨d, by rw [Heap.set_ne _ _ (K.far hb)]; exact h10, h11⟩

/-- The same step in both heaps, where what's hidden is `u` in one of them. -/
theorem goesS_beside (hL : Reached P) (hD : ArraysDo P A) (hg : FnOk P g cert) (K : Kept1 P p H F top W α env i e n s a c u) (hk : env k = .imm i)
    (hq : step g.callees findSig p ins = .ok q) {b} (hh : hidesS ⟨g.callees, g.sig.ret, blocksB g.body, cert, g.sig.held⟩ A e k p s ins = some b)
    (hown : b = true → 0 < (q.get s).own) {m} (hs : Onwards P (Calls P) m H env ins H1 env1) :
    (b = true → ∃ c1, H1 a = some c1 ∧ c1.count = 1 ∧ c1.fields[i]? = some (.imm n) ∧ env1 e = .ptr a ∧ env1 k = .imm i ∧
      Onwards P (Calls P) m (H.set a (some (c.put i u))) env ins (H1.set a (some (c1.put i u))) env1) ∧
    (b = false → Onwards P (Calls P) m (H.set a (some (c.put i u))) env ins H1 env1) := by
  obtain ⟨hbe, hbk, h1 | ⟨rfl, z, o, f, g', v, us, rfl, hf, hg', hv⟩⟩ := hidesS_cases hh
  · obtain ⟨rfl, h1⟩ := h1
    refine ⟨fun _ => ?_, fun h => by cases h⟩
    obtain ⟨c1, e2, h2, h3, h4, h5, h6, h7⟩ := (goes_beside (Z := []) hL hg K hq (h1 i []) (fun _ => hown rfl) hs).1 rfl
    rw [show e2 = env1 from funext fun y => h7.rest y rfl] at h6
    refine ⟨c1, h2, h3, h4, h5, ?_, h6⟩
    have : ∀ y, ins.binds ≠ some y → env1 y = env y := fun y hy => by
      cases hs <;> first | rfl | exact upd_ne _ _ fun e1 => hy (by rw [e1]; rfl)
    rw [this k hbk]; exact hk
  · refine ⟨fun h => (by cases h), fun _ => ?_⟩
    have hge := K.it hg'
    have he : (Arg.erased :: .var g' :: .var k :: v :: us).map env.arg = .imm 0 :: .ptr a :: .imm i :: env.arg v :: us.map env.arg := by
      simp only [List.map_cons, Env.arg, hge, hk]
    cases hs with
    | bind h1 _ => cases h1
    | call h1 h2 =>
      refine .call ?_ h2
      rw [he] at h1 ⊢
      exact set_beside hD K hf h1

/-- A run that ends at an instruction ends there whatever is in the slot. -/
theorem haltsS_beside (hL : Reached P) (hD : ArraysDo P A) (hg : FnOk P g cert) (K : Kept1 P p H F top W α env i e n s a c u) (hk : env k = .imm i)
    (hq : step g.callees findSig p ins = .ok q) {b} (hh : hidesS ⟨g.callees, g.sig.ret, blocksB g.body, cert, g.sig.held⟩ A e k p s ins = some b)
    (hown : b = true → 0 < (q.get s).own) {m} (hs : Halts P (Calls P) m H env ins r) : Halts P (Calls P) m (H.set a (some (c.put i u))) env ins r := by
  obtain ⟨_, _, ⟨rfl, h1⟩ | ⟨rfl, z, o, f, g', v, us, rfl, hf, hg', hv⟩⟩ := hidesS_cases hh
  · exact halts_beside (Z := []) hL hg K hq (h1 i []) (fun _ => hown rfl) hs
  · have hge := K.it hg'
    have he : (Arg.erased :: .var g' :: .var k :: v :: us).map env.arg = .imm 0 :: .ptr a :: .imm i :: env.arg v :: us.map env.arg := by
      simp only [List.map_cons, Env.arg, hge, hk]
    have hn := hD.elsewhere (.inr (.inr (.inl hf)))
    cases hs with
    | stop => exact .stop
    | confused h1 => cases h1
    | mistyped h1 => cases h1
    | callConfused h1 =>
      refine .callConfused ?_
      cases h1 with
      | fn h3 => rw [hn] at h3; cases h3
      | misgiven h3 => exact .misgiven h3
      | miscounted h3 => exact .miscounted h3
    | callMore h1 =>
      refine .callMore ?_
      cases h1 with
      | stop => exact .stop
      | fn h3 => rw [hn] at h3; cases h3
    | @callMistyped _ _ _ _ _ H' _ _ h1 h2 =>
      refine .callMistyped (H' := H') ?_ h2
      rw [he] at h1 ⊢
      exact set_beside hD K hf h1

/-! ## The code -/

theorem bindAll_ne {y : Nat} : ∀ {ps : List Param} {vs : List V} {e : Env}, (∀ q, q ∈ ps → q.x ≠ y) → bindAll e ps vs y = e y
  | [], _, _, _ => by simp [bindAll]
  | _ :: _, [], _, _ => by simp [bindAll]
  | p :: ps, v :: vs, e, h => by
    simp only [bindAll]
    rw [bindAll_ne fun q hq => h q (List.mem_cons_of_mem _ hq)]
    exact upd_ne _ _ (Ne.symm (h p (List.mem_cons_self ..)))

theorem hidSA_mem {ctx : Ctx} {C y w names} : ∀ {as : List Alt}, hidSA ctx A C e k p y w names as = true →
    (∀ j r b q, Alt.ctor j r b ∈ as → enter p y w names (some (j, r)) = .ok (some q) → hidSB ctx A C e k q b = true) ∧
    ∀ b q, Alt.default b ∈ as → enter p y w names none = .ok (some q) → hidSB ctx A C e k q b = true
  | [], _ => ⟨fun _ _ _ _ h => (by cases h), fun _ _ h => (by cases h)⟩
  | .ctor j r b :: as, h => by
    simp only [hidSA, Bool.and_eq_true] at h
    obtain ⟨h1, h2⟩ := hidSA_mem h.2
    refine ⟨fun j r b q hm hq => ?_, fun b q hm hq => ?_⟩
    · rcases List.mem_cons.1 hm with e | hm
      · cases e; have := h.1; rw [hq] at this; exact this
      · exact h1 j r b q hm hq
    · rcases List.mem_cons.1 hm with e | hm
      · cases e
      · exact h2 b q hm hq
  | .default b :: as, h => by
    simp only [hidSA, Bool.and_eq_true] at h
    obtain ⟨h1, h2⟩ := hidSA_mem h.2
    refine ⟨fun j r b q hm hq => ?_, fun b q hm hq => ?_⟩
    · rcases List.mem_cons.1 hm with e | hm
      · cases e
      · exact h1 j r b q hm hq
    · rcases List.mem_cons.1 hm with e | hm
      · cases e; have := h.1; rw [hq] at this; exact this
      · exact h2 b q hm hq

/-- What's shown of the runs of a piece of code of `m` steps from which on nobody reads that slot before it's written. -/
def UnreadS (P : Prog) (A : Arrays) (g : Fn) (cert : List (Nat × St)) (C : List Nat) (e k i n a : Nat) (u : V) (m : Nat) (is : List Instr) (t : Term) : Prop :=
  ∀ {H : Heap} {F : Nat → List V} {top : Nat} {W : Outside} {α : Nat → V} {env : Env} {p : St} {r : Out} {c : Cell},
    Run P m (.code g H env is t) r → r ≠ .bad → Sat P H F top W [] α env p → chkI ⟨g.callees, g.sig.ret, blocksB g.body, cert, g.sig.held⟩ p is t = .ok () →
    hidSI ⟨g.callees, g.sig.ret, blocksB g.body, cert, g.sig.held⟩ A C e k p is t = true →
    env e = .ptr a → env k = .imm i → H a = some c → c.count = 1 → c.fields[i]? = some (.imm n) → Uncounted H u →
    Run P m (.code g (H.set a (some (c.put i u))) env is t) r

theorem unreadS_step (hP : ProgOk P) (hL : Reached P) (hD : ArraysDo P A) (hg : FnOk P g cert) {C : List Nat}
    (hC : hiddenS ⟨g.callees, g.sig.ret, blocksB g.body, cert, g.sig.held⟩ A C e k = true) {m : Nat} {is : List Instr} {t : Term}
    (ih : ∀ m' is' t', Less2 m' is' t' m is t → UnreadS P A g cert C e k i n a u m' is' t') : UnreadS P A g cert C e k i n a u m is t := by
  intro H F top W α env p r c hr hb h hq hh hx hk hcell hone hnum hu
  match is with
  | ins :: is' =>
    simp only [chkI] at hq
    obtain ⟨q, h1, hq⟩ := bind_ok hq
    simp only [hidSI, h1] at hh
    split at hh
    · rename_i s q' h2 h3
      cases h3
      obtain ⟨h4, h5⟩ := holder_ok h2
      have K : Kept1 P p H F top W α env i e n s a c u := ⟨h, h4, h5, by rw [← (h.env _ _ h4).2]; exact hx, hcell, hone, hnum, hu⟩
      have hbound : ∀ b, hidesS ⟨g.callees, g.sig.ret, blocksB g.body, cert, g.sig.held⟩ A e k p s ins = some b → b = true → 0 < (q.get s).own := by
        intro b h6 h7; subst h7; rw [h6] at hh; simp only [Bool.and_eq_true, decide_eq_true_eq] at hh; exact hh.1
      cases h6 : hidesS ⟨g.callees, g.sig.ret, blocksB g.body, cert, g.sig.held⟩ A e k p s ins with
      | none => rw [h6] at hh; cases hh
      | some b =>
        rcases run_first hr hb with ⟨m1, m2, H1, e1, h7, h8, h9⟩ | h7
        · subst h7
          obtain ⟨F1, top1, α1, L, s1, a1⟩ := goes_ok hP hg h h1 h8
          obtain ⟨h10, h11⟩ := goesS_beside hL hD hg K hk h1 h6 (hbound b h6) h8
          cases b with
          | true =>
            rw [h6] at hh; simp only [Bool.and_eq_true] at hh
            obtain ⟨c1, h12, h13, h14, h15, h16, h17⟩ := h10 rfl
            exact h17.run (ih m2 is' t (.inr ⟨Nat.le_add_left .., by simp only [List.cons.sizeOf_spec]; omega⟩) h9 hb s1 hq hh.2 h15 h16 h12 h13 h14 (a1.uncounted hu))
          | false => exact (h11 rfl).run h9
        · exact (haltsS_beside hL hD hg K hk h1 h6 (hbound b h6) h7).run
    · cases hh
  | [] =>
    simp only [chkI] at hq
    simp only [hidSI] at hh
    match t with
    | .ret y => simp [hidST] at hh
    | .unreachable => cases hr with
      | stop => exact .stop
      | unreachable => exact .unreachable
    | .jmp j ys =>
      simp only [chkT] at hq
      simp only [hidST, Bool.and_eq_true, List.contains_iff_mem] at hh
      obtain ⟨⟨h2, h6⟩, hh⟩ := hh
      split at hh
      · rename_i b h3
        simp only [List.all_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hh
        cases hr with
        | stop => exact .stop
        | @jmp m _ _ _ _ _ b' _ h9 h10 h11 =>
          have : b' = b := by rw [h3] at h9; exact (Option.some.inj h9).symm
          subst this
          obtain ⟨q, F1, L, α', h12, _, s1⟩ := jump_ok h hq h9
          have h13 := List.all_eq_true.1 hC _ h6
          simp only [h3] at h13
          have h14 := List.all_eq_true.1 h13 _ h12
          simp only [bne_self_eq_false, Bool.false_or, hidSB_mk] at h14
          exact .jmp h9 h10 (ih _ _ _ (.inl (Nat.lt_succ_self _)) h11 hb s1 (hg.block h12 h9) h14 (by rw [bindAll_ne fun q hq => (hh q hq).1]; exact hx)
            (by rw [bindAll_ne fun q hq => (hh q hq).2]; exact hk) hcell hone hnum hu)
        | lost h9 => exact .lost h9
      · cases hh
    | .case y as =>
      simp only [chkT] at hq
      obtain ⟨w, h1, hq⟩ := bind_ok hq
      simp only [hidST, h1] at hh
      split at hh
      · rename_i s w' h2 h3
        cases h3
        simp only [Bool.and_eq_true] at hh
        obtain ⟨h4, h5⟩ := hidSA_mem hh.2
        split at hq
        · cases hr with
          | stop => exact .stop
          | caseBad => exact absurd rfl hb
          | @caseCtor _ _ _ _ _ _ p' k' b _ h8 h9 h10 =>
            have hm := (pick_ctor h9).2
            have := Alt.size_ctor hm; have := Body.size b
            obtain ⟨o, h11, h12⟩ := chkA_ctor hq hm
            obtain ⟨q, F1, e1, s1, a1⟩ := enter_ctor h (var_ok h h1) h11 h8
            subst e1
            have h13 := h12 q rfl
            rw [chkB_mk] at h13
            have h14 := h4 _ _ _ _ hm h11
            rw [hidSB_mk] at h14
            exact .caseCtor (by rw [tagOf_put hcell]; exact h8) h9
              (ih _ _ _ (.inr ⟨Nat.le_refl _, by simp only [Term.case.sizeOf_spec]; omega⟩) h10 hb s1 h13 h14 hx hk hcell hone hnum hu)
          | @caseDefault _ _ _ _ _ _ k' p' b _ h8 h9 h10 =>
            have hm := pick_default h9
            have := Alt.size_default hm; have := Body.size b
            have hnn : k'.1 ∉ named as := fun hn => by obtain ⟨k, r, b, h2⟩ := pick_named hn; rw [h9] at h2; cases h2
            obtain ⟨o, h11, h12⟩ := chkA_default hq hm
            obtain ⟨q, F1, e1, s1, a1⟩ := enter_default h (var_ok h h1) h11 h8 hnn
            subst e1
            have h13 := h12 q rfl
            rw [chkB_mk] at h13
            have h14 := h5 _ _ hm h11
            rw [hidSB_mk] at h14
            exact .caseDefault (p := p') (by rw [tagOf_put hcell]; exact h8) h9
              (ih _ _ _ (.inr ⟨Nat.le_refl _, by simp only [Term.case.sizeOf_spec]; omega⟩) h10 hb s1 h13 h14 hx hk hcell hone hnum hu)
          | caseNone h8 h9 => exact .caseNone (by rw [tagOf_put hcell]; exact h8) h9
          | caseKind h8 h9 h10 => exact .caseKind (by rw [tagOf_put hcell]; exact h8) h9 h10
        · cases hq
      · cases hh

/-- **A slot that nobody reads.** From a state whose code never reads a slot of an array before it's written, a run does the same whatever nobody counts is in that slot, and ends in the
same heap: by then there's another thing in it. -/
theorem unreadS (hP : ProgOk P) (hL : Reached P) (hD : ArraysDo P A) (hg : FnOk P g cert) {C : List Nat}
    (hC : hiddenS ⟨g.callees, g.sig.ret, blocksB g.body, cert, g.sig.held⟩ A C e k = true) (m : Nat) (is : List Instr) (t : Term) : UnreadS P A g cert C e k i n a u m is t := by
  induction m using Nat.strongRecOn generalizing is t with
  | _ m ihm =>
    generalize hz : sizeOf is + sizeOf t = z
    induction z using Nat.strongRecOn generalizing is t with
    | _ z ihz =>
      refine unreadS_step hP hL hD hg hC fun m' is' t' h => ?_
      rcases h with h | ⟨h1, h2⟩
      · exact ihm m' h is' t'
      · rcases Nat.lt_or_eq_of_le h1 with h1 | h1
        · exact ihm m' h1 is' t'
        · subst h1; exact ihz _ (hz ▸ h2) is' t' rfl

end

end Own

#print axioms Own.unreadS
