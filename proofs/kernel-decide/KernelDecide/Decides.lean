import KernelDecide.Code
/-!
# The whole program is right

Each function's code gives what the function stands for, and each closed term is what its first look says. So what the machine says is so (`answers`).
-/
namespace Rules
variable {O : Type} {E : World O} {T : Theory E} {P : Program Nat O} {terms : Nat → CTm} {fns : Nat → Fn}

/-- What code a function may have (`Machine::make_function`). `named`: the variables that its term names; the first slots and the first variables stand for the arguments. -/
inductive Body (E : World O) (P : Program Nat O) (terms : Nat → CTm) (fns : Nat → Fn) (f : Nat) (pc : Nat) : Prop where
  /-- A constant's: a definition's value (which the steps put in), a recursor's rule by its major premise, or what the constant gives for all its arguments. -/
  | const {c ls n} (is : fns f = .const c ls n) (code : Code E P terms fns [] (P.vars f) (.term (.const c ls) []) ((List.range n).map .arg)
      { pc := pc, n := n, S := ⟨(List.range n).map .var, [], (List.range n).map .var⟩ })
  /-- A term's: the variables that it names come first, then its arguments. -/
  | term {e named lams} (is : fns f = .term e named lams) (code : Code E P terms fns named (P.vars f) (.term e []) ((List.range lams).map fun i => .arg (named.length + i))
      { pc := pc, n := named.length + lams, S := ⟨(List.range (named.length + lams)).map .var, [], (List.range (named.length + lams)).map .var⟩ })
  | leave (at_ins : P.code pc = some .leave)

/-- What the first look at a closed term may say (`Machine::first_look`). -/
inductive LookIs (E : World O) (terms : Nat → CTm) (fns : Nat → Fn) (e : Tm) : Look Nat → Prop where
  | number {n} (h : e = .num n ∨ ∃ c, n = 0 ∧ E.zero = some c ∧ e = .const c E.noLevels) : LookIs E terms fns e (.number n)
  /-- A constructor with all its arguments: each field a word, or the number of its closed term, without metadata around it. -/
  | con {c ls t np nf fields} {as : List Tm} (is : e = (Tm.const c ls).apps as) (ctor : E.ctor c = some (t, np, nf)) (ns : ¬E.Succ c ls) (whole : as.length = np + nf)
      (its : All (fun x a => ∃ b, a.Within b ∧ match x with | .inl w => WordFor E terms b w | .inr k => (terms k).1 = b) fields (as.drop np)) : LookIs E terms fns e (.con c fields)
  | const {c ls n} (is : e = .const c ls) (n0 : 0 < n) {f} (fn_ : fns f = .const c ls n) : LookIs E terms fns e (.closure f)
  | lam {lams} (n0 : 0 < lams) {f} (fn_ : fns f = .term e [] lams) : LookIs E terms fns e (.closure f)
  | isConst {c ls} (is : e = .const c ls) {f} (fn_ : fns f = .const c ls 0) : LookIs E terms fns e (.is f)
  | is_ {f} (fn_ : fns f = .term e [] 0) : LookIs E terms fns e (.is f)
  /-- A text is what the kernel takes it for. -/
  | text {s t} (is : e = .str s) (h : E.text s = some t) (cl : t.Closed) {f} (fn_ : fns f = .term t [] 0) : LookIs E terms fns e (.is f)

/-- What the maker made, by the relations of these files. -/
structure Made (E : World O) (P : Program Nat O) (terms : Nat → CTm) (fns : Nat → Fn) : Prop where
  params : ∀ f, P.params f = (fns f).params
  vars : ∀ f, (fns f).params ≤ P.vars f
  ops : OpsRight E P
  types : TypesRight E P
  proofs : ∀ c k, P.proofs c k = true → FieldIsProof E c k
  body : ∀ f pc, P.start f = some pc → Body E P terms fns f pc
  look : ∀ k l, P.look k = some l → LookIs E terms fns (terms k).1 l
  bools : ∀ b, WordFor E terms (.const (E.bool b) E.noLevels) (P.bools b)
  words : ∀ pc x w, P.code pc = some (.word x w) → ∀ a, w ≠ .ref a

theorem closed_of_apps {f : Tm} : ∀ {as : List Tm}, (f.apps as).Closed → ∀ a ∈ as, a.Closed := by
  intro as
  induction as generalizing f with
  | nil => intro _ a m; simp at m
  | cons b as ih =>
    intro h a m
    have : ∀ {as : List Tm} {f : Tm}, (f.apps as).Closed → f.Closed := by
      intro as
      induction as with
      | nil => exact fun h => h
      | cons b as ih => exact fun h => (ih h).1
    rcases List.mem_cons.1 m with rfl | m
    · exact (this (f := .app f a) h).2
    · exact ih h a m

/-- As a function begins: its arguments are in the first variables, and in the first slots. -/
theorem begin_fine {named : List Nat} {n N pc : Nat} (hn : named.length ≤ n) {ts us : List CTm} (gs : ∀ t ∈ ts, T.ok t.1) (l1 : ts.length = n) (l2 : us.length = N - n) (l3 : n ≤ N) :
    Fine T (fun s => (ts[s]?).getD ⟨.sort 0, trivial⟩) named (ts ++ us) N { pc := pc, n := n, S := ⟨(List.range n).map .var, [], (List.range n).map .var⟩ } := by
  refine ⟨⟨by simpa [Slots.length] using hn, fun s v h i hi => ?_, fun s v h => ?_, fun f m => by simp at m, fun f m => by simp at m, by simp [Slots.length],
    fun s v h i hi => ?_, fun s v h => ?_, fun s hs => by
      have : s < ts.length := by simp [Slots.length] at hs; omega
      simp only [List.getElem?_eq_getElem this, Option.getD_some]; exact gs _ (List.getElem_mem this)⟩, by rw [List.length_append]; omega, fun s x h => ?_, fun f m => by simp at m, fun s x h => ?_⟩
  · obtain ⟨_, rfl⟩ := range_map_get _ h; exact hi.elim
  · obtain ⟨hs, rfl⟩ := range_map_get _ h
    have : s < ts.length := by omega
    refine ⟨ts[s], ?_, ?_⟩
    · rw [List.getElem?_append_left this, List.getElem?_eq_getElem this]
    · simp only [List.getElem?_eq_getElem this, Option.getD_some]; exact .refl _
  · obtain ⟨_, rfl⟩ := range_map_get _ h; exact hi.elim
  · obtain ⟨hs, rfl⟩ := range_map_get _ h
    have : s < ts.length := by omega
    show (ts ++ us)[s]? = _
    rw [List.getElem?_append_left this, List.getElem?_eq_getElem this]; simp [List.getElem?_eq_getElem this]
  · obtain ⟨hs, e⟩ := range_map_get _ h
    cases e; exact hs
  · obtain ⟨hs, e⟩ := range_map_get _ h
    cases e; exact hs

theorem made_right (M : Made E P terms fns) : P.Right (theKernel T terms fns) where
  params := M.params
  proofs h := M.proofs _ _ h
  vars f := by rw [M.params f]; exact M.vars f
  start {f pc} h ts us l1 l2 gs gf := by
    have l1 : ts.length = (fns f).params := l1
    have l2 : us.length = P.vars f - (fns f).params := l2
    have lv := M.vars f
    cases M.body f pc h with
    | leave c => exact .leave c
    | @const c ls n is code =>
      rw [is] at l1 l2 lv
      have ln : ts.length = n := l1
      have F := begin_fine (T := T) (named := []) (pc := pc) (Nat.zero_le _) gs ln l2 lv
      -- what the function is with these arguments is what's looked at
      have all : ((theKernel T terms fns).fn f ts).1 =
          Den.all (fun s => (ts[s]?).getD ⟨.sort 0, trivial⟩) [] (.term (.const c ls) []) ((List.range n).map .arg) := by
        show (fns f).term_ (ts.map (·.1)) = _
        rw [is]
        show (Tm.const c ls).apps (ts.map (·.1)) = _
        rw [const_args]
        have : ((List.range n).map fun s => (((ts[s]?).getD ⟨.sort 0, trivial⟩ : CTm)).1) = ts.map (·.1) := by
          apply List.ext_getElem?
          intro i
          rw [List.getElem?_map, List.getElem?_map]
          by_cases hi : i < n
          · rw [List.getElem?_eq_getElem (by simpa using hi), List.getElem?_eq_getElem (by omega)]
            simp [List.getElem?_eq_getElem (show i < ts.length by omega)]
          · rw [List.getElem?_eq_none (by simpa using Nat.le_of_not_lt hi), List.getElem?_eq_none (by omega)]; rfl
        rw [this]
      refine code_right M.ops M.types code F ⟨fun i m => by simp at m, fun g m => ?_⟩ (all ▸ gf) (.inl all)
      obtain ⟨i, hi, e⟩ := List.mem_map.1 m
      rw [← e]
      show i < _; simpa [Slots.length] using hi
    | @term e named lams is code =>
      rw [is] at l1 l2 lv
      have ln : ts.length = named.length + lams := l1
      have F := begin_fine (T := T) (named := named) (pc := pc) (Nat.le_add_right _ lams) gs ln l2 lv
      have all : ((theKernel T terms fns).fn f ts).1 =
          Den.all (fun s => (ts[s]?).getD ⟨.sort 0, trivial⟩) named (.term e []) ((List.range lams).map fun i => .arg (named.length + i)) := by
        -- the variables that it names are the first arguments
        generalize hD : (fun s => (ts[s]?).getD ⟨.sort 0, trivial⟩ : Den) = D
        have fa := frames_args D ((List.range lams).map (named.length + ·)) [] (Den.look D named (.term e []))
        simp only [List.append_nil, List.foldl_nil, List.map_map] at fa
        have e1 : Den.all D named (.term e []) ((List.range lams).map fun i => .arg (named.length + i)) = (Den.look D named (.term e [])).apps ((List.range lams).map ((fun s => (D s).1) ∘ (named.length + ·))) := fa
        rw [e1]
        subst hD
        show (fns f).term_ (ts.map (·.1)) = _
        rw [is]
        show (e.inst (ofNamed named ((ts.map (·.1)).take named.length)) 0).apps ((ts.map (·.1)).drop named.length) = _
        have e2 : e.inst (ofNamed named ((ts.map (·.1)).take named.length)) 0 = Den.look (fun s => (ts[s]?).getD ⟨.sort 0, trivial⟩) named (.term e []) := by
          have : ofNamed named ((ts.map (·.1)).take named.length) = Den.env (fun s => (ts[s]?).getD ⟨.sort 0, trivial⟩) named [] := by
            funext i
            simp only [ofNamed, Den.env, slotOf, List.length_nil, Nat.not_lt_zero, ite_false, Nat.sub_zero]
            cases hk : named.idxOf? i with
            | none => rfl
            | some k =>
              have lk := (List.getElem?_eq_some_iff.1 (idxOf_get hk)).1
              have : k < ts.length := by omega
              simp [lk, List.getElem?_eq_getElem this]
          simp only [Den.look, this]
        have e3 : (ts.map (·.1)).drop named.length = (List.range lams).map ((fun s => ((ts[s]?).getD ⟨.sort 0, trivial⟩ : CTm).1) ∘ (named.length + ·)) := by
          apply List.ext_getElem?
          intro i
          rw [List.getElem?_drop, List.getElem?_map, List.getElem?_map]
          by_cases hi : i < lams
          · have : named.length + i < ts.length := by omega
            rw [List.getElem?_eq_getElem this, List.getElem?_eq_getElem (by simpa using hi)]
            simp [List.getElem?_eq_getElem this]
          · rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by simpa using Nat.le_of_not_lt hi)]; rfl
        rw [e2, e3]
      refine code_right M.ops M.types code F ⟨fun i m => by simp at m, fun g m => ?_⟩ (all ▸ gf) (.inl all)
      obtain ⟨i, hi, e⟩ := List.mem_map.1 m
      have : i < lams := by simpa using hi
      rw [← e]
      show named.length + i < _; simp [Slots.length]; omega
  look_con {k c fields} h kk := by
    have kk : T.ok (terms k).1 := kk
    cases M.look k _ h with
    | @con c ls t np nf fields as is ctor ns whole its =>
      have cl : ∀ a ∈ as, a.Closed := closed_of_apps (is ▸ (terms k).2)
      have good : ∀ a ∈ as, T.ok a := (Theory.ok_apps (is ▸ kk)).2
      -- the fields as closed terms
      let fs : List CTm := (as.drop np).pmap (fun a h => ⟨a, h⟩) fun a m => cl a (List.mem_of_mem_drop m)
      have hfs : fs.map (·.1) = as.drop np := by simp [fs, List.map_pmap]
      refine ⟨fs, terms k, ⟨ls, as.take np, t, np, nf, ctor, by simp; omega, by rw [hfs, List.take_append_drop]; exact is, fun p m => cl p (List.mem_of_mem_take m), ns⟩, .refl _, ?_⟩
      have : ∀ {fields : List (Word ⊕ Nat)} {bs : List Tm} (hb : ∀ b ∈ bs, b.Closed), (∀ b ∈ bs, T.ok b) →
          All (fun x a => ∃ b, a.Within b ∧ match x with | .inl w => WordFor E terms b w | .inr k => (terms k).1 = b) fields bs →
          All (fun x t => match x with | .inl w => (∀ a, w ≠ .ref a) ∧ ∀ v, (theKernel T terms fns).is v w t | .inr k => (theKernel T terms fns).eqv t ((theKernel T terms fns).term k)) fields
            (bs.pmap (fun a h => ⟨a, h⟩ : (a : Tm) → a.Closed → CTm) hb) := by
        intro fields bs hb hg h
        induction h with
        | nil => exact .nil
        | @cons x a _ _ r _ ih =>
          refine .cons ?_ (ih (fun b m => hb b (List.mem_cons_of_mem _ m)) fun b m => hg b (List.mem_cons_of_mem _ m))
          obtain ⟨b, w, r⟩ := r
          obtain ⟨clb, e⟩ := Theory.Same.within w (hb a (List.mem_cons_self ..)) (hg a (List.mem_cons_self ..))
          cases x with
          | inl w => exact ⟨fun a h => by subst h; exact r.elim, fun v => is_eqv (K := theKernel T terms fns) (u := (⟨b, clb⟩ : CTm)) e (word_right clb r v)⟩
          | inr j => have r : (terms j).1 = b := r; show T.Same a (terms j).1; rw [r]; exact e
      exact this _ (fun b m => good b (List.mem_of_mem_drop m)) its
  look_number {k n} h kk := by
    have kk : T.ok (terms k).1 := kk
    cases M.look k _ h with
    | number h =>
      show T.Same (terms k).1 (.num n)
      rcases h with h | ⟨c, rfl, z, h⟩
      · rw [h]; exact .refl _
      · rw [h] at kk ⊢; exact .step kk (.zero z) trivial trivial
  look_closure {k f} h := by
    cases M.look k _ h with
    | @const c ls n is n0 _ fn_ =>
      refine ⟨show (fns f).least ≤ 0 ∧ 0 < (fns f).params by rw [fn_]; exact ⟨Nat.le_refl _, n0⟩, show T.Same (terms k).1 ((fns f).term_ []) from ?_⟩
      rw [fn_, is]; exact .refl _
    | @lam lams n0 _ fn_ =>
      refine ⟨show (fns f).least ≤ 0 ∧ 0 < (fns f).params by rw [fn_]; exact ⟨Nat.le_refl _, by show 0 < 0 + lams; omega⟩, show T.Same (terms k).1 ((fns f).term_ []) from ?_⟩
      rw [fn_]
      show T.Same (terms k).1 (((terms k).1.inst (ofNamed [] []) 0).apps [])
      rw [Tm.inst_closed (terms k).2]; exact .refl _
  look_is {k f} h kk := by
    have kk : T.ok (terms k).1 := kk
    cases M.look k _ h with
    | @isConst c ls is _ fn_ =>
      refine ⟨show (fns f).params = 0 by rw [fn_]; rfl, show T.Same (terms k).1 ((fns f).term_ []) from ?_⟩
      rw [fn_, is]; exact .refl _
    | is_ fn_ =>
      refine ⟨show (fns f).params = 0 by rw [fn_]; rfl, show T.Same (terms k).1 ((fns f).term_ []) from ?_⟩
      rw [fn_]
      show T.Same (terms k).1 (((terms k).1.inst (ofNamed [] []) 0).apps [])
      rw [Tm.inst_closed (terms k).2]; exact .refl _
    | @text s t is ht cl _ fn_ =>
      refine ⟨show (fns f).params = 0 by rw [fn_]; rfl, show T.Same (terms k).1 ((fns f).term_ []) from ?_⟩
      rw [fn_]
      show T.Same (terms k).1 ((t.inst (ofNamed [] []) 0).apps [])
      rw [is] at kk
      rw [Tm.inst_closed cl, is]; exact .step kk (.text ht) trivial cl
  bools b v := word_right (T := T) (terms := terms) (fns := fns) (e := .const (E.bool b) E.noLevels) trivial (M.bools b) v
  bools_small b a h := by have := M.bools b; rw [h] at this; exact this.elim
  words {pc x w} h := M.words pc x w h

/-- **What the machine says of a closed `Bool` is so.** `e` is the question's term. Its function has no arguments; if the run comes to the word for `Bool.true` and nobody waits any more,
then `e` equals `Bool.true` in every theory (`Theory`) in which `e` is good. So: in the theory of Lean's terms that have a type, with definitional equality, if the question has a type and
the imports are right, which is what `Theory`'s laws ask for. Every term on the way is good, too: the laws say nothing of others. -/
theorem decides (M : Made E P terms fns) (T : Theory E) {e : Tm} (cl : e.Closed) (good : T.ok e) {f pc : Nat} (is : fns f = .term e [] 0) (start : P.start f = some pc)
    {S : State Nat} {b : Bool} (run : Steps P (begins P f pc) (S, .gives (P.bools b))) (nobody : S.waits = []) (known : P.bools b ≠ .hole) :
    T.eq e (.const (E.bool b) E.noLevels) := by
  have q : ((theKernel T terms fns).fn f []).1 = e := by
    show (fns f).term_ [] = e
    rw [is]
    show (e.inst (ofNamed [] []) 0).apps [] = e
    rw [Tm.inst_closed cl]; rfl
  have h : T.Same ((theKernel T terms fns).fn f []).1 (.const (E.bool b) E.noLevels) :=
    answers (made_right (T := T) M) start (by rw [M.params, is]; rfl) run nobody known (by show T.ok ((theKernel T terms fns).fn f []).1; rw [q]; exact good)
  rw [q] at h
  exact h.eq good

/-- For every environment, a forged one too, where the program goes by no type: the kernel's own steps, both ways and in any part, take `e` to `Bool.true`. -/
theorem decides_by_steps (M : Made E P terms fns) (nothing : E.grounded = false) {e : Tm} (cl : e.Closed) {f pc : Nat} (is : fns f = .term e [] 0) (start : P.start f = some pc)
    {S : State Nat} {b : Bool} (run : Steps P (begins P f pc) (S, .gives (P.bools b))) (nobody : S.waits = []) (known : P.bools b ≠ .hole) :
    Eqv E e (.const (E.bool b) E.noLevels) := decides M (.least E nothing) cl trivial is start run nobody known

#print axioms decides
#print axioms decides_by_steps

end Rules
