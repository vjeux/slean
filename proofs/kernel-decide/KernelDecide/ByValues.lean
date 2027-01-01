import KernelDecide.K
/-!
# `K` by values: nobody asks the proof for its type (`engines/slean-kernel/src/rules/kind.rs`, `Machine::rule_by_values`)

The recursor's own declared type says which type its proof has, with the arguments before it put in. If the first constructor, with that type's parameters, is of the same type, it goes on by that
one's rule. Each argument of the one type is held against the other's: they're one term, or two proofs, or the program compares their values as it runs (`Ins.same`).

That rests on types, so on `World.grounded`: the kernel has checked itself all that the question is made of.
-/
namespace Rules
variable {O : Type} {E : World O} {T : Theory E} {P : Program Nat O} {terms : Nat → CTm} {fns : Nat → Fn} {named : List Nat} {N : Nat}

/-- Each two of these slots, from the `k`-th argument on of a type whose declared type is `t`: one term, or proofs by `t`, or two whose values are compared. -/
inductive Compares (E : World O) (P : Program Nat O) (terms : Nat → CTm) (fns : Nat → Fn) (named : List Nat) (N : Nat) (t : Tm) : Nat → List Nat → List Nat → Place → Place → Prop where
  | nil {k p} : Compares E P terms fns named N t k [] [] p p
  | one {k a b as bs p q v w} (ha : p.S.terms[a]? = some v) (hb : p.S.terms[b]? = some w) (h : IsOne named p.S v w) (more : Compares E P terms fns named N t (k + 1) as bs p q) :
      Compares E P terms fns named N t k (a :: as) (b :: bs) p q
  | proof {k a b as bs p q} (h : TakesAProof E [] t k) (more : Compares E P terms fns named N t (k + 1) as bs p q) : Compares E P terms fns named N t k (a :: as) (b :: bs) p q
  | same {k a b as bs x y p p' q} (m : Mk E P terms fns named N (.vars [a, b] [x, y]) p p') (at_ins : P.code p'.pc = some (.same x y))
      (more : Compares E P terms fns named N t (k + 1) as bs { p' with pc := p'.pc + 1 } q) : Compares E P terms fns named N t k (a :: as) (b :: bs) p q

/-- Behind the comparisons all these are equal, two by two. -/
theorem Compares.gives (ops : OpsRight E P) (types : TypesRight E P) (g : E.grounded = true) {I us : Nat} {t : Tm} (ht : E.type I us = some t) {k : Nat} {as bs : List Nat} {p q : Place}
    (h : Compares E P terms fns named N t k as bs p q) : ∀ {D : Den} {σ : List CTm} {xs ys : List Tm} {u : CTm}, Fine T D named σ N p → (∀ s ∈ as, s < p.S.length) → (∀ s ∈ bs, s < p.S.length) →
    xs.length = k → All T.Same xs ys → T.ok ((Tm.const I us).apps (xs ++ as.map fun s => (D s).1)) → T.ok ((Tm.const I us).apps (ys ++ bs.map fun s => (D s).1)) →
    (∀ {D' : Den} {σ' : List CTm}, Alike p.S.length D D' → p.S.length ≤ q.S.length → Fine T D' named σ' N q → All T.Same (as.map fun s => (D' s).1) (bs.map fun s => (D' s).1) →
      Gives (theKernel T terms fns) P q.pc σ' u) → Gives (theKernel T terms fns) P p.pc σ u := by
  induction h with
  | nil => intro D σ xs ys u f _ _ _ _ _ _ go; exact go (fun _ _ => rfl) (Nat.le_refl _) f .nil
  | @one k a b as bs p q v w ha hb h _ ih =>
    intro D σ xs ys u f la lb lx hx ka kb go
    have e := h.right f.ok (f.ok.stands _ _ ha).is (f.ok.stands _ _ hb).is
    refine ih (xs := xs ++ [(D a).1]) (ys := ys ++ [(D b).1]) f (fun s m => la s (List.mem_cons_of_mem _ m)) (fun s m => lb s (List.mem_cons_of_mem _ m)) (by simp [lx])
      (hx.append (.cons (.inl e) .nil)) (by simpa using ka) (by simpa using kb) fun {D' σ'} al le f' all => go al le f' (.cons (.inl ?_) all)
    show (D' a).1 = (D' b).1
    rw [← al a (la _ (List.mem_cons_self ..)), ← al b (lb _ (List.mem_cons_self ..)), e]
  | @proof k a b as bs p q h _ ih =>
    intro D σ xs ys u f la lb lx hx ka kb go
    have o := one_of_args (f := .const I us) (g := .const I us) g ka kb (.refl _) hx
    have e := T.proof g (.inl ht) h ka (by rw [List.getElem?_append_right (by omega), lx, Nat.sub_self]; rfl) o.2.2.1 o.2.2.2
    refine ih (xs := xs ++ [(D a).1]) (ys := ys ++ [(D b).1]) f (fun s m => la s (List.mem_cons_of_mem _ m)) (fun s m => lb s (List.mem_cons_of_mem _ m)) (by simp [lx])
      (hx.append (.cons (.inr e) .nil)) (by simpa using ka) (by simpa using kb) fun {D' σ'} al le f' all => go al le f' (.cons (.inr ?_) all)
    show T.eq (D' a).1 (D' b).1
    rw [← al a (la _ (List.mem_cons_self ..)), ← al b (lb _ (List.mem_cons_self ..))]; exact e
  | @same k a b as bs x y p p' q m at_ins _ ih =>
    intro D σ xs ys u f la lb lx hx ka kb go
    have ha := la _ (List.mem_cons_self ..)
    have hb := lb _ (List.mem_cons_self ..)
    have both : ∀ s ∈ [a, b], s < p.S.length := by
      intro s m
      rcases List.mem_cons.1 m with rfl | m
      · exact ha
      · rw [List.mem_singleton.1 m]; exact hb
    obtain ⟨D1, σ1, mv, all⟩ := mk_right ops types m f both trivial
    have all : All (fun s x => Has T σ1 p'.n x (D1 s).1) [a, b] [x, y] := all
    cases all with | cons h1 all =>
    cases all with | cons h2 _ =>
    obtain ⟨_, u1, hu1, e1⟩ := h1
    obtain ⟨_, u2, hu2, e2⟩ := h2
    rw [map_alike mv.alike la] at ka
    rw [map_alike mv.alike lb] at kb
    have o := one_of_args (f := .const I us) (g := .const I us) g ka kb (.refl _) hx
    refine mv.puts.gives (.same at_ins hu1 hu2 (show OfOne T u1.1 u2.1 from o.same e1.symm e2.symm) fun eq => ?_)
    have eq : T.Same u1.1 u2.1 := eq
    have e : T.Same (D1 a).1 (D1 b).1 := .trans (.symm e1) (.trans eq e2)
    refine ih (xs := xs ++ [(D1 a).1]) (ys := ys ++ [(D1 b).1]) (mv.fine.other mv.fine.len (fun _ _ => rfl) (Nat.le_refl _))
      (fun s m => Nat.lt_of_lt_of_le (la s (List.mem_cons_of_mem _ m)) mv.slots) (fun s m => Nat.lt_of_lt_of_le (lb s (List.mem_cons_of_mem _ m)) mv.slots) (by simp [lx])
      (hx.append (.cons e .nil)) (by simpa using ka) (by simpa using kb)
      fun {D' σ'} al le f' all => go (mv.alike.trans al mv.slots) (Nat.le_trans mv.slots le) f' (.cons ?_ all)
    show T.Same (D' a).1 (D' b).1
    rw [← al a (Nat.lt_of_lt_of_le ha mv.slots), ← al b (Nat.lt_of_lt_of_le hb mv.slots)]; exact e

/-- That the recursor `r`, the constant `c` with these arguments for all but its proof, goes on with its rule for the type's first constructor `d`, behind some comparisons. -/
structure ByValues (E : World O) (P : Program Nat O) (terms : Nat → CTm) (fns : Nat → Fn) (named : List Nat) (N : Nat) (c ls : Nat) (r : Recursor) (as : List Nat) (d : Nat) (p q : Place) : Prop where
  is_ : ∃ (t b u tI : Tm) (us : Nat) (its own : List Nat) (S1 S2 : Slots), Declared E c ls as (.pi t b) ∧ Heads named r.of us t as.reverse p.S [] S1 its ∧ t.plain = true ∧
    r.params ≤ its.length ∧ E.firstCtor r.of = some d ∧ (E.ctor d).isSome ∧ Declared E d us (its.take r.params) u ∧ Heads named r.of us u (its.take r.params).reverse S1 [] S2 own ∧ u.plain = true ∧
    E.type r.of us = some tI ∧ Compares E P terms fns named N tI 0 its own { p with S := S2 } q

theorem ByValues.gives {c ls d : Nat} {r : Recursor} {as : List Nat} {p q : Place} (h : ByValues E P terms fns named N c ls r as d p q) (ops : OpsRight E P) (types : TypesRight E P)
    (g : E.grounded = true) (hr : E.recursor c = some r) (k : r.k = true) (n : as.length = r.major) {D : Den} {σ : List CTm} {u : CTm} (f : Fine T D named σ N p) (la : ∀ s ∈ as, s < p.S.length)
    (good : T.ok ((Tm.const c ls).apps (as.map fun s => (D s).1)))
    (go : ∀ {D' : Den} {σ' : List CTm}, Alike p.S.length D D' → p.S.length ≤ q.S.length → Fine T D' named σ' N q → (∀ {m side : Tm} {j : Nat}, r.rules.findIdx? (·.1 = d) = some j →
      r.rules[j]? = some (d, 0) → E.side c j ls = some side → Red E T.eq (.app ((Tm.const c ls).apps (as.map fun s => (D' s).1)) m) (side.apps ((as.map fun s => (D' s).1).take r.first))) →
      Gives (theKernel T terms fns) P q.pc σ' u) : Gives (theKernel T terms fns) P p.pc σ u := by
  obtain ⟨t, b, w, tI, us, its, own, S1, S2, tk, h1, pl, lp, ct, is_, dc, h2, pl', ht, cs⟩ := h
  -- the type that the recursor takes there is good, with its parameters the constructor, and so is that one's type
  have t1 := tk.right D named
  have k1 : T.ok (D.look named (.term t as.reverse)) := T.dom (T.type good t1)
  obtain ⟨D1, a1, ok1, l1, hi, p1⟩ := heads_right h1 f.ok (fun s m => la s (List.mem_reverse.1 m)) (fun i m => by simp at m) k1
  have e1 : D.look named (.term t as.reverse) = (Tm.const r.of us).apps (its.map fun s => (D1 s).1) := by
    have p1 : Plain _ _ := p1
    rw [show D.look named (.term t as.reverse) = t.inst (D.env named as.reverse) 0 from rfl, env_alike a1 f.ok.first fun s m => la s (List.mem_reverse.1 m)]; exact p1.one (plain_inst pl)
  have hi' : ∀ s ∈ its.take r.params, s < S1.length := fun s m => hi s (List.mem_of_mem_take m)
  have split : ∀ D : Den, ((its.take r.params).map fun s => (D s).1) ++ ((its.drop r.params).map fun s => (D s).1) = its.map fun s => (D s).1 := fun D => by
    rw [← List.map_append, List.take_append_drop]
  have k2 := T.first hr k ct is_ (ps := (its.take r.params).map fun s => (D1 s).1) (rest := (its.drop r.params).map fun s => (D1 s).1) (us := us) (by simp; omega) (by rw [split, ← e1]; exact k1)
  have k3 := T.type k2 (dc.right D1 named)
  have f1 : Fine T D1 named σ N { p with S := S1 } := f.set_.fine ok1 f.len (heads_vars h1 f.set_)
  obtain ⟨D2, a2, ok2, l2, hj, p2⟩ := heads_right h2 ok1 (fun s m => hi' s (List.mem_reverse.1 m)) (fun i m => by simp at m) k3
  have own_ : ∀ {D3 : Den}, Alike S2.length D2 D3 → D3.look named (.term w (its.take r.params).reverse) = (Tm.const r.of us).apps (own.map fun s => (D3 s).1) := fun {D3} a3 => by
    have p2 : Plain _ _ := p2
    have lk : D2.look named (.term w (its.take r.params).reverse) = D3.look named (.term w (its.take r.params).reverse) :=
      look_alike a3 ok2.first (at_ := .term _ _) fun s m => Nat.lt_of_lt_of_le (hi' s (List.mem_reverse.1 m)) l2
    rw [← lk, ← map_alike a3 hj]; exact p2.one (plain_inst pl')
  have k4 : T.ok ((Tm.const r.of us).apps (own.map fun s => (D2 s).1)) := by
    rw [← own_ (D3 := D2) fun _ _ => rfl, ← look_alike a2 ok1.first (at_ := .term _ _) fun s m => hi' s (List.mem_reverse.1 m)]; exact k3
  have k5 : T.ok ((Tm.const r.of us).apps (its.map fun s => (D2 s).1)) := by rw [← map_alike a2 hi, ← e1]; exact k1
  have f2 : Fine T D2 named σ N { p with S := S2 } := f1.set_.fine ok2 f1.len (heads_vars h2 f1.set_)
  refine cs.gives ops types g ht (xs := []) (ys := []) f2 (fun s m => Nat.lt_of_lt_of_le (hi s m) l2) hj rfl .nil k5 k4 fun {D3 σ3} a3 l3 f3 all => ?_
  have a13 := a2.trans a3 l2
  have a03 := a1.trans a13 l1
  have l03 := Nat.le_trans l1 (Nat.le_trans l2 l3)
  refine go a03 l03 f3 fun {m side j} first it s => ?_
  -- what the recursor's type says of its proof, with the slots as they are now
  have t3 := tk.right D3 named
  have e3 : D3.look named (.term t as.reverse) = (Tm.const r.of us).apps (((its.take r.params).map fun s => (D3 s).1) ++ ((its.drop r.params).map fun s => (D3 s).1)) := by
    rw [split, ← map_alike a13 hi, ← e1, look_alike a03 f.ok.first (at_ := .term _ _) fun s m => la s (List.mem_reverse.1 m)]
  have t3 : Ty E ((Tm.const c ls).apps (as.map fun s => (D3 s).1)) (.pi (D3.look named (.term t as.reverse)) (b.inst (D3.env named as.reverse) 1)) := t3
  rw [e3] at t3
  have t4 := dc.right D3 named
  rw [own_ a3] at t4
  have k6 : T.ok ((Tm.const r.of us).apps (its.map fun s => (D3 s).1)) := by rw [← map_alike a3 fun s m => Nat.lt_of_lt_of_le (hi s m) l2]; exact k5
  exact .ruleKv g hr k (by simpa using n) t3 (by simp; omega) ct is_ t4 (by rw [split]; exact (Theory.Same.apps k6 (.refl _) all).eq k6) first it s

end Rules
