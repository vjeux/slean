import KernelDecide.CheckSame
/-! # The maker, once more: `K`'s rule and its code, a function's way, and its choices (`Machine::{unfold_k, run, choose}`)

| here | in the code | as read |
|---|---|---|
| `ruleOfK` | `engines/slean-kernel/src/rules/kind.rs` `Machine::rule_of_k` | `9fe07776` |
-/
namespace Rules
variable {O : Type} [DecidableEq O] {F : Fun_ O}

/-- What `rule_of_k` finds: the rule's side. -/
structure RuleOfK (F : Fun_ O) (n ls : Nat) (r : Recursor) (major : Nat) (c : Now) where
  side : Nat
  d : Now
  same : d.Same c
  ctor : Nat
  is_ : IsK F.B.E F.named r (c.S.up F.B.t) major ctor (d.S.up F.B.t)
  ru : IsRule F.B.E r n ls ctor 0 (F.B.t.tm side)

/-- Whether the type at hand is of a sort by its constant's declaration (`sort_of`): the kernel asks for that before it looks at the parts of two types that aren't one term. -/
def hasASort (F : Fun_ O) (S : Knows_) (T : Named_) : Bool := match declared F.B T.c T.ls T.args.length with
  | some b => match stands F S (.term b T.args.reverse) with
    | some (.inl (q, _)) => match F.B.t.view q with
      | .sort _ => true
      | _ => false
    | _ => false
  | none => false

omit [DecidableEq O] in
theorem hasASort_ok {S : Knows_} {A : Named_} (h : hasASort F S A = true) : HasSort F.B.E F.named (S.up F.B.t) ⟨A.c, A.ls, A.args⟩ := by
  unfold hasASort at h
  split at h
  · rename_i b hb
    split at h
    · rename_i q env hq
      split at h
      · rename_i l hl
        refine ⟨F.B.t.tm b, l, env, declared_ok hb, ?_⟩
        have := standsFor_ok hq
        simp only [upIt] at this
        rw [show F.B.t.tm q = .sort l from view_tm hl] at this
        exact this
      · cases h
    · cases h
  · cases h

def ruleOfK (F : Fun_ O) (n ls : Nat) (r : Recursor) (major : Nat) (c : Now) : Option (RuleOfK F n ls r major c) :=
  match hv : c.S.terms[major]? with
  | none => none
  | some v => match ht : typeOf F c.S v with
    | none => none
    | some (t, env1, S1, k1) => match hd : ({ c with S := S1 } : Now).takes k1 with
      | none => none
      | some c1 => match comesToType F false t env1 c1 with
        | none => none
        | some ⟨(T, c2), h2⟩ => match hf : F.B.E.firstCtor T.c with
          | none => none
          | some d => match hr : ruleOf F.B r n ls d, hu : declared F.B d T.ls (T.args.take r.params).length with
            | some (_, 0, side), some u => match hh : heads F (u + 1) u (T.args.take r.params).reverse c2.S [] with
              | none => none
              | some (U, S3, k3) => match hd3 : ({ c2 with S := S3 } : Now).takes ((T.args.take r.params).length + k3) with
                | none => none
                | some c3 =>
                  if h : T.c = r.of ∧ r.params ≤ T.args.length ∧ (F.B.E.ctor d).isSome = true ∧ F.B.t.isPlain (u + 1) u = true ∧ U.c = T.c ∧ U.ls = T.ls ∧ c2.Same c1 then
                    match areSame F T.args U.args c3 with
                    | none => none
                    | some a => if hs : a.proofs = true ∧ hasASort F a.d.S T = false then none else
                      some ⟨side, { a.d with parts := if a.proofs then a.d.parts - T.args.length else a.d.parts },
                        a.same.trans ((takes_S hd3).2.trans (h.2.2.2.2.2.2.trans (takes_S hd).2)), d, by
                        have q1 := typeOf_ok ht
                        have e1 := (takes_S hd).1
                        have e3 := (takes_S hd3).1
                        refine ⟨v.up F.B.t, F.B.t.tm t, F.B.t.tm u, env1, T.ls, T.args, U.args, S1.up F.B.t, c2.S.up F.B.t, S3.up F.B.t, a.proofs, up_term hv, q1, ?_, h.2.1, ?_, h.2.2.1, declared_ok hu, ?_, isPlain_ok h.2.2.2.1, ?_, ?_⟩
                        · have : Comes_ F t env1 c1 T c2 := h2
                          unfold Comes_ at this
                          rw [e1, h.1] at this; exact this
                        · rw [← h.1]; exact hf
                        · have := heads_ok hh
                          rw [h.2.2.2.2.1, h.2.2.2.2.2.1, h.1] at this; exact this
                        · have := a.ok; rw [e3] at this; exact this
                        · intro p
                          have hs' : hasASort F a.d.S T = true := by
                            cases hq : hasASort F a.d.S T with
                            | true => rfl
                            | false => exact absurd ⟨p, hq⟩ hs
                          have := hasASort_ok hs'
                          rw [h.1] at this; exact this, ruleOf_ok hr⟩
                  else none
            | _, _ => none

end Rules
