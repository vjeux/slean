import Own.Hands
import Own.InlineOk

/-! # One change after the other

What slean's passes do to a program, in their order: code of others in the place of calls (`inline_ok`), what the third check accepts (`code_ok`),
second forms where an array is held once (`once_ok`), and fields that change hands where their object goes away (`hands_ok`, which has the two before
it, too). Each of these goes from certified code to the next, so the code after the first change has to be certified again; slean asks the first check
of it before the second.

The first change is made to one function after the other, the innermost calls first: what's put in the place of a call has others' code in it
already. So it's many steps, `inline_ok` for each, and each function that a step changes is certified before the next. -/

namespace Own

/-- `Q` is `P` after so many steps. In each, functions get the code of others in the place of calls, as the check allows: the code that those have
before the step, whatever was put into it. And what the step gives is certified. -/
inductive Inlines : Nat → Prog → Prog → Prop where
  | none {P} : Inlines 0 P P
  | step {s P Q R} : Inlines s P Q → SameWorld Q R → (∀ f, R.fns f = Q.fns f ∨ ∃ c, Inlined Q R f c) → ProgOk R → Inlines (s + 1) P R

section
variable {second : String → Option String} {P Q R S : Prog}

theorem Inlines.world {s} (h : Inlines s P Q) : SameWorld P Q := by
  induction h with
  | none => exact rfl
  | step _ hw _ _ ih => exact Eq.trans hw ih

theorem Inlines.ok {s} (h : Inlines s P Q) (hP : ProgOk P) : ProgOk Q := by
  cases h with
  | none => exact hP
  | step _ _ _ hR => exact hR

/-- **Inlining in many steps changes nothing a program does**, as `inline_ok` has it for one. -/
theorem inlines_ok {s} (h : Inlines s P Q) (hP : ProgOk P) {n f H vs r F top W} (hpre : Pre P H F top W (P.sig f).params vs)
    (hl : (P.sig f).params.length = vs.length) (hrun : Run Q n (.call f H vs) r) : ∃ m, n ≤ many ^ s * m ∧ Run P m (.call f H vs) r := by
  induction h generalizing n with
  | none => exact ⟨n, by simp, hrun⟩
  | @step s P Q R h hw hi _ ih =>
    have hsig : Q.sig = P.sig := by rw [h.world]
    obtain ⟨k, h1, h2⟩ := inline_ok (h.ok hP) hw hi (by rw [hsig]; exact hpre.world h.world) (by rw [hsig]; exact hl) hrun
    obtain ⟨m, h3, h4⟩ := ih hP hpre hl h2
    refine ⟨m, Nat.le_trans h1 ?_, h4⟩
    rw [Nat.pow_succ, Nat.mul_comm (many ^ s), Nat.mul_assoc]
    exact Nat.mul_le_mul_left many h3

/-- **All of it together changes nothing a program does.** `P`: certified code; `Q`: the same with functions' code in the place of calls, in some steps;
`R`: `Q` with functions changed, each as the third check allows; `S`: `R` with calls going to second forms, each function that has one certified, and with
fields changing hands in some functions, each certified as it is (`M`). Whatever a call does in `S`, given what its signature asks for, it does in `P`: the
same result, the same objects in memory, and an end where `P` ends. And it never goes bad. -/
theorem chain_ok {s} {M : Fn → Prop} (hP : ProgOk P) (hi : Inlines s P Q) (hw : SameWorld Q R) (hc : ∀ f, R.fns f = Q.fns f ∨ ∃ gr old new pl, Changed Q R f gr old new pl)
    (ha : Asked second R S) (hS : ∀ f, S.fns f = R.fns f ∨ ∀ g, S.fns f = some g → ∃ cert, FnOk S g cert)
    (hM : ∀ f g, S.fns f = some g → M g → ∃ cert, FnOk S g cert)
    {n f H vs r F top W} (hpre : Pre P H F top W (P.sig f).params vs) (hl : (P.sig f).params.length = vs.length)
    (hrun : RunH S M n (.call f H vs) r) : (∃ m, n ≤ many * (many ^ s * m) ∧ Run P m (.call f H vs) r) ∧ r ≠ .bad ∧
      ∀ H' v, r = .ok H' v → Post H F W H' v ∧ HeldRet (P.sig f).held H' v := by
  have hsig : Q.sig = P.sig := by rw [hi.world]
  obtain ⟨⟨k, h1, h2⟩, h3, h4⟩ :=
    hands_ok (hi.ok hP) hw hc ha hS hM (hpre := by rw [hsig]; exact hpre.world hi.world) (by rw [hsig]; exact hl) hrun
  obtain ⟨m, h5, h6⟩ := inlines_ok hi hP hpre hl h2
  refine ⟨⟨m, Nat.le_trans h1 (Nat.mul_le_mul_left many h5), h6⟩, h3, fun H' v h => ?_⟩
  rw [← hsig]; exact h4 H' v h

end
end Own

#print axioms Own.inlines_ok
#print axioms Own.chain_ok
