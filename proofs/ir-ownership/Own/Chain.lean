import Own.InlineOk
import Own.LoopProg
import Own.Once

/-! # One change after the other

What slean's passes do to a program, in their order: code of others in the place of calls (`inline_ok`), what the third check accepts (`code_ok`),
and second forms where an array is held once (`once_ok`). Each of the three theorems goes from certified code to the next, so the code after
the first change has to be certified again; slean asks the first check of it before the second. -/

namespace Own

section
variable {second : String → Option String} {P Q R S : Prog}

/-- **All of it together changes nothing a program does.** `P`: certified code; `Q`: the same with functions' code in the place of calls, certified, too;
`R`: `Q` with functions changed, each as the third check allows; `S`: `R` with calls going to second forms, each function that has one certified. Whatever
a call does in `S`, given what its signature asks for, it does in `P`: the same result, the same objects in memory, and an end where `P` ends.
And it never goes bad. -/
theorem chain_ok (hP : ProgOk P) (hw : SameWorld P Q) (hi : ∀ f, Q.fns f = P.fns f ∨ ∃ c, Inlined P Q f c)
    (hQ : ProgOk Q) (hw' : SameWorld Q R) (hc : ∀ f, R.fns f = Q.fns f ∨ ∃ gr old new pl, Changed Q R f gr old new pl)
    (ha : Asked second R S) (hS : ∀ f, S.fns f = R.fns f ∨ ∀ g, S.fns f = some g → ∃ cert, FnOk S g cert)
    {n f H vs r F top W} (hpre : Pre P H F top W (P.sig f).params vs) (hl : (P.sig f).params.length = vs.length)
    (hrun : Run S n (.call f H vs) r) : (∃ m, n ≤ many * (many * m) ∧ Run P m (.call f H vs) r) ∧ r ≠ .bad ∧
      ∀ H' v, r = .ok H' v → Post H F W H' v ∧ HeldRet (P.sig f).held H' v := by
  have hsig : Q.sig = P.sig := by rw [hw]
  obtain ⟨⟨k, h1, h2⟩, h3, h4⟩ := once_ok hQ hw' hc ha hS (hpre := by rw [hsig]; exact hpre.world hw) (by rw [hsig]; exact hl) hrun
  obtain ⟨m, h5, h6⟩ := inline_ok hP hw hi hpre hl h2
  refine ⟨⟨m, Nat.le_trans h1 (Nat.mul_le_mul_left many h5), h6⟩, h3, fun H' v h => ?_⟩
  rw [← hsig]; exact h4 H' v h

end
end Own

#print axioms Own.chain_ok
