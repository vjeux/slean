import Own.LoopSim
import Own.Replace

/-! # A whole program with some of its functions changed -/

namespace Own

section
variable {P Q : Prog}

/-- **A change that the check accepts changes nothing a program does.** `P`: certified code; `Q`: the same with any number of functions
changed, each as the check allows. Whatever a call does in `Q`, from a heap whose references are all counted, it does in `P`: the same
result, the same heap, and an end where `P` ends, since `P` has a step for each `many` of `Q`. -/
theorem code_ok (hP : ProgOk P) (hw : SameWorld P Q)
    (hc : ∀ f, Q.fns f = P.fns f ∨ ∃ gr old new pl, Changed P Q f gr old new pl)
    {n f H vs r F top W} (hpre : Pre P H F top W (P.sig f).params vs) (hl : (P.sig f).params.length = vs.length)
    (hrun : Run Q n (.call f H vs) r) : ∃ m, n ≤ many * m ∧ Run P m (.call f H vs) r := by
  refine calls_ok (of := id) ⟨hw, hP.world, fun hl hpre _ h => (safe hP h _ _ _ hl hpre).2 _ _ rfl, fun f => ?_⟩ n f hl hpre hrun
  rcases hc f with h | ⟨gr, old, new, loops, h⟩
  · exact .inl ⟨rfl, h, hP.sig f, hP.fns f, fun _ _ _ _ _ => rfl⟩
  · refine .inr fun n hcalls H vs r F top W hl hpre hrun => ?_
    rw [hP.sig f old h.was] at hpre hl
    exact call_same hP hw h (has hP hw h n (.of hcalls)) hpre hl hrun

/-- And what `P`'s certificate promises holds of `Q`: no run of it touches an object that is not there, or frees or changes one
something else holds. -/
theorem code_safe (hP : ProgOk P) (hw : SameWorld P Q)
    (hc : ∀ f, Q.fns f = P.fns f ∨ ∃ gr old new pl, Changed P Q f gr old new pl)
    {n f H vs r F top W} (hpre : Pre P H F top W (P.sig f).params vs) (hl : (P.sig f).params.length = vs.length)
    (hrun : Run Q n (.call f H vs) r) : r ≠ .bad ∧ ∀ H' v, r = .ok H' v → Post H F W H' v ∧ HeldRet (P.sig f).held H' v := by
  obtain ⟨m, _, h⟩ := code_ok hP hw hc hpre hl hrun
  exact safe hP h F top W hl hpre

end
end Own

#print axioms Own.code_ok
#print axioms Own.code_safe
