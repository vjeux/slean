import Own.LoopSim
import Own.Replace

/-! # A whole program with the loops of some functions changed -/

namespace Own

section
variable {P Q : Prog}

/-- **The loop pass changes nothing a program does.** `P`: certified code; `Q`: the same with the loops of some functions
changed as the check allows. Whatever a call does in `Q`, from a heap whose references are all counted, it does in `P`, in
as many steps or more: the same result, the same heap, and an end where `P` ends. -/
theorem loops_ok (hP : ProgOk P) (hw : SameWorld P Q)
    (hc : ∀ f, Q.fns f = P.fns f ∨ ∃ cs old new loops, Changed P Q f cs old new loops)
    {n f H vs r F top W} (hpre : Pre P H F top W (P.sig f).params vs) (hl : (P.sig f).params.length = vs.length)
    (hrun : Run Q n (.call f H vs) r) : ∃ m, n ≤ m ∧ Run P m (.call f H vs) r := by
  refine calls_ok (of := id) ⟨hw, hP.world, fun hl hpre _ h => (safe hP h _ _ _ hl hpre).2 _ _ rfl, fun f => ?_⟩ n f hl hpre hrun
  rcases hc f with h | ⟨cs, old, new, loops, h⟩
  · exact .inl ⟨rfl, h, hP.sig f, hP.fns f, fun _ _ _ _ _ => rfl⟩
  · -- (such a loop calls nothing of the program's but itself)
    refine .inr fun n _ H vs r F top W hl hpre hrun => ?_
    rw [h.sig] at hpre hl
    exact call_same h (fun K _ => has h K) hpre hl hrun

/-- And what `P`'s certificate promises holds of `Q`: no run of it touches an object that is not there, or frees or changes one
something else holds. -/
theorem loops_safe (hP : ProgOk P) (hw : SameWorld P Q)
    (hc : ∀ f, Q.fns f = P.fns f ∨ ∃ cs old new loops, Changed P Q f cs old new loops)
    {n f H vs r F top W} (hpre : Pre P H F top W (P.sig f).params vs) (hl : (P.sig f).params.length = vs.length)
    (hrun : Run Q n (.call f H vs) r) : r ≠ .bad ∧ ∀ H' v, r = .ok H' v → Post H F W H' v ∧ HeldRet (P.sig f).held H' v := by
  obtain ⟨m, _, h⟩ := loops_ok hP hw hc hpre hl hrun
  exact safe hP h F top W hl hpre

end
end Own

#print axioms Own.loops_ok
#print axioms Own.loops_safe
