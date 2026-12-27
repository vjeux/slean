import TasksAsLeans.Own
import TasksAsLeans.Abs

/-!
# Slean's steps, one by one, as official Lean's

`Follows P a b`: official Lean gets from `a` to `b` by steps of its own, none or some. Here are the steps of slean's that are shown to be such ones.
-/

namespace Tasks
variable {M L V : Type}

/-- What's new in the step has no thread yet: so nobody's thread is taken for another one's. (It isn't so in every state that can be written down.) -/
def Calm (P : Prog M L V) (a : State M L V) : Official.Who → Prop
  | .thread i => i ≤ a.nextTask ∧ ∀ h, a.threads i = some h → h.waits = none → match h.frames with
    | .hands (t :: _) :: _ | .adds t _ :: _ => t + 1 = i ∨ a.threads (t + 1) = none
    | .runs _ l :: _ => match P.act l with
      | .spawn _ _ _ | .dep _ _ _ _ | .promise _ => a.tasks a.nextTask = none ∧ a.threads (a.nextTask + 1) = none
      | _ => True
    | _ => True
  | .looker => ∀ t b, a.first = some (t, b) → a.threads (t + 1) = none
  | _ => True

/-- `q`: where a worker that waits at the queue could come, it's its own step. (So whoever could come again and again does so again and again.)
`m`: the memory stays. -/
inductive Follows (P : Prog M L V) : State M L V → State M L V → Prop where
  | refl {a} : Follows P a a
  | step {a b c} (w : Official.Who) (h : Official.moves P a w = some b) (q : w = .idle ∨ Official.comes a = none) (t : Follows P b c) (m : b.mem = a.mem := by rfl) (k : Calm P a w := by trivial) : Follows P a c

theorem Follows.one {P : Prog M L V} {a b : State M L V} (w : Official.Who) (h : Official.moves P a w = some b) (q : w = .idle ∨ Official.comes a = none)
    (m : b.mem = a.mem := by rfl) (k : Calm P a w := by trivial) : Follows P a b := .step w h q .refl m k
theorem Follows.trans {P : Prog M L V} {a b c : State M L V} (h : Follows P a b) (k : Follows P b c) : Follows P a c := by
  induction h with
  | refl => exact k
  | step w h q _ m n ih => exact .step w h q (ih k) m n

/-- The same, and `w` moves in it. Only that step may change the memory. -/
def By (P : Prog M L V) (w : Official.Who) (a b : State M L V) : Prop :=
  ∃ c d, Follows P a c ∧ Official.moves P c w = some d ∧ (w = .idle ∨ Official.comes c = none) ∧ Calm P c w ∧ Follows P d b

theorem By.one {P : Prog M L V} {a b : State M L V} {w : Official.Who} (h : Official.moves P a w = some b) (q : w = .idle ∨ Official.comes a = none) (k : Calm P a w := by trivial) : By P w a b :=
  ⟨a, b, .refl, h, q, k, .refl⟩
theorem By.trans {P : Prog M L V} {a b c : State M L V} {w : Official.Who} (h : By P w a b) (k : Follows P b c) : By P w a c := by
  obtain ⟨x, y, f, m, q, n, g⟩ := h; exact ⟨x, y, f, m, q, n, g.trans k⟩
theorem Follows.by_ {P : Prog M L V} {a b c : State M L V} {w : Official.Who} (h : Follows P a b) (k : By P w b c) : By P w a c := by
  obtain ⟨x, y, f, m, q, n, g⟩ := k; exact ⟨x, y, h.trans f, m, q, n, g⟩

/-- With the lock taken nobody comes. -/
theorem comes_locked {a : State M L V} {h : Holder} (e : a.lock = some h) : Official.comes a = none := by
  unfold Official.comes; simp [e]

namespace LSt

end LSt
end Tasks

