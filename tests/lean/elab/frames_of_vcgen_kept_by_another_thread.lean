-- min-lean: 4.35.0 (`Std.WP` is new there)
import Lean
import Std.WP
/-! spec 003 FR13, as `functions_kept_by_another_thread.lean`: `vcgen` gives functions to a procedure of the user's that finds frames, and takes
one back. Each goes by way of another thread here. Everything prints what stock Lean prints. -/

set_option experimental.vcgen true
set_option grind.warning false
open Lean Order Meta Elab Tactic Sym Std WP

/-- `a` through the memory of another thread, and back. -/
def elsewhere (a : α) : IO α := do
  let r ← IO.mkRef (some a)
  let t ← IO.asTask (prio := .dedicated) do
    let some a ← r.get | throw (IO.userError "it's gone")
    r.set (some a)
    return some a
  let some a ← IO.ofExcept t.get | throw (IO.userError "it's gone")
  return a

open Lean.Elab.Tactic.VCGen in
/-- The library's own procedure, each function that it's given or returns by way of another thread. -/
@[frameproc] def framesElsewhere : FrameProc :=
  { meetFrameProc with
    prog := ``StateT
    proc := fun i => do
      let i := { i with mkOpApp := ← elsewhere i.mkOpApp }
      let .commit states k ← defaultFrameInferenceProc i | return .decline
      let k ← elsewhere k
      return .commit states fun goal => do
        logInfo "framed"
        k { goal with splitLatticeOp? := ← elsewhere goal.splitLatticeOp? } }

@[irreducible] def next : StateM (Nat × Nat) Nat := do
  let n ← Prod.fst <$> get
  modify (fun s => (s.1 + 1, s.2))
  pure n

@[spec] theorem next_spec : ⦃ fun s => ⌜s.1 = n⌝ ⦄ next ⦃ fun r s => ⌜r = n ∧ s.1 = n + 1⌝ ⦄ := by
  unfold next
  vcgen <;> simp_all

theorem next_frames {F P : Nat × Nat → Prop} (h : ∀ s a, F { s with fst := a } = F s) : WP.Frames meet next F P := by
  refine WP.frames_of_conjunctive (PartialOrder.rel_trans (meet_le_right _ _) ?_) (fun _ => meet_le_right _ _)
  vcgen [next] with finish

example : ⦃ fun s => ⌜s.1 = 0 ∧ s.2 = 7⌝ ⦄ next ⦃ fun r s => ⌜r = 0 ∧ s.2 = 7⌝ ⦄ := by
  vcgen frames | next => fun s => ⌜s.2 = 7⌝
  all_goals first | (apply next_frames; simp) | grind
