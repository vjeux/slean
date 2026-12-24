import Lean
open Lean PostprocessTraces

/-! spec 002 FR36: the time of a trace's node without its children is `max 0 x`, by this version's `max` of floats (`maxOfLe`): 0 where
`x` is no number. slean up to 1.12.0 had Lean 4.36.0's rule in this version, too, by which it stays no number. -/

def nan : Float := 0.0 / 0.0
def t (a b : Float) : TraceTree :=
  .node { cls := `a, startTime := a, stopTime := b, collapsed := false, tag := "" } default #[] id
def good (t : TraceTree) : Bool :=
  t.selfElapsed.toBits == (max (0 : Float) (t.elapsed - t.children.foldl (fun s c => s + c.elapsed) 0)).toBits
#eval good (t 0 nan)
theorem slow (t : TraceTree) : good t = true := by simp [good, TraceTree.selfElapsed]
theorem fast : good (t 0 nan) = false := by native_decide
theorem no : False := by have := (slow _).symm.trans fast; contradiction
#print axioms no
