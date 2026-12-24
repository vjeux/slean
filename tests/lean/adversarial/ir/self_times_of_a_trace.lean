import Lean
/-!
spec 002 FR36: `TraceTree.selfElapsed` is `max 0 x`, by the `max` of floats that this version has (`maxOfLe`): 0 for a time that is no number,
and the second of two that are equal, so a negative zero stays one.
-/
open Lean PostprocessTraces

def node (a b : Float) (children : Array TraceTree := #[]) : TraceTree :=
  .node { cls := `a, startTime := a, stopTime := b, collapsed := false, tag := "" } default children id
def nan : Float := 0.0 / 0.0
def inf : Float := 1.0 / 0.0
def times : List Float := [0, -0.0, 1, 2.5, -3, 1e300, inf, -inf, nan]

def main : IO Unit := do
  for a in times do for b in times do
    let t := node a b
    let u := node a b #[node 0 1, node b a]
    IO.println s!"{a} to {b}: {t.elapsed.toBits} {t.selfElapsed.toBits} {(max 0 t.elapsed).toBits}, with children {u.selfElapsed.toBits}"
    unless t.selfElapsed.toBits == (max 0 (t.elapsed - 0)).toBits do IO.println "  not the maximum"

#eval main
