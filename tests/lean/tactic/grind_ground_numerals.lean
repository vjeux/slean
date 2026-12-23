import Lean.Elab.Tactic
/-! E-matching ground numeral patterns against other numerals: `matchGroundPattern` runs `isDefEq`
as Lean v4.36.0 does, also where both classes have distinct interpreted roots (upstream's
lean4#16989 skips it after v4.36.0; the draws it would skip are in
grind_ground_numerals_fresh_names.lean), and a traced run shows the same trace nodes. -/

-- spec 001 FR1: slean's output is Lean v4.36.0's.

set_option linter.unusedVariables false in
example (f : Int → Int → Int) (c₀ c₁ x₀ x₁ : Int)
    (hb₀ : ∀ v : Int, 1 ≤ v → v < 16 → f c₀ v = 0)
    (hb₁ : ∀ v : Int, 1 ≤ v → v < 16 → f c₁ v = 0)
    (hr₀ : x₀ < 4294967296)
    (hr₁ : x₁ < 4294967296) : True := by
  fail_if_success have : False := by grind
  trivial

example (f : Int → Int) (h : ∀ v, 3 ≤ v → f v = 7) (x : Int) (hx : 5 ≤ x) : f x = 7 := by
  grind

example (g : Nat → Nat) (h : ∀ n, g (n + 2) = g n + 1) : g 6 = g 0 + 3 := by
  grind

open Lean Elab Tactic in
/-- `t` with `trace.Meta.isDefEq` on: of what it prints, the lines that compare two numerals. (The questions
of `simp` are in the trace too, and are none of `grind`'s matching.) -/
elab "numerals " t:tactic : tactic => do
  let before ← getTraces
  modifyTraces fun _ => {}
  withOptions (·.setBool `trace.Meta.isDefEq true) do evalTactic t
  let new ← getTraces
  modifyTraces fun _ => before
  let mut out := #[]
  for t in new do
    for line in (← t.msg.toString).splitOn "\n" do
      let [l, r] := line.splitOn " =?= " | continue
      let some l := (l.splitOn "️ ").getLast? | continue
      if l.toInt?.isSome && r.toInt?.isSome then out := out.push line
  logInfo ("\n".intercalate out.toList)

-- A traced run shows `isDefEq` on distinct numerals as v4.36.0 does.
set_option linter.unusedVariables false in
example (f : Int → Int → Int) (c x : Int) (hb : ∀ v : Int, 1 ≤ v → v < 3 → f c v = 0)
    (hr : x < 7) : True := by
  numerals (fail_if_success have : False := by grind)
  trivial
