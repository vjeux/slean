import Lean
open Lean Meta

/-! Simp.checkLoops against Lean: a pair of theorems that rewrite into each other is reported
(forced: a plain warning naming the other theorem), a terminating theorem is not, and loop
checking is skipped when not forced and the linter is off. -/

opaque f : Nat → Nat
opaque g : Nat → Nat
theorem fg (n : Nat) : f n = g n := sorry
theorem gf (n : Nat) : g n = f n := sorry
theorem f0 : f 0 = 0 := sorry

def thmsOf (names : List Name) : MetaM SimpTheorems := do
  let mut s : SimpTheorems := {}
  for n in names do
    s ← s.addConst n
  return s

#eval show MetaM Unit from do
  let s ← thmsOf [``fg, ``gf, ``f0]
  let ctx ← Simp.mkContext { maxSteps := 200 } (simpTheorems := #[s])
  for n in [``fg, ``f0] do
    let thms ← mkSimpTheoremFromConst n
    for thm in thms do
      Simp.checkLoops true ctx (Simp.mkDefaultMethodsCore {}) thm
  let thms ← mkSimpTheoremFromConst ``fg
  for thm in thms do
    Simp.checkLoops false ctx (Simp.mkDefaultMethodsCore {}) thm
  IO.println "done"
