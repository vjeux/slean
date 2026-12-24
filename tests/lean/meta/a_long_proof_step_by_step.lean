import Lean
/-!
spec 027 FR47. A proof put together step by step, each step holding the proof so far: `mkEqTrans h (step i)`. Which object an answer has for
a part mustn't be looked for in the whole proof each time: that took the square of its length, 10 s for 4,000 steps, where stock Lean
takes 17 ms.
-/
open Lean Meta
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def nat := mkConst ``Nat
def chain (n : Nat) : MetaM Nat := do
  withLocalDeclD `f (.forallE `x nat nat .default) fun f => do
    let at' (i : Nat) := Expr.app f (mkRawNatLit i)
    let ty := Expr.forallE `i nat (mkApp3 (mkConst ``Eq [1]) nat (.app f (.bvar 0)) (.app f (.app (mkConst ``Nat.succ) (.bvar 0)))) .default
    withLocalDeclD `s ty fun s => do
      let start ← IO.monoMsNow
      let mut h := mkApp2 (mkConst ``Eq.refl [1]) nat (at' 0)
      for i in [0:n] do
        h ← mkEqTrans (mkApp (mkConst ``id [0]) (mkApp3 (mkConst ``Eq [1]) nat (at' 0) (at' i)) |> (mkApp · h)) (mkApp2 (mkConst ``id [0]) (mkApp3 (mkConst ``Eq [1]) nat (at' i) (at' (i + 1))) (.app s (mkRawNatLit i)))
      return (← IO.monoMsNow) - start
run_meta do
  _ ← chain 200
  let short := min (← chain 1000) (← chain 1000)
  let long := min (← chain 4000) (← chain 4000)
  -- (four times the steps: four times the time; the square would be sixteen. The 40 ms are for a busy machine.)
  IO.println (if long ≤ 9 * short + 40 then "it grows with the length" else s!"{short} ms, then {long} ms")
