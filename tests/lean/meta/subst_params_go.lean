import Lean
open Lean

/-! Level.substParams' worker (reached through the compiled instantiateLevelParams family)
against Lean: parameters substituted inside succ/max/imax, untouched parameter-free levels, and
an unmapped parameter kept. -/

#eval do
  let u := mkLevelParam `u
  let v := mkLevelParam `v
  let w := mkLevelParam `w
  let e := mkApp2 (mkConst ``Prod [mkLevelMax u (mkLevelSucc v), mkLevelIMax w u])
    (mkSort (mkLevelSucc (mkLevelMax u v))) (mkSort Level.one)
  let e1 := e.instantiateLevelParamsArray #[`u, `v] #[Level.one, mkLevelSucc Level.zero]
  IO.println s!"{e1}"
  let e2 := e.instantiateLevelParams [`w] [mkLevelParam `x]
  IO.println s!"{e2}"
  IO.println s!"{(mkLevelMax u v).substParams (fun n => if n == `u then some Level.zero else none)}"
  IO.println s!"{(mkLevelIMax u (mkLevelSucc v)).instantiateParams [`u, `v] [Level.one, Level.zero]}"
