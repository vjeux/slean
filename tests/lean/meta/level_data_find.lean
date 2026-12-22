import Lean
open Lean Meta

/-! `Level.data`'s computed-field accessor (`_override`, zero included) and Level.find?'s
`visit`, against Lean: the data of each constructor (hash, depth, flags), and find?/any in
pre-order over max/imax/succ levels with and without a match. -/

#eval show MetaM Unit from do
  -- Fixed level mvar name (spec 001 DEC-9: ambient `ngen` counter is free).
  let m := mkLevelMVar ⟨`testMVar⟩
  let ls := [Level.zero, Level.one, mkLevelParam `u, m, mkLevelMax (mkLevelParam `u) m,
    mkLevelIMax Level.zero (mkLevelSucc (mkLevelParam `v))]
  for l in ls do
    IO.println s!"{l.data.hash} {l.data.depth} {l.data.hasMVar} {l.data.hasParam} {l.depth}"
  let l := mkLevelMax (mkLevelSucc (mkLevelParam `a)) (mkLevelIMax (mkLevelParam `b) m)
  IO.println (l.find? (·.isParam))
  IO.println (l.find? (·.isMVar) |>.isSome)
  IO.println (l.find? (fun u => u == mkLevelParam `b))
  IO.println (l.find? (fun _ => false))
  IO.println (l.any (·.isZero))
  IO.println (l.any (·.isSucc))
