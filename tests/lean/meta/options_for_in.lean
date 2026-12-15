import Lean
open Lean

/-!
spec 004 FR3: `Options.instForInProdNameDataValueOfMonad` (Lean/Data/Options.lean, as the
compiled code builds it) and `Options.empty` are ported. This prints slean's results, compared
with Lean's.
-/

#eval show IO Unit from do
  let o : Options := ({} : Options).setBool `pp.all true |>.set `maxRecDepth (7 : Nat) |>.set `s "x"
  for (k, v) in o do IO.println s!"{k} := {v}"
  for (k, _) in o do
    if k == `pp.all then break
    IO.println s!"before pp.all: {k}"
  let mut n := 0
  for _ in (Options.empty) do n := n + 1
  IO.println s!"empty: {n}"

-- `Options.instToString`
#eval show IO Unit from do
  let o : Options := ({} : Options).setBool `pp.all true |>.set `maxRecDepth (7 : Nat) |>.set `s "x" |>.set `n `a.b
  IO.println (toString o)
  IO.println (toString ({} : Options))
