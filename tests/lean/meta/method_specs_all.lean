import Lean
-- spec 001 FR2 and FR3 (same declarations, byte-identical .olean files): the theorems
-- `@[method_specs]` adds carry `all := [name]`, TheoremVal's default (Lean/Declaration.lean:135),
-- as Lean's MethodSpecs.rewriteThm does (Lean/Meta/MethodSpecs.lean:162). The port left `all`
-- empty, so the .olean files of every module deriving `LawfulBEq` differed from Lean's
-- (corpus: ethereum/EthLib).
inductive ByteShape where
  | asVector (length : Nat)
  | asList (limit : Nat)
  deriving BEq, ReflBEq, LawfulBEq

open Lean in
#eval show CoreM Unit from do
  let env ← getEnv
  let mut lines := #[]
  for (n, ci) in env.constants.map₂.toList do
    if (`instBEqByteShape).isPrefixOf n then
      if let .thmInfo v := ci then
        lines := lines.push s!"{n}: all = {v.all}"
  for s in lines.qsort (· < ·) do
    IO.println s
