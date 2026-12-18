import Lean

/-!
spec 036 FR5: constants of Lean v4.37.0 that each module's initializer reads, which slean computes
in Rust: the version constants of `Init.Meta.Defs`, `Json.Parser.maxDepth`, `Name.hasNum` (in
`Init.Meta.Defs` since v4.37), `instMonadMacroAdapterCoreM` and `CollectMVars.State.empty`. The
output is compared with stock Lean's.
-/

open Lean

/-! ## Versions -/

#eval (version.major, version.minor, version.patch, version.isRelease, version.specialDesc)
#eval (versionStringCore, versionString, githash, toolchain, origin)
#eval (idBeginEscape, idEndEscape)

/-! ## `Json.Parser.maxDepth` -/

#eval Json.Parser.maxDepth

/-- `Json.parse` on `n` nested arrays: whether it parses. -/
def nested (n : Nat) : Bool :=
  (Json.parse (String.ofList (List.replicate n '[') ++ String.ofList (List.replicate n ']'))).isOk

#eval (nested 1, nested 9999, nested Json.Parser.maxDepth, nested (Json.Parser.maxDepth + 1))

/-! ## `Name.hasNum` -/

#eval [Name.anonymous, `a, `a.b.c, .mkNum `a 1, .mkStr (.mkNum `a 1) "b", .mkNum .anonymous 0,
  `a.«1»].map (·.hasNum)

/-! ## `MonadMacroAdapter CoreM` -/

#eval show CoreM (Nat × Nat) from do
  let n ← Elab.MonadMacroAdapter.getNextMacroScope
  Elab.MonadMacroAdapter.setNextMacroScope (n + 5)
  let m ← Elab.MonadMacroAdapter.getNextMacroScope
  Elab.MonadMacroAdapter.setNextMacroScope n
  let k ← Elab.MonadMacroAdapter.getNextMacroScope
  return (m - n, k - n)

/-! ## `CollectMVars.State.empty` -/

#eval (CollectMVars.State.empty.result.size, ({} : CollectMVars.State).result.size,
  (default : CollectMVars.State).result.size)
#eval show MetaM (Nat × Nat) from do
  let m ← Meta.mkFreshExprMVar (mkConst ``Nat)
  let e := mkApp2 (mkConst ``Nat.add) m m
  let s := e.collectMVars CollectMVars.State.empty
  let s := e.collectMVars s
  return (s.result.size, (e.collectMVars {}).result.size)
