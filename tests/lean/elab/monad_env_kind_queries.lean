import Lean
/-!
Spec 001 FR1: `isInductiveCore?`, `isDefn?`, `isCtor?` and `isRec?` (src/Lean/MonadEnv.lean) on
ordinary constants, and on constants added through `addConstAsync` whose exported info is an
axiom (`AddConstAsyncResult.commitConst` checks an exported info's signature, not its kind): outside
the module system the private info answers. In a module, where the exported view answers, kind and
info disagree and each function reaches Lean's `unreachable!` panic (message, then `none`); that
case is left out because Lean's panic prints a machine-specific backtrace after its message.
-/
open Lean

/-- An environment whose exported view of `n` has kind `kind` and an axiom's info. -/
def mismatched (n : Name) (kind : ConstantKind) (info : ConstantInfo) : CoreM Environment := do
  let res ← (← getEnv).addConstAsync n kind
  let ax : ConstantInfo := .axiomInfo
    { name := n, levelParams := [], type := info.type, isUnsafe := false }
  res.commitConst res.asyncEnv (info? := some info) (exportedInfo? := some ax)
  return res.mainEnv.setExporting true

def nat : Expr := mkConst ``Nat

#eval show CoreM Unit from do
  let n := `Test.ind
  let env ← mismatched n .induct (.inductInfo
    { name := n, levelParams := [], type := nat, numParams := 0, numIndices := 0, all := [n],
      ctors := [], numNested := 0, isRec := false, isUnsafe := false, isReflexive := false })
  IO.println s!"isInductiveCore?: {(isInductiveCore? env n).isSome}"

#eval show CoreM Unit from do
  let n := `Test.defn
  let env ← mismatched n .defn (.defnInfo
    { name := n, levelParams := [], type := nat, value := mkNatLit 0, hints := .opaque,
      safety := .safe })
  withEnv env do IO.println s!"isDefn?: {(← isDefn? n).isSome}"

#eval show CoreM Unit from do
  let n := `Test.ctor
  let env ← mismatched n .ctor (.ctorInfo
    { name := n, levelParams := [], type := nat, induct := ``Nat, cidx := 0, numParams := 0,
      numFields := 0, isUnsafe := false })
  withEnv env do IO.println s!"isCtor?: {(← isCtor? n).isSome}"

#eval show CoreM Unit from do
  let n := `Test.rec
  let env ← mismatched n .recursor (.recInfo
    { name := n, levelParams := [], type := nat, all := [n], numParams := 0, numIndices := 0,
      numMotives := 1, numMinors := 0, rules := [], k := false, isUnsafe := false })
  withEnv env do IO.println s!"isRec?: {(← isRec? n).isSome}"

#eval show CoreM Unit from do
  let env ← getEnv
  IO.println s!"{(isInductiveCore? env ``Nat).map (·.ctors)} {(isInductiveCore? env ``Nat.add).isSome}"
  IO.println s!"{(← isDefn? ``Nat.add).map (·.levelParams)} {(← isDefn? ``Nat).isSome}"
  IO.println s!"{(← isCtor? ``Nat.succ).map (·.cidx)} {(← isCtor? ``Nat.add).isSome}"
  IO.println s!"{(← isRec? ``Nat.rec).map (·.numMinors)} {(← isRec? ``Nat.succ).isSome}"
