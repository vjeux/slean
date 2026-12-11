import Lean
/-!
Runtime test of lean-abi's generated forwarders (`cargo xtask abi-gen --skeletons`): each
`SleanAbi` declaration is a Rust function (crates/lean-abi/src/selftest.rs) calling one forwarder of
a compiled Lean function, and must return what that function returns, exceptions included. It
covers `MetaM` and `CoreM` functions through the monad handles (owned and boxed results, `Option`
results, the exception path), and plain functions with borrowed parameters, scalar parameters and
scalar results.
-/
open Lean Meta

namespace SleanAbi
@[extern "l_SleanAbi_getLevel"] opaque getLevel : Expr → MetaM Level
@[extern "l_SleanAbi_isProp"] opaque isProp : Expr → MetaM Bool
@[extern "l_SleanAbi_isType"] opaque isType : Expr → MetaM Bool
@[extern "l_SleanAbi_typeFormerTypeLevel"] opaque typeFormerTypeLevel : Expr → MetaM (Option Level)
@[extern "l_SleanAbi_instantiateTypeLevelParams"]
opaque instantiateTypeLevelParams : ConstantVal → List Level → CoreM Expr
@[extern "l_SleanAbi_getMaxHeartbeats"] opaque getMaxHeartbeats : @& Options → Nat
@[extern "l_SleanAbi_typeFormerTypeLevelQuick"] opaque typeFormerTypeLevelQuick : @& Expr → Option Level
@[extern "l_SleanAbi_ofOptions"] opaque ofOptions : @& Options → OptionFlags
@[extern "l_SleanAbi_smartUnfolding"] opaque smartUnfolding : OptionFlags → Bool
@[extern "l_SleanAbi_isMaxHeartbeat"] opaque isMaxHeartbeat : Exception → Bool
@[extern "l_SleanAbi_invalidExtMsg"] opaque invalidExtMsg : Unit → String
@[extern "l_SleanAbi_defaultOptionFlags"] opaque defaultOptionFlags : Unit → OptionFlags
@[extern "l_SleanAbi_callsInferType"] opaque callsInferType : Expr → MetaM Expr
@[extern "l_SleanAbi_callsIsProp"] opaque callsIsProp : Expr → MetaM Bool
@[extern "l_SleanAbi_callsHeadBeta"] opaque callsHeadBeta : Expr → Expr
@[extern "l_SleanAbi_callsNatMkInstAdd"] opaque callsNatMkInstAdd : Unit → Expr
@[extern "l_SleanAbi_nativeHeadBeta"] opaque nativeHeadBeta : Expr → Expr
@[extern "l_SleanAbi_nativeIsProp"] opaque nativeIsProp : @& Expr → Bool
@[extern "l_SleanAbi_nativeInferType"] opaque nativeInferType : Expr → MetaM Expr
@[extern "l_SleanAbi_nativeHash"] opaque nativeHash : @& Expr → UInt64
@[extern "l_SleanAbi_nativeHashM"] opaque nativeHashM : Expr → MetaM UInt64
@[extern "l_SleanAbi_nativeHalf"] opaque nativeHalf : Float → Float
@[extern "l_SleanAbi_hookHeadBeta"] opaque hookHeadBeta : Expr → Expr
@[extern "l_SleanAbi_hookHeadBetaB"] opaque hookHeadBetaB : @& Expr → Expr
/-- A function value: one field, so represented as the closure itself. -/
structure NameFn where
  f : Name → Name
instance : Inhabited NameFn := ⟨⟨id⟩⟩
@[extern "l_SleanAbi_papNameAppend"] opaque papNameAppend : Name → NameFn
/-- The startup check of registrations (spec 016 FR23): closed terms over ported functions reach
the Rust definitions, and `init!` constants are the same object in both storages. -/
@[extern "l_SleanAbi_registrations"] opaque registrations : Unit → String
end SleanAbi

/-- `rust` and `lean` return the same value, or throw exceptions with the same message. -/
def same {α} [BEq α] [ToString α] (what : String) (rust lean : MetaM α) : MetaM Bool := do
  let run (x : MetaM α) : MetaM (Except String α) := do
    try return .ok (← x) catch e => return .error (← e.toMessageData.toString)
  match (← run rust), (← run lean) with
  | .ok a, .ok b =>
    if a == b then return true
    IO.println s!"{what}: {a} vs {b}"; return false
  | .error a, .error b =>
    if a == b then return true
    IO.println s!"{what}: exception {a} vs {b}"; return false
  | .ok a, .error b => IO.println s!"{what}: {a} vs exception {b}"; return false
  | .error a, .ok b => IO.println s!"{what}: exception {a} vs {b}"; return false

def check (what : String) (ok : Bool) : IO Bool := do
  unless ok do IO.println s!"{what}: differs"
  return ok

def exprs : List Expr := [
  mkConst ``Nat, mkSort .zero, mkSort .one, mkConst ``True, mkConst ``Nat.zero,
  mkApp (mkConst ``List [.zero]) (mkConst ``Nat), mkConst ``List [.zero],
  .forallE `x (mkConst ``Nat) (mkSort .zero) .default,
  .forallE `p (mkSort .zero) (.bvar 0) .default,
  -- A beta-redex, so that headBeta is told apart from the identity.
  .app (.lam `x (mkConst ``Nat) (.bvar 0) .default) (mkConst ``Nat.zero)]

def tests : MetaM Bool := do
  let mut ok := true
  for e in exprs do
    ok := (← same s!"getLevel {e}" (SleanAbi.getLevel e) (getLevel e)) && ok
    -- spec 016 FR9: calls through lean-calls' import! (lean-types handles).
    ok := (← same s!"lean-calls inferType {e}" (SleanAbi.callsInferType e) (inferType e)) && ok
    ok := (← same s!"lean-calls isProp {e}" (SleanAbi.callsIsProp e) (isProp e)) && ok
    ok := (← check s!"lean-calls headBeta {e}" (SleanAbi.callsHeadBeta e == e.headBeta)) && ok
    -- spec 016 FR13: export!'s native entries.
    ok := (← check s!"export! native headBeta {e}" (SleanAbi.nativeHeadBeta e == e.headBeta)) && ok
    ok := (← check s!"export! native isProp {e}" (SleanAbi.nativeIsProp e == e.isProp)) && ok
    ok := (← same s!"export! native inferType {e}" (SleanAbi.nativeInferType e) (inferType e)) && ok
    ok := (← check s!"export! native UInt64 result {e}" (SleanAbi.nativeHash e == e.hash)) && ok
    ok := (← check s!"export! native EIO UInt64 result {e}" ((← SleanAbi.nativeHashM e) == e.hash)) && ok
    ok := (← check s!"export! hook {e}" (SleanAbi.hookHeadBeta e == e.headBeta)) && ok
    -- A fresh object (not a persistent constant), so that an original consuming the borrowed
    -- argument frees what the caller still uses.
    let fresh := mkApp (.lam `y (mkConst ``Nat) (.bvar 0) .default) e
    ok := (← check s!"export! hook, borrowed entry over an owned original {e}" (SleanAbi.hookHeadBetaB fresh == fresh.headBeta && fresh == fresh)) && ok
    ok := (← same s!"isProp {e}" (SleanAbi.isProp e) (isProp e)) && ok
    ok := (← same s!"isType {e}" (SleanAbi.isType e) (isType e)) && ok
    ok := (← same s!"typeFormerTypeLevel {e}" (SleanAbi.typeFormerTypeLevel e)
      (typeFormerTypeLevel e)) && ok
    ok := (← check s!"typeFormerTypeLevelQuick {e}"
      (SleanAbi.typeFormerTypeLevelQuick e == typeFormerTypeLevelQuick e)) && ok
  let c := (← getConstInfo ``List.map).toConstantVal
  for us in [[Level.zero, Level.one], [Level.one, Level.zero], []] do
    ok := (← same s!"instantiateTypeLevelParams {us}" (SleanAbi.instantiateTypeLevelParams c us)
      (Core.instantiateTypeLevelParams c us)) && ok
  for opts in [{}, ({} : Options).set `maxHeartbeats (1234 : Nat),
      ({} : Options).setBool `smartUnfolding false] do
    ok := (← check s!"getMaxHeartbeats {opts}"
      (SleanAbi.getMaxHeartbeats opts == Core.getMaxHeartbeats opts)) && ok
    ok := (← check s!"ofOptions {opts}" (SleanAbi.ofOptions opts == OptionFlags.ofOptions opts)) && ok
    let f := OptionFlags.ofOptions opts
    ok := (← check s!"smartUnfolding {opts}" (SleanAbi.smartUnfolding f == f.smartUnfolding)) && ok
  for ex in [Exception.error .missing "x", Exception.internal ⟨0⟩] do
    ok := (← check "isMaxHeartbeat" (SleanAbi.isMaxHeartbeat ex == ex.isMaxHeartbeat)) && ok
  -- spec 016 FR7: constants' skeleton functions read their globals.
  ok := (← check "invalidExtMsg"
    (SleanAbi.invalidExtMsg () == "invalid environment extension has been accessed")) && ok
  ok := (← check "instInhabitedOptionFlags" (SleanAbi.defaultOptionFlags () == default)) && ok
  -- spec 016 FR7/FR9: a constant through lean-calls' global!.
  ok := (← check "lean-calls Nat.mkInstAdd" (SleanAbi.callsNatMkInstAdd () == Nat.mkInstAdd)) && ok
  -- spec 016 FR13: a constant defined in Rust (export!'s `global`, LCNF.Basic's port), read from
  -- outside its module.
  ok := (← check "export! global instInhabitedLitValue.default"
    (Lean.Compiler.LCNF.instInhabitedLitValue.default == .nat 0)) && ok
  ok := (← check "export! native Float argument and result" (SleanAbi.nativeHalf 3.0 == 1.5)) && ok
  ok := (← check "import! pap: a closure over a compiled function, applied by Lean"
    ((SleanAbi.papNameAppend `a).f `b.c == `a.b.c)) && ok
  let r := SleanAbi.registrations ()
  IO.println r
  ok := (← check "registrations reach the ports (spec 016 FR23)"
    (r.startsWith "registrations ok")) && ok
  return ok

def main : IO UInt32 := do
  initSearchPath (← findSysroot)
  let env ← importModules #[{ module := `Lean }] {}
  let (ok, _) ← (MetaM.run' tests).toIO { fileName := "<abi-selftest>", fileMap := default } { env }
  IO.println (if ok then "ok" else "FAILED")
  return if ok then 0 else 1
