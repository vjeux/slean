import Lean
open Lean Meta

/-! Entries that only compiled call-site specializations in other modules reach (the oracle's
forwards with no Rust code, all-Rust finish line), called through `evalConst`:
`Lean.Meta.Sym.Arith.MonadCanon.synthInstance` (monad-generic, at MetaM with its dictionaries),
`checkInst` (private, `Lean.Meta.Sym.Arith.Functions`) and `ctorType?` (private,
`Lean.Elab.SetOption`). -/

-- spec 002 FR3: each entry keeps its compiled ABI, so a compiled caller reaches the Rust port.

def getFn (α : Type) (name : Name) : MetaM α := do
  match unsafe (← getEnv).evalConst α (← getOptions) name with
  | .ok f => pure f
  | .error e => throwError e

instance : Lean.Meta.Sym.Arith.MonadCanon MetaM where
  canonExpr e := pure e
  synthInstance? e := Meta.synthInstance? e

def mon : NonScalar := unsafe unsafeCast (inferInstance : Monad MetaM)
def err : NonScalar := unsafe unsafeCast (inferInstance : MonadError MetaM)
def canon : NonScalar := unsafe unsafeCast (inferInstance : Lean.Meta.Sym.Arith.MonadCanon MetaM)

def privName (mod : Name) (n : Name) : Name :=
  Name.mkNum (`_private ++ mod) 0 ++ n

#eval show MetaM Unit from do
  let synth ← getFn (Unit → NonScalar → NonScalar → NonScalar → Expr → MetaM Expr)
    ``Lean.Meta.Sym.Arith.MonadCanon.synthInstance
  let inst ← synth () mon err canon (mkApp (mkConst ``Inhabited [1]) (mkConst ``Nat))
  IO.println s!"found: {← ppExpr inst}"
  try
    discard <| synth () mon err canon (mkApp (mkConst ``Inhabited [1]) (mkConst ``Empty))
    IO.println "no error"
  catch e =>
    IO.println s!"error: {← e.toMessageData.toString}"

#eval show MetaM Unit from do
  let checkInst ← getFn (Name → Expr → Expr → MetaM Unit)
    (privName `Lean.Meta.Sym.Arith.Functions `Lean.Meta.Sym.Arith.checkInst)
  let addNat := mkApp2 (mkConst ``instHAdd [0]) (mkConst ``Nat) (mkConst ``instAddNat)
  checkInst ``HAdd.hAdd addNat addNat
  IO.println "same instance: ok"
  let mulNat := mkApp2 (mkConst ``instHMul [0]) (mkConst ``Nat) (mkConst ``instMulNat)
  try
    checkInst ``HAdd.hAdd addNat mulNat
    IO.println "no error"
  catch e =>
    IO.println s!"error: {← e.toMessageData.toString}"

#eval show MetaM Unit from do
  let ctorType? ← getFn (DataValue → Option Expr) (privName `Lean.Elab.SetOption `Lean.Elab.ctorType?)
  for v in [DataValue.ofString "a", .ofNat 3, .ofBool true, .ofInt (-2), .ofName `x,
      .ofSyntax .missing] do
    match ctorType? v with
    | some t => IO.println s!"{v}: {← ppExpr t}"
    | none => IO.println s!"{v}: none"
