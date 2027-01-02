import Lean
open Lean Elab Command Term Meta Tactic Linter

/-! What the files of `cargo xtask edit-plans` import: commands that read whatever the commands above them left. -/

axiom cheat (p : Prop) : p

initialize kitExt : SimplePersistentEnvExtension Name (List Name) ←
  registerSimplePersistentEnvExtension { addEntryFn := fun l n => n :: l, addImportedFn := fun _ => [] }
initialize registerBuiltinAttribute {
  name := `kit, descr := "kept in a list", add := fun n _ _ => modifyEnv (kitExt.addEntry · n) }

class Which (α : Type) where which : String
instance : Which Nat := ⟨"Nat"⟩
instance : Which Bool := ⟨"Bool"⟩
instance : Which String := ⟨"String"⟩

register_option linter.kit : Bool := { defValue := true, descr := "says what a declaration is" }
def kitLinter : Linter where
  name := `kitLinter
  run := fun stx => do
    if stx.getKind == ``Lean.Parser.Command.declaration && getLinterValue linter.kit (← getLinterOptions) then
      for x in stx.topDown do
        if x.isIdent && x.getId.toString.endsWith "7" then
          logInfoAt x m!"{x.getId} ends with 7, in namespace {← getCurrNamespace}"
initialize addLinter kitLinter

elab "nap " n:num : command => do IO.sleep (UInt32.ofNat n.getNat)
elab "nap " n:num : tactic => do IO.sleep (UInt32.ofNat n.getNat)

/-! Of a declaration: its type, its value, where it stands, a message at that place. -/
elab "says " n:ident : command => do logInfo m!"{n.getId} is {(← getConstInfo n.getId).type}"
elab "valueof " n:ident : command => do
  match (← getConstInfo n.getId).value? (allowOpaque := true) with
  | some v => logInfo m!"{n.getId} := {v}"
  | none => logInfo m!"{n.getId} has no value"
elab "where " n:ident : command => do
  match ← liftCoreM (findDeclarationRanges? n.getId) with
  | some d => logInfo m!"{n.getId} is at {d.range.pos.line}:{d.range.pos.column}"
  | none => logInfo m!"{n.getId} is nowhere"
elab "above " n:ident : command => do
  match ← liftCoreM (findDeclarationRanges? n.getId) with
  | some d =>
    let start := (← getFileMap).ofPosition d.range.pos
    let place := .original "".toRawSubstring start "".toRawSubstring ⟨start.byteIdx + 3⟩
    logInfoAt (Syntax.atom place "x") m!"said from below of {n.getId}"
  | none => logInfo m!"{n.getId} is nowhere"

/-! The same as a proof's first step, which Lean keeps where only the end is edited, and as its statement. -/
elab "tells " n:ident : tactic => do
  match (← getConstInfo n.getId).value? (allowOpaque := true) with
  | some v => logInfo m!"{n.getId} := {v}"
  | none => logInfo m!"{n.getId} has no value"
elab "weighs " n:ident : term => do
  let some v := (← getConstInfo n.getId).value? (allowOpaque := true) | return mkConst ``True
  let size := mkNatLit (toString (← ppExpr v)).length
  mkEq size size

/-! Of all that the file has so far. -/
elab "names" : command => do
  let all := (← getEnv).constants.map₂.toList.map fun (n, _) => toString n
  logInfo m!"{all.mergeSort (· ≤ ·)}"
elab "kits" : command => do logInfo m!"{kitExt.getState (← getEnv)}"
elab "simps" : command => do
  let all := (← liftCoreM getSimpTheorems).lemmaNames.toList.map (toString ·.key)
  logInfo m!"{(all.filter (·.startsWith "c")).mergeSort (· ≤ ·)}"
elab "scope" : command => do
  let s ← getScope
  logInfo m!"{s.currNamespace} {s.openDecls} {s.varDecls.size} {s.levelNames} {s.opts}"
elab "textlen" : command => do
  let map ← getFileMap
  logInfo m!"{map.source.length} characters, {map.positions.size} lines"
elab "told" : term => do return mkStrLit s!"{(← getLCtx).decls.toList.length} {← getDeclName?}"

/-! Declarations that a command makes by itself: a number, and a type whose instance it asks for at once. -/
elab "made " n:ident v:num : command => liftCoreM <| addAndCompile (.defnDecl {
  name := n.getId, levelParams := [], type := mkConst ``Nat, value := mkNatLit v.getNat, hints := .abbrev, safety := .safe })
elab "typ " n:ident t:ident : command => do
  elabCommand (← `(abbrev $n : Type := $t))
  let w ← liftTermElabM do Meta.synthInstance (← Meta.mkAppM ``Which #[mkConst (← resolveGlobalConstNoOverload n)])
  logInfo m!"{n.getId} has {w}"

/-! Values of each kind that an object has, kept in an extension. -/
inductive Value where
  | number (n : Nat) | int (i : Int) | text (s : String) | bytes (b : ByteArray) | floats (f : FloatArray) | array (a : Array Nat)
  | word (w : UInt64) | char (c : Char) | float (f : Float)
  deriving Inhabited
initialize valueExt : SimplePersistentEnvExtension Value (Array Value) ←
  registerSimplePersistentEnvExtension { addEntryFn := .push, addImportedFn := fun _ => #[] }
/-- `x.markLinear`, or `x` where Lean has no such function. -/
elab "marked% " f:ident x:term : term => do
  match (← getEnv).contains f.getId with
  | true => elabTerm (← `($f $x)) none
  | false => elabTerm x none
def values : Array Value := #[
  .number (2 ^ 80), .int (-7), .text (String.ofList (List.replicate 5000 'é')), .bytes (ByteArray.mk (Array.replicate 4000000 7)),
  .bytes (marked% ByteArray.markLinear (ByteArray.mk (Array.replicate 4000000 7))),
  .floats (marked% FloatArray.markLinear (FloatArray.mk (Array.replicate 400000 0.5))),
  .array (marked% Array.markLinear (Array.range 400000)), .word (2 ^ 63), .char 'é', .float (0.0 / 0.0)]
elab "keeps " n:num : command => modifyEnv (valueExt.addEntry · values[n.getNat]!)
elab "kept" : command => do
  let said := (valueExt.getState (← getEnv)).map fun
    | .number n => s!"number {n}" | .int i => s!"int {i}" | .text s => s!"text {s.length}" | .bytes b => s!"bytes {b.size} {b[0]!}"
    | .floats f => s!"floats {f.size} {f[0]!}" | .array a => s!"array {a.size}" | .word w => s!"word {w}" | .char c => s!"char {c}"
    | .float f => s!"float {f}"
  logInfo m!"{said}"
