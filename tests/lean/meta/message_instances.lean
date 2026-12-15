import Lean
open Lean Meta

/-!
spec 002 FR16, spec 004 FR3: Lean/Message.lean's coercions and `ToMessageData` instances are closed
terms built in Rust (closures of the functions or lambdas they wrap), and its lazy messages
(`ofExpr`, `ofLevel`, `ofConstName`, `ofSyntax`, `lazy`) are closures of the compiled code's
lambdas. These messages print slean's rendering, compared with Lean's.
-/

#eval show MetaM Unit from do
  let e := mkConst ``Nat.zero
  logInfo m!"name {`a.b}, string {"s"}, format {Std.Format.text "f"}, expr {e}, level {Level.zero}"
  logInfo m!"option {(some e : Option Expr)}, none {(none : Option Expr)}"
  logInfo (MessageData.ofName `x ++ MessageData.nil ++ "tail" ++ (e : MessageData))
  logInfo ((([e, e] : List Expr) : MessageData) ++ ((#[e, e] : Array Expr) : MessageData))
  logInfo (((some e : Option Expr) : MessageData) ++ ((none : Option Expr) : MessageData))
  logInfo (MessageData.ofConstName ``Nat.add ++ " " ++ MessageData.ofConstName ``Nat.add true)
  logInfo (MessageData.ofLevel (Level.succ Level.zero))
  logInfo (MessageData.ofSyntax (mkIdent `foo))
  let mvar ← mkFreshExprMVar (mkConst ``Nat)
  logInfo m!"goal {mvar.mvarId!}"
  logInfo (MessageData.lazy (fun _ => pure "lazy") (fun _ => false) (fun _ => pure "missing"))

-- The parametric instances (`List`, `Array`, `Option`, `Prod`, `OfToFormat`, `TSyntax`).
#eval show MetaM Unit from do
  logInfo m!"{[1, 2, 3]} {#[`a, `b]} {(some 3 : Option Nat)} {(none : Option Nat)}"
  logInfo m!"{((1 : Nat), `x)} {([] : List Nat)} {(#[] : Array Name)} {(some (some 2) : Option (Option Nat))}"
  let stx : TSyntax `term ← `(1 + 2)
  logInfo m!"{stx} {[stx, stx]}"

-- `MessageData.ofUserName`: a hover on the local with that user name, else `ofName`.
#eval show MetaM Unit from do
  withLocalDeclD `x (mkConst ``Nat) fun _ => do
    logInfo m!"{← MessageData.ofUserName `x} {← MessageData.ofUserName `y}"
    logInfo m!"{← MessageData.ofUserName `«a b»}"

-- `MessageLog.forM` and `instAddMessageContextOfMonadLift`.
#eval show IO Unit from do
  let mk (s : String) : Message := { fileName := "f", pos := ⟨1, 0⟩, data := s }
  let log : MessageLog := ({} : MessageLog).add (mk "one") |>.add (mk "two") |>.add (mk "three")
  log.forM fun m => do IO.println (← m.data.toString)

#eval show MetaM Unit from do
  let m : ReaderT Nat MetaM MessageData := addMessageContext m!"lifted"
  IO.println (← (← m.run 0).toString)

-- `Message.toJson`.
#eval show IO Unit from do
  let m : Message := { fileName := "f.lean", pos := ⟨1, 2⟩, endPos := some ⟨3, 4⟩, severity := .warning,
                       caption := "cap", data := .tagged `my.kind m!"hello" }
  IO.println (← m.toJson).compress
  let m2 : Message := { fileName := "g.lean", pos := ⟨5, 0⟩, data := "plain" }
  IO.println (← m2.toJson).compress

-- closed terms: `MessageLog.empty`, `instTypeNameMessageData`, `instToStringMessageSeverity`
#eval show IO Unit from do
  IO.println (MessageLog.empty.toList.length, MessageLog.empty.hasErrors, MessageLog.empty.hasUnreported)
  IO.println (TypeName.typeName MessageData)
  IO.println (toString MessageSeverity.warning ++ " " ++ toString MessageSeverity.error ++ " " ++ toString MessageSeverity.information)

-- `instToMessageDataSubarray`
#eval show MetaM Unit from do
  IO.println (← (toMessageData (#[1, 2, 3, 4].toSubarray 1 3)).toString)
  IO.println (← (toMessageData (#[1, 2, 3, 4].toSubarray 2 2)).toString)
  IO.println (← (toMessageData ((#[] : Array Nat).toSubarray)).toString)
