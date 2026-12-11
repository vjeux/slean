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
