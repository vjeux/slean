import Lean
open Lean Meta

/-! `checkExponent` logs a warning while a unification runs. A unification that fails takes it back
(`checkpointDefEq` restores the message log); one that succeeds keeps it, and so does one that stops
at a limit, which no `catch` sees. -/

opaque pair : Nat → Nat → Nat
opaque f : Nat → Nat

run_meta
  withLocalDeclsDND #[(`a, mkConst ``Nat), (`b, mkConst ``Nat)] fun xs => do
    let a := xs[0]!
    let lit (n : Nat) := mkNatLit n
    let big ← mkAppM ``HPow.hPow #[lit 2, lit 300]
    let big' ← mkAppM ``HPow.hPow #[lit 3, lit 400]
    let pair (x y : Expr) := mkApp2 (mkConst ``pair) x y
    let deep (x : Expr) := (List.range 3000).foldl (fun e _ => mkApp (mkConst ``f) e) x
    let ask (what : String) (mk : Expr → Expr × Expr) : MetaM Unit := do
      let saved := (← getThe Core.State).messages
      modifyThe Core.State fun s => { s with messages := {} }
      let (x, y) := mk (← mkFreshExprMVar (mkConst ``Nat))
      let r ← tryCatchRuntimeEx (return toString (← isDefEq x y)) fun _ => return "stopped"
      let ms ← (← getThe Core.State).messages.toList.mapM fun m => return (← m.data.toString).take 12
      modifyThe Core.State fun s => { s with messages := saved }
      logInfo m!"{what}: {r} {ms}"
    ask "fails" fun _ => (mkNatAdd a big, mkNatAdd a (lit 3))
    ask "succeeds" fun m => (mkNatAdd a big, mkNatAdd m big)
    ask "fails in its second argument" fun m => (pair (mkNatAdd a big) a, pair (mkNatAdd m big) xs[1]!)
    ask "two exponents" fun m => (pair (mkNatAdd a big) (mkNatAdd a big'), pair (mkNatAdd m big) (mkNatAdd m big'))
    ask "stops" fun m => (pair (mkNatAdd a big) (deep a), pair (mkNatAdd m big) (deep xs[1]!))
