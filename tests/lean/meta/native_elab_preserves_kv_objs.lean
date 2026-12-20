import Lean

/-!
spec 027 FR20: `run_arena_term` MUST return `chk.ctx.kv_objs` to `dec` via `give_back_fvars` even
when `chk.ctx.fvar_objs` is empty (closed term elaboration). Dropping `kv_objs` left `dec.kv_slots`
pointing to out-of-bounds `_sleanKV` slots for subsequent `isDefEq` calls on the same thread,
causing `encode_mdata` to fail with `"a type/value the encoding cannot express"` and return `false`.
-/

open Lean Meta Elab Term

def runTest : IO Unit := do
  let env ← importModules #[{ module := `Init }] {}
  let coreCtx : Core.Context := { fileName := "t", fileMap := default }
  let coreSt : Core.State := { env }
  let ((ok1, ok2), _) ← (show TermElabM (Bool × Bool) from do
    let kv : KVMap := ({} : KVMap).setBool `testMData true
    let mdNat := Expr.mdata kv (Expr.const ``Nat [])
    let listMdNat := mkApp (Expr.const ``List [Level.zero]) mdNat
    let listNat := mkApp (Expr.const ``List [Level.zero]) (Expr.const ``Nat [])
    let _ ← isDefEq listMdNat listNat
    let .ok stx := Parser.runParserCategory env `term
      "Nat.add (Nat.add Nat.zero Nat.zero) (Nat.add Nat.zero Nat.zero)" | throwError "parse"
    let _ ← elabTerm stx (some mdNat)
    let m1 ← mkFreshExprMVar (some (.forallE `x (.sort Level.one) (.sort Level.one) .default))
    let ok1 ← withLocalDecl `x .default (.sort Level.one) fun x =>
      isDefEq (mkApp m1 x) (mkApp (Expr.const ``List [Level.zero]) (Expr.mdata kv x))
    let m2 ← mkFreshExprMVar (some (.forallE `x (.sort Level.one) (.sort Level.one) .default))
    let ok2 ← withLocalDecl `x .default (.sort Level.one) fun x =>
      isDefEq (mkApp m2 x) (mkApp (Expr.const ``List [Level.zero]) (Expr.mdata kv x))
    return (ok1, ok2)
  ).run' |>.run' |>.toIO coreCtx coreSt
  IO.println s!"ok1 = {ok1}, ok2 = {ok2}"

#eval runTest
