module
public meta import Lean
import all Lean.Meta.ArgsPacker
import all Lean.Meta.Closure
import all Lean.Elab.App
import all Lean.Elab.Syntax
import all Lean.MetavarContext
import all Std.Sync.Channel
/-!
spec 002 FR36: `assert!`, `unreachable!` and `panic!` as an action of `MetaM`, of the elaborator, and of a monad with a state of its own over them,
which goes on with the default of the value; and of an array's place past its end. Each function here gets what Lean's own code never gives it.
-/
open Lean Meta Elab
meta section

/-- `x`, its error said, with the panics before it. -/
def say (what : String) (x : MetaM String) : MetaM Unit := do
  let r ← try x catch e => pure s!"error: {repr (← e.toMessageData.toString)}"
  IO.println s!"{what}: {r}"
def nat (n : Nat) : Expr := mkRawNatLit n
def natType := mkConst ``Nat
def pi (n : Nat) (b : Expr := natType) : Expr := n.repeat (fun t => .forallE `x natType t .default) b

/-! `MVarId.rewrite` by an equation whose right side has a hint for a binder's name that isn't there -/
axiom F : (Nat → Nat → Nat) → Nat
run_meta do
  let hint (v b : Expr) : Expr := mkApp6 (mkConst ``binderNameHint [1, 1, 1]) natType natType natType v b (nat 7)
  let lam (n : Name) (e : Expr) : Expr := .lam n natType e .default
  let shape (e : Expr) : String := if e.isApp && e.appArg!.isLambda && e.appArg!.bindingBody!.isLambda then toString (e.appArg!.bindingName!.eraseMacroScopes, e.appArg!.bindingBody!.bindingName!.eraseMacroScopes, e.appArg!.bindingBody!.bindingBody!) else toString e
  for (s, body) in [("a lambda", lam `q (nat 0)), ("a constant", nat 1)] do
    for i in [0, 1, 2, 5] do for deep in [true, false] do
      let e := if deep then mkApp (mkConst ``F) (lam `a (lam `b (hint (.bvar i) body))) else hint (.bvar i) body
      say s!"rewrite {s} {i} {deep}" (do
        let g ← mkFreshExprMVar (mkConst ``True)
        let lhs := mkApp (mkConst ``Nat.succ) (nat 0)
        let r ← g.mvarId!.rewrite (mkApp3 (mkConst ``Eq [1]) natType lhs (nat 3)) (.lam `h (mkApp3 (mkConst ``Eq [1]) natType lhs e) (.bvar 0) .default |> fun h => .app h (mkConst `proof))
        return shape (r.eNew.getArg! 1))

/-! `mkAuxDefinitionFor` and `mkAuxTheorem` of a term with a variable that isn't in the local context, and of one whose variable has a value -/
run_meta do
  withLocalDeclD `y natType fun y => withLetDecl `z natType y fun z => do
    for (what, e) in [("a variable", y), ("a let", z), ("no variable", nat 3), ("a variable from nowhere", mkFVar ⟨`nowhere⟩), ("a loose one", .bvar 0)] do
      for delta in [false, true] do
        say s!"mkAuxDefinitionFor {what} {delta}" (return s!"{← withoutModifyingEnv (mkAuxDefinitionFor `aux e delta)}")
        say s!"mkAuxTheorem {what} {delta}" (return s!"{(← withoutModifyingEnv (mkAuxTheorem (mkConst ``True) (mkApp2 (mkConst ``True.intro) (mkConst ``True) e) delta)).getAppNumArgs}")

/-! Local contexts whose auxiliary declaration has no full name -/
run_meta do
  let d : LocalDecl := .cdecl 0 ⟨`aux⟩ `aux natType .default .auxDecl
  let lctx : LocalContext := (({} : LocalContext).addDecl d).mkLocalDecl ⟨`h⟩ `h (mkConst ``True)
  say "instantiateLCtxMVars" (return s!"{(← instantiateLCtxMVars lctx).getFVarIds.map (·.name)}")
  let g ← mkFreshExprMVarAt lctx #[] (mkConst ``True) .syntheticOpaque
  say "instantiateMVarDeclMVars" (do instantiateMVarDeclMVars g.mvarId!; return s!"{(← g.mvarId!.getDecl).lctx.getFVarIds.map (·.name)}")

/-! `ElabElim.finalize` with an argument that nothing has taken -/
run_meta do
  let term (x : TermElabM Expr) : MetaM String := return s!"{← x.run'}"
  for args in [[], [Term.Arg.expr (nat 0)]] do
    say s!"finalize {args.length}" (term do
      let motive ← mkFreshExprMVar (← mkArrow natType (mkSort 1))
      let fType ← mkArrow natType (mkApp motive (nat 0))
      let info : Term.ElabElimInfo := { elimExpr := mkConst ``Nat.zero, elimType := fType, motivePos := 0 }
      Term.ElabElim.finalize { elimInfo := info, expectedType := (← mkArrow natType natType) } |>.run' { f := mkConst ``Nat.succ, fType, namedArgs := [], args, motive? := some motive })

/-! `ArgsPacker.curryProj`, which packs its variables -/
run_meta do
  let sigma (b : Expr) := mkApp2 (mkConst ``PSigma [1, 1]) natType b
  let sum := mkApp2 (mkConst ``PSum [1, 1]) natType natType
  for names in [#[], #[#[]], #[#[`a]], #[#[`a, `b]], #[#[`a], #[`b]], #[#[`a], #[`b], #[`c]]] do
    for (what, dom) in [("Nat", natType), ("a pair", sigma (.lam `x natType natType .default)), ("no pair", sigma (mkConst `f)), ("a sum", sum), ("a function", pi 1)] do
      for i in [0, 1, 3] do
        say s!"curryProj {names} {what} {i}" (withLocalDeclD `e (.forallE `x dom natType .default) fun e => return s!"{(← ArgsPacker.curryProj { varNamess := names } e i).replaceFVar e (mkConst `e)}")
  say "curryProj of no function" (return s!"{← ArgsPacker.curryProj { varNamess := #[#[`a]] } (nat 3) 0}")

/-! `syntax`: a parser's stack size of any size -/
#eval show TermElabM Unit from do
  for n in [0, 1, 2, 2 ^ 64, 2 ^ 64 + 1] do
    let r := Term.ensureUnaryOutput (mkIdent `p, n)
    IO.println s!"ensureUnaryOutput {n}: {r.raw.getKind}"

/-! A channel that its hidden constructor makes a closed one of -/
run_meta do
  let ch : Std.CloseableChannel Nat ← Std.CloseableChannel.new
  discard <| (ch.close : EIO _ Unit).toBaseIO
  let c : Std.Channel Nat := ⟨ch⟩
  IO.println s!"send: {repr (← IO.wait (← c.send 5))}"
  IO.println s!"recv: {← IO.wait (← c.recv)}"
end
