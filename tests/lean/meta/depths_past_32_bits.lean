import Lean
/-!
spec 027 FR49: `maxRecDepth` and `currRecDepth` are natural numbers, and a program may set them to any. `withIncRecDepth` stops
where they are equal, whatever their size, in each monad that recurses. slean cut them to 64 bits in four of twelve copies of it,
so that two depths past 2^63 were one, and `Meta`'s engine to 32.
-/
open Lean Meta Elab Term Tactic
open Lean (mkConst)

namespace DepthsPast32

def depths : List Nat :=
  [0, 1, 2 ^ 31 - 1, 2 ^ 31, 2 ^ 32 - 1, 2 ^ 32, 2 ^ 32 + 1, 2 ^ 63 - 1, 2 ^ 63, 2 ^ 64 - 1, 2 ^ 64, 2 ^ 64 + 1, 2 ^ 70]

/-- Whether `x` ends (`y`) or stops at the limit (`m`), begun `d` deep under the limits `d`, `d + 1`, `d + 1000` and, five
levels further down, `d`: one that the depth is past already stops nothing. -/
def ends (x : TermElabM Unit) : TermElabM String := do
  let mut line := ""
  for d in depths do
    for (depth, limit) in [(d, d), (d, d + 1), (d, d + 1000), (d + 5, d)] do
      let saved ← saveState
      let r ← tryCatchRuntimeEx
        (withTheReader Core.Context (fun c => { c with currRecDepth := depth, maxRecDepth := limit }) do x; return "y")
        fun e => return if (← e.toMessageData.toString).startsWith "maximum recursion" then "m" else "?"
      saved.restore
      line := line ++ r
    line := line ++ " "
  return line

def twice (e : Expr) : Expr := mkApp2 (Lean.mkConst ``id [1]) (Lean.mkConst ``Nat) (mkApp2 (Lean.mkConst ``Nat.add) e e)

@[noinline] def add (a b : Nat) : Nat := a + b

run_elab do
  let nat := Lean.mkConst ``Nat
  let e := twice (mkRawNatLit 2)
  IO.println s!"whnf    {← ends do discard <| whnf e}"
  IO.println s!"infer   {← ends do discard <| inferType (twice e)}"
  IO.println s!"defeq   {← ends do discard <| isDefEq e (mkRawNatLit 4)}"
  IO.println s!"reduce  {← ends do discard <| reduce e}"
  IO.println s!"trans   {← ends do discard <| Meta.transform e}"
  IO.println s!"zeta    {← ends do discard <| zetaReduce e}"
  let ctx ← Simp.mkContext (simpTheorems := #[← getSimpTheorems])
  IO.println s!"simp    {← ends do discard <| simp (← mkEq e (mkRawNatLit 4)) ctx}"
  IO.println s!"dsimp   {← ends do discard <| dsimp (← mkEq e (mkRawNatLit 4)) ctx}"
  let t ← `((1 : Nat) + (2 + 3))
  IO.println s!"elab    {← ends do discard <| elabTerm t none}"
  let d ← `((do let x ← pure 1; if x > 1 then return x else return 2 : Id Nat))
  IO.println s!"do      {← ends do discard <| elabTermEnsuringType d none}"
  let tac ← `(tactic| (intro h; exact h))
  IO.println s!"tactic  {← ends do
    let m ← mkFreshExprMVar (← mkArrow (Lean.mkConst ``True) (Lean.mkConst ``True))
    discard <| Tactic.run m.mvarId! (evalTactic tac)}"
  let gr ← `(tactic| grind)
  IO.println s!"grind   {← ends do
    let m ← mkFreshExprMVar (← mkArrow (Lean.mkConst ``False) (Lean.mkConst ``False))
    discard <| Tactic.run m.mvarId! (evalTactic gr)}"
  let i ← getConstInfoDefn ``add
  let name := `DepthsPast32.again
  let d := .defnDecl { i with name, all := [name], value := .lam `a nat (.lam `b nat (twice (.bvar 0)) .default) .default }
  IO.println s!"compile {← ends do addDecl d; compileDecl d}"

end DepthsPast32
