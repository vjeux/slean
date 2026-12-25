-- min-lean: 4.37.0 (the normalizer goes by the head of a term since then)
module
public meta import Lean
import all Lean.Meta.Sym.Arith.Norm
open Lean Meta
meta section
axiom x : Rat
axiom y : Rat
axiom n : Nat
def try' {α : Type} [ToString α] (what : String) (x : MetaM α) : MetaM Unit := do
  let s ← saveState
  let r ← try pure s!"{← x}" catch e => pure s!"error {← e.toMessageData.toString}"
  s.restore
  IO.println s!"{what}: {r}"
-- arithmetic whose head, or the head of whose first operand, is an assigned metavariable: `match_expr` sees its value, a `match` on the term doesn't
/-- `f a b` with `f a`, or `f`, behind an assigned metavariable -/
def behind (whole : Bool) (e : Expr) : MetaM Expr := do
  let f := ShareCommon.shareCommon' (if whole then e.appFn! else e.appFn!.appFn!)
  let h ← mkFreshExprMVar (← inferType f)
  h.mvarId!.assign f
  return if whole then mkApp h e.appArg! else mkApp2 h e.appFn!.appArg! e.appArg!
run_meta do
  let xe := mkConst ``x; let ye := mkConst ``y; let ne := mkConst ``n
  let mk (f : Name) (a b : Expr) := mkAppM f #[a, b]
  let terms : List (String × Expr) := [("x ^ (2 : Int)", ← mk ``HPow.hPow xe (toExpr (2 : Int))), ("x ^ (-2 : Int)", ← mk ``HPow.hPow xe (toExpr (-2 : Int))), ("x ^ 2", ← mk ``HPow.hPow xe (toExpr 2)), ("x + y", ← mk ``HAdd.hAdd xe ye), ("x * y", ← mk ``HMul.hMul xe ye),
    ("x - y", ← mk ``HSub.hSub xe ye), ("x / y", ← mk ``HDiv.hDiv xe ye), ("-x", ← mkAppM ``Neg.neg #[xe]), ("x⁻¹", ← mkAppM ``Inv.inv #[xe]), ("n + 1", ← mk ``HAdd.hAdd ne (toExpr 1)), ("n ^ 2", ← mk ``HPow.hPow ne (toExpr 2))]
  for (name, e) in terms do for whole in [true, false] do
    if whole || e.getAppNumArgs > 4 then
      let b ← behind whole e
      let z := if (← inferType e).isConstOf ``Nat then ne else ye
      let s ← mkAppM ``HAdd.hAdd #[e, z]; let p ← mkAppM ``HMul.hMul #[z, e]; let q ← mkEq e z
      for (sum, t) in [("", b), (" + z", mkApp2 s.appFn!.appFn! b z), (", z * it", mkApp2 p.appFn!.appFn! z b), (" = z", mkApp2 q.appFn!.appFn! b z)] do
        try' s!"simpArith {name}, {whole}{sum}" (do
          let r ← Sym.SymM.run (do let t ← Sym.shareCommonWithoutChecks t; Sym.Simp.SimpM.run' (Sym.Simp.simpArith Sym.Simp.dischargeNone false true none t))
          return match r with | Sym.Simp.Result.rfl .. => "rfl" | .step e .. => s!"step {e}")
        try' s!"normalize? {name}, {whole}{sum}" (do
          let r ← Sym.SymM.run (do let t ← Sym.shareCommonWithoutChecks t; Sym.Simp.SimpM.run' (Sym.Arith.normalize? t (fun _ => return .rfl)))
          return match r with | Sym.Simp.Result.rfl .. => "rfl" | .step e .. => s!"step {e}")
end
