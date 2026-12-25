-- min-lean: 4.36.0 (`Sym.Arith.Norm` is new there)
module
public meta import Lean
import all Lean.Compiler.LCNF.InferType
import all Lean.Meta.Sym.Arith.Norm
import all Lean.Meta.Sym.Pattern
import all Lean.Meta.Sym.Simp.App
import all Lean.Meta.Tactic.Cbv.Main
/-!
spec 002 FR35: what Lean does with a number that no term, table or list of binders reaches: `xs.size - i - 1` stops at 0 and so names the first
variable, and numbers of arguments, of a projection, or of a polynomial's variables are taken as they are, past 2^64, too.
-/
open Lean Meta
meta section
def say (what : String) (x : MetaM String) : MetaM Unit := do
  let r ← try x catch e => pure s!"error: {repr (← e.toMessageData.toString)}"
  IO.println s!"{what}: {r}"
def nat (n : Nat) : Expr := mkRawNatLit n

/-! A bound variable past the last binder: `xs[xs.size - i - 1]!` is the first one, as the subtraction stops at 0 -/
run_meta do
  for ps in [#[], #[true], #[false, true], #[true, false]] do
    for i in [0, 1, 2, 5] do
      say s!"isErasedCompatible.go {ps} {i}" (return s!"{← (Compiler.LCNF.isErasedCompatible.go (.bvar i) ps).run}")

open Sym
def sym {α : Type} (x : SymM α) (s : α → String) : MetaM String := return s (← SymM.run x)

/-! The constants of a term whose arguments are looked at: each once, and none of a structure's that isn't there -/
run_meta do
  for (s, e) in [("no structure", Expr.proj `nowhere 0 (.bvar 0)), ("Prod", .proj ``Prod 0 (.bvar 0)), ("a constant", mkApp (mkConst ``Nat.succ) (.bvar 0)), ("no constant", mkConst `nowhere)] do
    say s!"mkProofInstInfoMapFor {s}" (return s!"{(← mkProofInstInfoMapFor e).toList.map (·.1)}")

/-! Numbers of arguments that don't fit into a machine word -/
run_meta do
  let e := mkApp2 (mkConst ``Nat.add) (nat 1) (nat 2)
  let big := 2^64
  let go (x : Sym.Simp.SimpM Sym.Simp.Result) : MetaM String := do
    let r : Sym.Simp.Result ← SymM.run (Sym.Simp.SimpM.run' x)
    return match r with | .rfl .. => "rfl" | .step e .. => s!"{e}"
  for a in [0, 1, 2, big - 1, big, big + 1, 2 * big] do
    for b in [0, 1, big - 1, big, big + 1, 2 * big + 1] do
      say s!"simpAppArgRange {a} {b}" (go (do Sym.Simp.simpAppArgRange (← shareCommon e) a b))
      say s!"simpFixedPrefix {a} {b}" (go (do Sym.Simp.simpFixedPrefix (← shareCommon e) a b))

/-! The variables of a ring's term past the end of the table: their order -/
open Arith Grind.CommRing in
run_meta do
  for vs in [[3, 2^65 + 1], [2^65 + 1, 3], [5, 4, 3, 2, 1, 0], [2^64, 2^64 - 1, 2^64 + 1]] do
    let re : RingExpr := vs.foldl (init := .num 0) fun e v => .add e (.var v)
    for vars in [#[], #[nat 0], #[nat 3, nat 2, nat 1, nat 0]] do
      say s!"compactVars {vs} {vars.size}" (sym ((compactVars re) { kind := .commRing 0 } |>.run' { vars }) fun (f, xs) => s!"{vs.map f} {xs}")

/-! A projection's number in `cbv`'s trace -/
set_option trace.Debug.Meta.Tactic.cbv.reduce true in
run_meta do
  for i in [0, 1, 2, 2^64, 2^64 + 1] do
    let e := Expr.proj ``Prod i (mkApp4 (mkConst ``Prod.mk [0, 0]) (mkConst ``Nat) (mkConst ``Nat) (nat 1) (nat 2))
    say s!"handleProj {i}" (do
      let r : Sym.Simp.Result ← SymM.run (Sym.Simp.SimpM.run' (do Lean.Meta.Tactic.Cbv.handleProj (← shareCommon e)))
      return match r with | .rfl .. => "rfl" | .step e .. => s!"{e}")
end
