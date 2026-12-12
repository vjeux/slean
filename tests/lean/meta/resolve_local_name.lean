import Lean
open Lean Meta

/-!
spec 004 FR3: `resolveLocalName` (Lean/ResolveName.lean, over the caller's dictionaries, as the
compiled code builds it) is ported with its lambdas and `loop`. This prints slean's results,
compared with Lean's.
-/

def showRes (r : Option (Expr × List String)) : MetaM String := do
  match r with
  | none => return "none"
  | some (e, ps) => return s!"{← ppExpr e} {ps}"

#eval show MetaM Unit from do
  withLocalDeclD `x (mkConst ``Nat) fun _ => withLocalDeclD `y.z (mkConst ``Nat) fun _ => do
    for n in [`x, `x.succ, `x.succ.pred, `y.z, `y.z.w, `y, `w, `Nat.succ, `x.Nat] do
      IO.println s!"{n}: {← showRes (← resolveLocalName n)}"
  -- an auxiliary declaration for a recursive definition being defined
  withAuxDecl `f (mkConst ``Nat) `Foo.f fun _ => do
    for n in [`f, `Foo.f, `f.succ, `g] do
      IO.println s!"aux {n}: {← showRes (← resolveLocalName n)}"
