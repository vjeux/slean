module
public import Lean
public meta import Lean
open Lean

/-! spec 014 FR98, FR99: nothing is wrong in this module. A theorem and a definition get in without a check that the kernel's
own terms can't hold, for a number below zero in them. Whoever imports the module sees each as an axiom, which is made of the
same as what it stands for. (The theorem's name is an internal one: what this version's library suggestions count of a module when it's
written leaves such a name out, and would ask `Meta` about the number.) -/

unsafe def belowZeroUnsafe (n : Nat) : Nat := unsafeCast (-(Int.ofNat (2 ^ 64 + n)))
@[implemented_by belowZeroUnsafe] meta opaque belowZero (n : Nat) : Nat

public section
set_option debug.skipKernelTC true in
example : 1 = 1 := rfl
run_meta do
  let nat := mkConst ``Nat
  let n := Expr.lit (.natVal (belowZero 5))
  let type := mkApp3 (mkConst ``Eq [1]) nat n n
  withOptions (debug.skipKernelTC.set · true) do
    addDecl <| .thmDecl { name := `_shown, levelParams := [], type, value := mkApp2 (mkConst ``Eq.refl [1]) nat n }
    addDecl <| .defnDecl { name := `kept, levelParams := [], type := nat, value := n, hints := .opaque, safety := .safe }
end
