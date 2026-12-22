import Lean
open Lean Meta
set_option linter.all false

/-! `Lean.reduceBool c` and `Lean.reduceNat c`: the kernel of Lean up to v4.34 runs `c`'s compiled code; later ones
have no such rule (`reduce_native`, src/kernel/type_checker.cpp). -/

def yes : Bool := (List.range 100).length == 100
def number : Nat := (List.range 100).foldl (· + ·) 0
run_meta do
  for (f, c, v) in [(`Lean.reduceBool, ``yes, mkConst ``Bool.true), (`Lean.reduceBool, ``yes, mkConst ``Bool.false),
      (`Lean.reduceNat, ``number, mkRawNatLit 4950), (`Lean.reduceNat, ``number, mkRawNatLit 4951)] do
    -- (Later versions don't declare them either: declared here, they are constants like others.)
    let env := (← getEnv).toKernelEnv
    let type ← mkArrow (← inferType (mkConst c)) (← inferType (mkConst c))
    let env := match env.addDecl {} (.axiomDecl { name := f, levelParams := [], type, isUnsafe := false }) with
      | .ok env => env
      | .error _ => env
    let e := mkApp3 (mkConst ``Eq [1]) (← inferType (mkConst c)) (.app (mkConst f) (mkConst c)) v
    let answer := match env.addDecl {} (.thmDecl { name := `X, levelParams := [], type := e, value := mkApp2 (mkConst ``Eq.refl [1]) (← inferType (mkConst c)) v }) with
      | .ok _ => "accept"
      | .error _ => "refuse"
    IO.println s!"{f} {c} = {v}: {answer}"
