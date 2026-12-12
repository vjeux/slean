import Lean
open Lean Meta

/-! Small Meta.Basic operations against Lean: etaExpand (a constant, a partial application, an
implicit-argument function), ppExpr and ppExprWithInfos, getPPContext's namespace and open
declarations, setInlineAttribute (an ordinary definition and the compiler's refusal), and
isListLevelDefEqAux on equal, different and differently sized lists. -/

def foo (n : Nat) (b : Bool) : Nat := if b then n else 0
theorem fooThm : True := trivial

namespace A.B
open Nat in
#eval show MetaM Unit from do
  let ctx ← getPPContext
  IO.println s!"ns={ctx.currNamespace} opens={ctx.openDecls.length}"
end A.B

#eval show MetaM Unit from do
  for e in [mkConst ``foo, mkApp (mkConst ``foo) (mkNatLit 1), mkConst ``id [1], mkConst ``Nat.add] do
    let e' ← etaExpand e
    IO.println s!"{← ppExpr e'} : {← ppExpr (← inferType e')}"
  let f ← ppExprWithInfos (mkApp2 (mkConst ``Nat.add) (mkNatLit 2) (mkNatLit 3))
  IO.println s!"{f.fmt} infos={f.infos.size}"
  try setInlineAttribute ``foo; IO.println "inline ok"
  catch ex => IO.println s!"error: {← ex.toMessageData.toString}"
  try setInlineAttribute ``fooThm (kind := .noinline); IO.println "noinline ok"
  catch ex => IO.println s!"error: {← ex.toMessageData.toString}"
  let u ← mkFreshLevelMVar
  IO.println s!"{← isListLevelDefEqAux [Level.one, u] [Level.one, Level.zero]} {← instantiateLevelMVars u}"
  IO.println s!"{← isListLevelDefEqAux [Level.one] [Level.zero]}"
  IO.println s!"{← isListLevelDefEqAux [Level.one] [Level.one, Level.zero]}"
  IO.println s!"{← isListLevelDefEqAux [] []}"
