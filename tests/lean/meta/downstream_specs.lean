import Lean
open Lean Meta

/-! The NameMap and MetavarContext specializations and `Iterator.filterMapM`'s `next` that compiled
code outside Lean core calls by symbol, now Rust entries, against Lean: `NameMap.filter`,
`insert`, `contains`, `find?`; user names of metavariables and the assignment domain; and an
iterator filtered and searched. -/

def m0 : NameMap Nat := (List.range 40).foldl (fun m i => m.insert (Name.mkSimple s!"k{i}") i) {}

#eval (m0.filter fun _ v => v % 3 == 0).toList.map (·.1)
#eval [m0.contains `k7, m0.contains `k40, (m0.insert `k7 100).contains `k7]
#eval [m0.find? `k12, m0.find? `nope, NameMap.find? (m0.insert `k12 7) `k12]

#eval show MetaM Unit from do
  let a ← mkFreshExprMVar (some (mkConst ``Nat)) (userName := `alpha)
  let b ← mkFreshExprMVar (some (mkConst ``Nat)) (userName := `beta)
  let mctx ← getMCtx
  IO.println [(mctx.findUserName? `alpha).isSome, (mctx.findUserName? `beta).isSome, (mctx.findUserName? `gamma).isSome]
  a.mvarId!.assign (mkNatLit 1)
  b.mvarId!.assign (mkNatLit 2)
  IO.println (← getMCtx).getExprAssignmentDomain.size

#eval show MetaM Unit from do
  let it : Meta.Iterator Nat ← Meta.Iterator.ofList [1, 2, 3, 4, 5, 6]
  let evens := it.filterMapM fun (n : Nat) => pure (if n % 2 == 0 then some (n * 10) else none)
  IO.println (← evens.head)
  IO.println (← evens.firstM fun n => pure (if n > 30 then some n else none))
