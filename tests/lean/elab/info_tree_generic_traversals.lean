import Lean
open Lean Elab Command

/-!
spec 001 FR1: the `[Monad m]`-generic info-tree traversals of Lean.Elab.InfoTree.Util (`visitM`,
`visitM'`, `collectNodesBottomUpM`, `deepestNodesM`, `foldInfoM`, `collectTermInfoM` and
`hoverableInfoAtM?`, with and without a filter), called from interpreted code at
`StateT Nat CommandElabM` and `CommandElabM`, so through their generic entry points: the same
results as the compiled originals on the info trees of an elaborated theorem.
-/

def foo (n : Nat) : Nat := n + 1

theorem bar : foo 1 = 2 := by
  show 1 + 1 = 2
  rfl

elab "#probe " id:ident : command => do
  let src := "theorem baz (m : Nat) : foo m = m + 1 := by\n  show m + 1 = m + 1\n  rfl"
  let .ok stx := Parser.runParserCategory (← getEnv) `command src | throwError "parse"
  elabCommand stx
  let trees := (← getInfoState).trees
  let some t := trees.toList.find? (fun _ => true) | logInfo "no trees"
  -- visitM in StateT Nat CommandElabM
  let (r, n) ← (t.visitM (m := StateT Nat CommandElabM)
      (preNode := fun _ _ _ => do modify (· + 1); pure true)
      (postNode := fun _ i _ as => pure (as.length + (if i.isTerm then 1 else 0)))).run 0
  logInfo m!"visitM: {r} nodes {n}"
  -- visitM'
  let ((), k) ← (t.visitM' (m := StateT Nat CommandElabM) (postNode := fun _ _ _ => modify (· + 2))).run 0
  logInfo m!"visitM': {k}"
  -- collectNodesBottomUpM / deepestNodesM
  let xs ← t.collectNodesBottomUpM (m := CommandElabM) fun _ i _ as => pure (if i.isTerm then (1 :: as) else as)
  logInfo m!"collect: {xs.length}"
  let ds ← t.deepestNodesM (m := CommandElabM) fun _ i _ => pure (if i.isTerm then some (toString (i.stx.getKind)) else none)
  logInfo m!"deepest: {ds.length} {ds.take 3}"
  -- foldInfoM / collectTermInfoM
  let c ← t.foldInfoM (m := CommandElabM) (init := (0 : Nat)) fun _ _ a => pure (a + 1)
  logInfo m!"foldInfoM: {c}"
  let ts ← t.collectTermInfoM (m := CommandElabM) fun _ ti => pure (if ti.expr.isApp then some ti.expr.getAppNumArgs else none)
  logInfo m!"collectTermInfoM: {ts.length} {ts.take 5}"
  -- hoverableInfoAtM?
  for p in [0, 9, 12, 25, 30, 40, 47, 55, 60] do
    let h ← t.hoverableInfoAtM? (m := CommandElabM) ⟨p⟩ (includeStop := true)
    logInfo m!"hover {p}: {h.map (·.info.stx.getKind)}"
  let h ← t.hoverableInfoAtM? (m := CommandElabM) ⟨12⟩ (filter := fun _ _ _ rs => pure (rs.drop 1))
  logInfo m!"hover filtered: {h.map (·.info.stx.getKind)}"
  let _ := id

#probe x
