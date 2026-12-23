import Lean
/-!
spec 027 FR27: `simp` and `dsimp` called with no set of theorems, with an empty one and with two. With none, nothing is
looked up and no term reduced for it, which `diagnostics` counts; a hypothesis `contextual` adds makes the first set.
-/
open Lean Meta Elab
@[reducible] def short (n : Nat) : Nat := n + 1
run_meta do
  for (w, thms) in [("no set", (#[] : SimpTheoremsArray)), ("an empty set", #[{}]), ("two", #[{}, {}])] do
    for c in [({} : Simp.Config), { contextual := true }, { index := false }, { contextual := true, index := false }] do
      let ctx ← Simp.mkContext c (simpTheorems := thms)
      for s in ["short 2 = 3", "∀ h : 1 = 2, short 1 = short 2", "∀ x : Nat, x = 1 → x = 1", "∀ x y : Nat, x = y → y = x → x + 0 = y", "(default : Nat) = 3", "fun x : Nat => short x"] do
        let .ok stx := Parser.runParserCategory (← getEnv) `term s | throwError "no"
        let e ← instantiateMVars (← (Term.elabTermAndSynthesize stx none).run')
        let r ← tryCatchRuntimeEx (do let (r, st) ← simp e ctx; return s!"{← ppExpr r.expr} used {st.usedTheorems.toArray.size}") fun ex => return s!"error {← ex.toMessageData.toString}"
        let d ← tryCatchRuntimeEx (do let (r, st) ← dsimp e ctx; return s!"{← ppExpr r} used {st.usedTheorems.toArray.size}") fun ex => return s!"error {← ex.toMessageData.toString}"
        IO.println s!"{w} contextual={c.contextual} index={c.index} {s}: {r} | {d}"
set_option diagnostics true in
set_option diagnostics.threshold 0 in
run_meta do
  let ctx ← Simp.mkContext {}
  let _ ← simp (← mkEq (mkApp (mkConst ``short) (mkNatLit 1)) (mkNatLit 1)) ctx
