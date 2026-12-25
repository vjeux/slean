-- min-lean: 4.37.0 (these functions are new there)
module
public meta import Lean
import all Lean.Meta.Tactic.BVDecide.Normalize.Simproc
import all Lean.Elab.Tactic.VCGen.JoinPoint
import all Lean.Elab.Tactic.VCGen.Solve
import all Lean.Elab.Tactic.VCGen.Entails
import all Lean.Elab.Tactic.VCGen.RuleConstruction
import all Lean.Meta.Match.MatchEqs
import all Lean.Elab.DeprecatedSyntax.Basic
import all Lean.Meta.DiscrTree.Basic
/-! Functions of Lean 4.37's, called with terms, names and numbers that no caller of theirs gives them (spec 002 FR36). -/
open Lean Meta Elab Tactic
theorem split (i : Lean.Order.PartialOrder Prop) (a b : Prop) (_ : i.rel a (a ∧ b)) (_ : b) : a ∨ b := .inr ‹b›
meta section
def nat : Expr := mkConst ``Nat
def try' {α : Type} [ToString α] (what : String) (x : MetaM α) : MetaM Unit := do
  let s ← saveState
  let r ← try pure s!"{← x}" catch e => pure s!"error {← e.toMessageData.toString}"
  s.restore
  IO.println s!"{what}: {r}"
-- a congruence equation by its number
run_meta do for n in [0, 1, 7, 2^63, 2^64, 2^64 + 1] do
  try' s!"realizeMatchCongrEqn {n}" (toString <$> Match.realizeMatchCongrEqn (.num `a 5) n)
  try' s!"realizeMatchCongrEqn {n} of a matcher" (toString <$> Match.realizeMatchCongrEqn ``Option.isSome.match_1 n)
  try' s!"realizeMatchCongrEqn.go {n}" ((fun _ => "") <$> Match.realizeMatchCongrEqn.go ``Option.isSome.match_1 n `thm)
  try' s!"genMatchCongrEqn {n}" (toString <$> Match.genMatchCongrEqn ``Option.isSome.match_1 n)
-- a macro that doesn't compile, one that isn't there, one of another type
macro "broken" : term => `(1)
def notCompiled : Macro := fun s => (Classical.choice ⟨fun (s : Syntax) => (return s : MacroM Syntax)⟩) s
run_meta for n in [`nothing, .num `a 5, ``notCompiled, ``Nat.add, ``Nat] do try' s!"evalReplacement {n}" ((fun _ => "a macro") <$> (evalReplacement n : CoreM Macro))
-- a propositional atom that is none
run_meta do withLocalDeclD `p (mkSort .zero) fun p => withLocalDeclD `n nat fun n => do
  for e in [p, n, nat, mkNatLit 3, .fvar ⟨`nothing⟩] do
    try' s!"propAtom {← ppExpr e}" (do
      let r ← Sym.SymM.run <| Sym.Simp.SimpM.run' (BVDecide.Normalize.propAtom e |>.run' {})
      return match r with | .rfl .. => "rfl" | .step e .. => s!"step {e}")
-- a join point whose proof, hypothesis and jumps are any terms
open VCGen in
run_meta do
  let g ← mkFreshExprMVar (mkConst ``True); let h ← mkFreshExprMVar (← mkArrow nat (mkSort .zero)); let k ← mkFreshExprMVar (mkConst ``False)
  let params ← Grind.mkDefaultParams {}
  let run {α} (x : VCGenM α) : MetaM α := Grind.GrindM.run (params := params) (do let rules ← mkBackwardRules; x.run { useJP := true, backwardRules := rules } |>.run' {})
  let ids := [g.mvarId!, h.mvarId!, k.mvarId!, ⟨`nothing⟩]
  for (n, spec) in [("a constant", nat), ("a variable that isn't there", .fvar ⟨`x⟩), ("a metavariable", g)] do
    for hyp in ids do for (m, jumps) in [("none", #[]), ("one", #[{ proof := g.mvarId!, args := #[mkNatLit 1] : Jump }]), ("two", #[{ proof := g.mvarId!, args := #[] : Jump }, { proof := k.mvarId!, args := #[mkNatLit 1, mkNatLit 2] }]), ("no goal", #[{ proof := ⟨`nothing⟩, args := #[] : Jump }])] do
      try' s!"finalizeJoinPoint, {n}, {hyp.name.isAtomic}, {m}" (do run (finalizeJoinPoint { spec, top := mkConst ``True, hyp, rhsGoal := h.mvarId!, numStates := 0 } jumps); return s!"{← ppExpr (← instantiateMVars h)}")
  for (n, val) in [("a constant", nat), ("a function", .lam `x nat (.bvar 0) .default)] do for goal in ids do for jp in [⟨`nothing⟩, ⟨.anonymous⟩] do
    try' s!"registerJoinPoint, {n}, {goal.name.isAtomic}, {jp.name}" (do return s!"{(← run (registerJoinPoint { specs := default } goal jp val { expr := nat, head := nat, args := #[], excessArgs := #[] })).isSome}")
-- a `wp` application with fewer arguments than it has
open VCGen in
run_meta do
  let info (args : Array Expr) : WPApp := { expr := nat, head := nat, args, excessArgs := #[] }
  let fns : List (String × (WPApp → Expr)) := [("Prog", (·.Prog)), ("M", (·.M)), ("Value", (·.Value)), ("Pred", (·.Pred)), ("EPosts", (·.EPosts)), ("instAL", (·.instAL)), ("instWP", (·.instWP)), ("prog", (·.prog)), ("post", (·.post)), ("wp", (·.wp))]
  for n in [0, 1, 5, 10] do for (name, f) in fns do
    IO.println s!"{name} of {n} arguments: {f (info ((Array.range n).map fun i => mkApp (mkConst `f) (mkNatLit i)))}"
-- a join point of a goal `pre ⊑ post`, by an application without arguments and with ten
open VCGen in
run_meta do
  let params ← Grind.mkDefaultParams {}
  let run {α} (x : VCGenM α) : MetaM α := Grind.GrindM.run (params := params) (do let rules ← mkBackwardRules; x.run { useJP := true, backwardRules := rules } |>.run' {})
  let prop := mkSort .zero
  let rel := mkApp4 (mkConst ``Lean.Order.PartialOrder.rel [1]) prop nat (mkConst ``True) (mkConst ``True)
  let al := mkApp2 (mkConst ``Std.WP.Assertion.mk [1]) prop nat
  -- (with `n` of the ten: the array that lacks its program's place stays as it is)
  let all := Array.replicate 10 nat |>.set! 2 prop |>.set! 3 al |>.set! 4 al |>.set! 5 prop
  withLetDecl `__do_jp (← mkArrow nat nat) (.lam `x nat (.bvar 0) .default) fun jp => do
    let g ← mkFreshExprMVar rel
    for n in List.range 11 do for prog in [nat, ← mkArrow nat nat] do
      try' s!"registerJoinPoint, {n} of ten arguments, {← ppExpr prog}" (do return s!"{(← run (registerJoinPoint { specs := default } g.mvarId! jp.fvarId! (.lam `x nat (.bvar 0) .default) { expr := nat, head := nat, args := all.set! 0 prog |>.extract 0 n, excessArgs := #[] })).isSome}")
  for (what, ty) in [("plain", rel), ("annotated", .mdata {} rel), ("another type", mkConst ``True)] do
    withLetDecl `__do_jp (← mkArrow nat nat) (.lam `x nat (.bvar 0) .default) fun jp => do
      let g ← mkFreshExprMVar ty
      for args in [#[], #[prop, al, prop, al, al, prop, nat, nat, nat, nat]] do
        try' s!"registerJoinPoint, {what}, {args.size} arguments" (do return s!"{(← run (registerJoinPoint { specs := default } g.mvarId! jp.fvarId! (.lam `x nat (.bvar 0) .default) { expr := nat, head := nat, args, excessArgs := #[] })).isSome}")
-- entries of `frames` that aren't there, and an entailment's right-hand side in a term that is none
open VCGen in
run_meta do
  let params ← Grind.mkDefaultParams {}
  let run {α} (st : VCGen.State) (x : VCGenM α) : MetaM α := Grind.GrindM.run (params := params) (do let rules ← mkBackwardRules; x.run { useJP := true, backwardRules := rules } |>.run' st)
  let pat ← Sym.SymM.run (Sym.mkPatternFromExpr (mkRawNatLit 3))
  let entry (i : Nat) (retired := false) : FrameEntry := { pat, varNames := #[], frameStx := Unhygienic.run `(3), srcIdx := i, retired }
  let fp : FrameProc := { prog := ``Nat, opHead := ``Nat, mkOpAppM := fun _ => return nat, mkResourceTy := fun _ => return nat, proc := defaultFrameInferenceProc }
  let info (args : Array Expr) : WPApp := { expr := nat, head := nat, args, excessArgs := #[] }
  -- an entry that the tree names and the list hasn't, and one whose own number is another
  for (what, ids, entries) in [("as made", [0], #[entry 0]), ("another number", [0], #[entry 5]), ("two", [1, 0], #[entry 1, entry 0]), ("retired", [0], #[entry 0 true]), ("past the end", [3], #[entry 0]), ("past a word", [2^64], #[entry 0]), ("none", [0], #[])] do
    let tree := ids.foldl (fun (t : DiscrTree Nat) i => Sym.insertPattern t pat i) .empty
    for n in [0, 7, 8, 10] do
      try' s!"matchFrame?, {what}, {n} arguments" (do
        let (r, db) ← run { frameDB := { tree, entries } } (do let r ← matchFrame? fp (info (Array.replicate n nat)); return (r, (← get).frameDB))
        return s!"{r}, {db.entries.map fun e => (e.srcIdx, e.retired)}")
  -- the program or the right-hand side of an entailment that isn't one
  let prop := mkSort .zero
  for (what, ty) in [("no arguments", mkConst ``True), ("two", mkApp2 (mkConst ``And) (mkConst ``True) (mkConst ``True)), ("three", mkApp3 (mkConst ``Eq [1]) nat (mkNatLit 1) (mkNatLit 1)), ("four", mkApp4 (mkConst ``Lean.Order.PartialOrder.rel [1]) prop nat (mkConst ``True) (mkConst ``True))] do
    try' s!"replaceRhsDefEq, {what}" (do let g ← mkFreshExprMVar ty; let g ← run {} (replaceRhsDefEq g.mvarId! (mkNatLit 7)); return s!"{← g.getType}")
    for n in [0, 7, 8, 10] do
      try' s!"replaceProgDefEq, {what}, {n} arguments" (do let g ← mkFreshExprMVar ty; let g ← run {} (replaceProgDefEq g.mvarId! (info (Array.replicate n nat)) (mkNatLit 7)); return s!"{← g.getType}")
    try' s!"introLet, {what}" (do let g ← mkFreshExprMVar ty; let (_, g) ← run {} (introLet g.mvarId! `x nat (mkNatLit 1) (mkNatLit 7) false); return s!"{← g.getType}")
    let q := mkConst ``True
    let meet := mkApp3 (mkConst ``Lean.Order.meet [1]) prop nat q
    try' s!"refoldHimpUpperAdjoint?, {what}" (do let g ← mkFreshExprMVar ty; let r ← run {} (refoldHimpUpperAdjoint? g.mvarId! (mkAppN (mkConst ``Lean.Order.PreservesSup.upperAdjoint [1]) #[prop, nat, meet, q, nat])); return (← r.mapM fun (g, e) => return s!"{← g.getType}, {e}").getD "none")
-- a frame rule whose subgoals aren't there, and one whose premises aren't applications
open VCGen in
run_meta do
  for thm in [``And.intro, ``split] do
    let rule ← Sym.mkBackwardRuleFromDecl thm
    for (what, r) in [("its own", rule.resultPos), ("none", []), ("past the end", [7]), ("past a word", [2^64]), ("one of both", [3, 0]), ("past the end, twice", [9, 9]), ("all", [0, 1, 2, 3, 4])] do for n in [0, 1, 2, 3] do
      try' s!"analyzeFrameRule, {thm}, {what}, {n} states" (do let f ← analyzeFrameRule { rule with resultPos := r } ``And n; return s!"{f.rule.resultPos} {f.splitVCIdx} {f.frameIdx}")
end
