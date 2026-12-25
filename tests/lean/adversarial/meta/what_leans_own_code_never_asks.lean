module
public meta import Lean
import all Lean.Elab.PreDefinition.WF.Fix
import all Lean.Elab.PreDefinition.WF.Unfold
import all Lean.Elab.PreDefinition.WF.GuessLex
import all Lean.Elab.PreDefinition.Structural.Eqns
import all Lean.Elab.PreDefinition.Structural.BRecOn
import all Lean.Elab.PreDefinition.Basic
import all Lean.Elab.Coinductive
import all Lean.Elab.MutualInductive
import all Lean.Elab.MutualDef
import all Lean.Elab.Tactic.Induction
import all Lean.Elab.ConfigEval.DeriveEvalExpr
import all Lean.Elab.ConfigEval.DeriveEvalTerm
import all Lean.Meta.Tactic.Cases
import all Lean.Meta.Tactic.Simp.Types
import all Lean.Meta.IndPredBelow
import all Lean.Meta.Match.AltTelescopes
import all Lean.Meta.Match.MatchEqs
import all Lean.PrettyPrinter.Delaborator.Builtins
/-!
spec 002 FR35, FR36: functions of Lean's own, private ones among them, called with what Lean itself never gives them: a type that
isn't there, a number past 2^64, a term without a type. Each of them says what Lean says: the same one of several errors, with the
names and the goal in it. A type is asked for only where Lean asks for it: a trace that isn't shown asks for none.
-/
open Lean Meta Elab
open Term (TermElabM)
meta section

/-- What `x` says, or its exception, in the state before it. -/
def say (what : String) (x : TermElabM String) : TermElabM Unit := withoutModifyingState do
  let r ← try x catch e => pure s!"error: {repr (← e.toMessageData.toString)}"
  IO.println s!"{what}: {r}"
def nat (n : Nat) : Expr := mkRawNatLit n
def natType : Expr := Lean.mkConst ``Nat
def nowhere : Expr := Lean.mkConst `nowhere
def big : Nat := 2 ^ 64 + 3

/-! ## Types and constants that aren't there -/

run_elab do
  let aLet := mkLet `x nowhere (nat 1) (nat 2)
  let stuck := mkApp2 (Lean.mkConst ``Nat.add) (Lean.mkConst ``Nat.zero) (nat 1)
  for (s, e) in [("no constant", nowhere), ("applied", mkApp nowhere (nat 1)), ("a let of it", aLet), ("Nat", natType),
      ("a definition", Lean.mkConst ``Nat.add), ("List Nat", mkApp (Lean.mkConst ``List [0]) natType),
      ("a let applied", mkApp aLet (nat 3)), ("a fun applied to it", mkApp (mkLambda `x .default nowhere natType) (nat 3)),
      ("a stuck one applied to a let", mkApp stuck aLet)] do
    say s!"getInductiveUniverseAndParams, {s}" do return s!"{(← getInductiveUniverseAndParams e).2}"

run_elab do
  for (s, e) in [("no constant", nowhere), ("a theorem", Lean.mkConst ``Nat.add_comm), ("a constructor", Lean.mkConst ``Nat.zero),
      ("Bool", Lean.mkConst ``Bool), ("Nat", natType)] do
    say s!"getIndType of EvalExpr, {s}" do return s!"{(← ConfigEval.ensureEvalExpr.getIndType .missing e).name}"
    say s!"extraDeps of EvalExpr, {s}" do return s!"{← ConfigEval.ensureEvalExpr.extraDeps .missing e}"
    say s!"getIndType of EvalTerm, {s}" do return s!"{(← ConfigEval.ensureEvalTerm.getIndType .missing e).name}"
    say s!"extraDeps of EvalTerm, {s}" do return s!"{← ConfigEval.ensureEvalTerm.extraDeps .missing e}"

/-! ## What a trace alone asks for -/

run_elab do
  let succ := Lean.mkConst ``Nat.succ
  for (s, F, e) in [("a loose variable, no call", Expr.bvar 2, Expr.sort 0), ("no constant", nowhere, nat 1),
      ("an ill-typed one, no call", mkApp (nat 1) (nat 2), nat 3), ("a call", nowhere, mkApp succ (nat 1)),
      ("a call of none", Lean.mkConst ``Nat.add, succ)] do
    say s!"replaceRecApps, {s}" do return s!"{← WF.replaceRecApps ``Nat.succ 0 F e}"
    say s!"replaceRecApps, {s}, traced" <| withOptions (·.setBool `trace.Elab.definition.wf true) do
      return s!"{← WF.replaceRecApps ``Nat.succ 0 F e}"

run_elab do
  let add := Lean.mkConst ``Nat.add
  let succ := Lean.mkConst ``Nat.succ
  for (s, f, n, e) in [("no constant", `nowhere, 0, nowhere), ("too few arguments", ``Nat.add, 1, add),
      ("a prefix of all", ``Nat.succ, 0, succ), ("none too few", ``Nat.add, 1, mkApp2 add (nat 1) (nat 2)),
      ("a big prefix, no constant", `nowhere, 2 ^ 64 - 1, nowhere),
      ("within a let", ``Nat.succ, 0, mkLet `x natType (nat 1) (mkApp succ (.bvar 0)))] do
    say s!"withRecApps, {s}" do return s!"{← WF.GuessLex.withRecApps f n (nat 7) e fun p as => return s!"{p} {as}"}"

/-! ## Reports, as the terms that they are -/

run_elab do
  let rec shape : Format → String
    | .nil => "nil"
    | .line => "line"
    | .align b => s!"align {b}"
    | .text s => s!"text {repr s}"
    | .nest n f => s!"nest {n} ({shape f})"
    | .append f g => s!"({shape f}) ++ ({shape g})"
    | .group f _ => s!"group ({shape f})"
    | .tag n f => s!"tag {n} ({shape f})"
  let measure (structural : Bool) (f : Name) : WF.GuessLex.BasicMeasure :=
    { ref := .missing, structural, fn := Lean.mkConst f, natFn := Lean.mkConst f }
  let ms := #[measure false ``Nat.succ, measure true ``Nat.add]
  say "explainNonMutualFailure, none" do return shape (← WF.GuessLex.explainNonMutualFailure #[] #[])
  say "explainNonMutualFailure, two" do return shape (← WF.GuessLex.explainNonMutualFailure ms #[])
  say "explainMutualFailure, none" do return shape (← WF.GuessLex.explainMutualFailure #[] #[] #[])
  say "explainFailure, none" do return shape (← WF.GuessLex.explainFailure #[] #[] #[])
  say "explainFailure, one" do return shape (← WF.GuessLex.explainFailure #[`f] #[ms] #[])
  say "explainFailure, two" do return shape (← WF.GuessLex.explainFailure #[`f, `g] #[ms, ms] #[])

/-! ## Names and goals in errors -/

run_elab do
  let odd ← withFreshMacroScope <| MonadQuotation.addMacroScope `odd
  for (s, n) in [("plain", `f), ("macro scopes", odd), ("a constant", ``Nat.add)] do
    say s!"mkUnfoldProof, {s}" do
      let g ← mkFreshExprMVar (← mkEq (nat 1) (nat 2))
      WF.mkUnfoldProof n g.mvarId!
      return "done"
    say s!"Structural.mkProof, {s}" do return s!"{← Structural.mkProof n (Lean.mkConst ``False)}"
    say s!"Structural.mkProof, {s}, ill-typed" do return s!"{← Structural.mkProof n (nat 1)}"
  let info (e : Expr) (motive : Nat) (targets : Array Nat) : MetaM ElimInfo := do
    let elimType ← inferType e
    return { elimExpr := e, elimType, motivePos := motive, targetsPos := targets, altsInfo := #[], numComplexMotiveArgs := 0 }
  withLocalDeclD `n natType fun n => do
    for (s, motive, targets) in [("another conclusion", 0, #[1]), ("no motive", 5, #[1]), ("too few targets", 5, #[0, 1])] do
      say s!"mkElimApp, {s}" do
        return s!"{(← Tactic.ElimApp.mkElimApp (← info (Lean.mkConst ``Nat.add) motive targets) #[n] `tag).elimApp}"

/-! ## Numbers past 2^64 -/

run_elab do
  let ty := mkForall `a .default natType natType
  let info (n : Nat) : Match.AltParamInfo := { numFields := n, numOverlaps := 0, hasUnitThunk := false }
  let header (name : Name) (n : Nat) : Command.PreElabHeaderResult :=
    let d : Command.PreElabHeaderResult := default
    { d with view := { d.view with shortDeclName := name, ref := .missing }, numParams := n }
  for n in [2, 2 ^ 64 - 1, 2 ^ 64, big] do
    say s!"forallAltVarsTelescope {n}" <| Match.forallAltVarsTelescope ty (info n) fun a b c d => return s!"{a} {b} {c} {d}"
    say s!"forallAltTelescope {n}" <| Match.forallAltTelescope ty (info n) 0 fun a b c d e => return s!"{a} {b} {c} {d} {e}"
    say s!"forallAltTelescope, equations {n}" <|
      Match.forallAltTelescope ty (info 1) n fun a b c d e => return s!"{a} {b} {c} {d} {e}"
    say s!"mkAppDiscrEqs {n}" do return s!"{← Match.mkAppDiscrEqs (Lean.mkConst ``Nat.succ) #[] n}"
    say s!"checkNumParams {n}" do return s!"{← Command.checkNumParams #[header `A 3, header `B n]}"
    say s!"mkBelowInductive {n}" do
      let c : IndPredBelow.Context := {
        levelParams := [], largeElim := false, params := #[], motives := #[nat 1], motiveToIdx := {}, minors := #[]
        recNames := #[`r], belowNames := #[`b], brecOnNames := #[`o] }
      return s!"{(← IndPredBelow.mkBelowInductive 0 n c).1}"
    say s!"mkBRecOnApp {n}" do
      let i : Structural.RecArgInfo := default
      let i := { i with fnName := `f, recArgPos := 0, indicesPos := #[], indIdx := 0 }
      return s!"{← Structural.mkBRecOnApp #[#[0]] n (fun _ => nat 5) #[] #[] i (mkLambda `x .default natType (.bvar 0))}"

/-- Each of the four loops from its number `i` on, which goes past 2^64 while it's counted. -/
def loops (what : String) (i n : Nat) : TermElabM Unit := do
  let ty := mkForall `a .default natType (mkForall `h .default (mkApp3 (Lean.mkConst ``Eq [1]) natType (nat 1) (nat 2)) natType)
  let info : Match.AltParamInfo := { numFields := n, numOverlaps := 0, hasUnitThunk := false }
  say s!"forallAltVarsTelescope.go{what}" <|
    Match.forallAltVarsTelescope.go ty info (fun a b c d => return s!"{a} {b} {c} {d}") #[] #[] #[] i ty
  say s!"forallAltTelescope.go{what}" <|
    Match.forallAltTelescope.go ty n (fun a b c d e => return s!"{a} {b} {c} {d} {e}") #[] #[] #[] #[] i ty.bindingBody!
  withLocalDeclD `h (mkApp3 (Lean.mkConst ``Eq [1]) natType (nat 1) (nat 2)) fun h => do
    say s!"mkAppDiscrEqs.go{what}" do return s!"{← Match.mkAppDiscrEqs.go ty #[h] n (nat 0) ty.bindingBody! i}"
run_elab do
  for i in [0, 1, 2 ^ 63 - 2, 2 ^ 64 - 3, 2 ^ 64 - 2, 2 ^ 64 - 1, 2 ^ 64, 2 ^ 70] do for more in [0, 1, 2] do
    loops s!" from {i} to {i + more}" i (i + more)
  loops " from 5 to 2" 5 2

run_elab do
  let kind := mkLambda `q .default (mkSort 0) (.bvar 0)
  for n in [0, 1, 2, 2 ^ 64 - 2, 2 ^ 64 - 1, 2 ^ 64, big] do for p in [0, 1, 2, big] do
    for name in [``Acc, ``Nat, ``Eq, ``Or, ``List] do
      let info (name : Name) (n : Nat) : InductiveVal := {
        name, levelParams := [], type := kind, numParams := p, numIndices := n, all := [name], ctors := [`c], numNested := 0
        isRec := true, isUnsafe := false, isReflexive := false }
      say s!"mkCasesOnCoinductive, {name} {p} {n}" do Command.mkCasesOnCoinductive #[info name n]; return "made"
      say s!"mkCasesOnCoinductive, {name} beside another {p} {n}" do
        Command.mkCasesOnCoinductive #[info name n, info `other 1]; return "made"

/-! ## Several uses of `simp` under one number: `Array.qsort` puts them in an order of its own -/

run_elab do
  for n in [2, 3, 8, 17, 18, 40] do
    let map : PersistentHashMap Origin Nat := (List.range n).foldl (init := {}) fun m i => m.insert (.decl (.num `t i)) (i % 3)
    IO.println s!"UsedSimps.toArray {n}: {({ map, size := n } : Simp.UsedSimps).toArray.map (·.key)}"

/-! ## A variable whose type isn't there -/

run_elab do
  let one := nat 1
  let zero := Lean.mkConst ``Nat.zero
  let lam := mkLambda `x .default nowhere (.bvar 0)
  let arguments := [("let", mkLet `x nowhere one (nat 2)), ("lambda", lam), ("beta", mkApp lam one), ("ill-typed", mkApp one one),
    ("projection", mkProj `nowhere 0 zero)]
  let on (b : Expr) := mkLambda `x .default natType b
  let heads := [("add", mkApp2 (Lean.mkConst ``Nat.add) zero one), ("id", mkApp2 (Lean.mkConst ``id [1]) natType one),
    ("beta", mkApp (on (.bvar 0)) one),
    ("casesOn", mkApp4 (Lean.mkConst ``Nat.casesOn [1]) (on natType) one (on zero) (on (Lean.mkConst ``Nat.succ)))]
  for (h, f) in heads do for (s, a) in arguments do
    let e := mkApp f a
    say s!"whnf, {h} {s}" do return s!"{← ppExpr (← whnf e)}"
    say s!"reduce, {h} {s}" do return s!"{← ppExpr (← reduce e)}"
    say s!"isDefEq, {h} {s}" do return s!"{← isDefEq e (mkApp f one)}"
    say s!"simp, {h} {s}" do
      return s!"{← ppExpr (← simp e (← Simp.mkContext (simpTheorems := #[← getSimpTheorems]))).1.expr}"

/-! ## `skippingBinders`: the first variable's type is asked for before how many names there are -/

open PrettyPrinter.Delaborator SubExpr in
def skipping (e : Expr) (n : Nat) (hs : Array Name) (k : Array Name → DelabM String) : MetaM String := do
  let kept ← IO.mkRef ""
  let d : DelabM Term := do kept.set (← skippingBinders n hs k); `(0)
  discard <| PrettyPrinter.delabCore (delab := d) e
  kept.get
run_elab do
  let lam (t b : Expr) := mkLambda `x .default t b
  let unit := Lean.mkConst ``Unit
  for (s, e) in [("no constant", nowhere), ("a number", nat 1), ("a constant", Lean.mkConst ``Nat.add),
      ("a loose variable", .bvar 0), ("fun", lam natType (nat 1)), ("fun of no constant", lam natType nowhere),
      ("two", lam natType (lam natType (.bvar 1))),
      ("a thunk", lam unit (nat 1)), ("fun on no type", lam nowhere (nat 1)), ("ill-typed", mkApp (nat 1) (nat 1))] do
    for n in [0, 1, 2] do for hs in [#[], #[`h], #[`h, `h1]] do
      say s!"skippingBinders, {s} {n} {hs}" <| skipping e n hs fun ns => do
        return s!"{ns} {← ppExpr (← PrettyPrinter.Delaborator.SubExpr.getExpr)}"
open PrettyPrinter.Delaborator SubExpr in
run_elab do
  let lam (b : Expr) := mkLambda `x .default natType b
  let two := lam (lam (.bvar 1))
  let got (kept : IO.Ref String) (ns : Array Name) : DelabM Unit := do kept.set s!"{ns} {← ppExpr (← getExpr)}"
  let run (d : IO.Ref String → DelabM Unit) : MetaM String := do
    let kept ← IO.mkRef ""
    discard <| PrettyPrinter.delabCore (delab := do d kept; `(0)) two
    kept.get
  for i in [0, 1, 2 ^ 63 - 2, 2 ^ 64 - 3, 2 ^ 64 - 2, 2 ^ 64 - 1, 2 ^ 64, 2 ^ 70] do for more in [0, 1, 2] do
    for hs in [#[], #[`h], #[`h, `h1]] do
      say s!"skippingBinders.loop from {i} to {i + more} {hs}" <| run fun kept =>
        skippingBinders.loop (i + more) hs (got kept) i #[`y]
      say s!"skippingBinders.loop.visitLambda from {i} to {i + more} {hs}" <| run fun kept =>
        skippingBinders.loop.visitLambda (i + more) hs (got kept) i #[`x]

/-! ## A `def` elaborated beside, as only a theorem is -/

run_elab do
  let view : DefView := {
    kind := .def, ref := .missing, headerRef := .missing, modifiers := {}, declId := .missing
    binders := .missing, type? := none, value := .missing, docString? := none }
  let id := { shortName := `d, declName := `d, levelNames := [], docString? := none }
  say "elabMutualDef.elabAsync, a def" do
    Term.elabMutualDef.elabAsync #[] { header := "" } #[view] default view id
    return "elaborated"

/-! ## Several universe parameters that are there twice -/

run_elab do
  for ps in [[`u, `v, `v, `u], [`v, `u, `v, `u], [.anonymous, `a, `a, .anonymous], [`u, `v, `u], [`u, `v]] do
    let d (name : Name) (type : Expr := mkSort 0) : ConstantVal := { name, levelParams := ps, type }
    let value := Lean.mkConst ``True
    let defn (name : Name) (safety : DefinitionSafety) : DefinitionVal := { d name with value, hints := .abbrev, safety }
    for (s, d) in [("an axiom", Declaration.axiomDecl { d `ax with isUnsafe := false }),
        ("a definition", .defnDecl (defn `de .safe)),
        ("a theorem", .thmDecl { d `th value with value := Lean.mkConst ``True.intro }),
        ("an opaque constant", .opaqueDecl { d `op with value, isUnsafe := false }),
        ("definitions", .mutualDefnDecl [defn `d1 .unsafe, defn `d2 .unsafe]),
        ("an inductive type", .inductDecl ps 0 [{ name := `In, type := mkSort 1, ctors := [] }] false)] do
      say s!"{s}, {ps}" do
        match (← getEnv).addDeclCore 0 0 d none with
        | .ok _ => return "added"
        | .error e => (e.toMessageData {}).toString
end
