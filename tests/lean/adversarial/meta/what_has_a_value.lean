import Lean
/-!
spec 027 FR65: what unfolds, for each kind of constant. A definition, an abbreviation, an irreducible one, an `opaque`, a
theorem, an axiom, a `partial`, an `unsafe`, one with other code, a recursive one: each engine that may put a constant's value in
its place (`whnf`, `isDefEq`, `simp`, `dsimp`, `decide`, `grind`, `omega`, `cbv`, the kernel's own) asks first what kind it is.
-/
open Lean Meta Elab Tactic
namespace K
def plain : Nat := 5
abbrev short : Nat := 5
@[irreducible] def sealed : Nat := 5
opaque hidden : Nat := 5
axiom ax : Nat
partial def forever (n : Nat) : Nat := if n = 0 then 5 else forever (n - 1)
unsafe def code : Nat := 7
@[implemented_by code] def other : Nat := 5
@[implemented_by code] opaque otherHidden : Nat
noncomputable def classical : Nat := 5
@[extern "nowhere"] def foreign : Nat := 5
private def own : Nat := 5
@[instance_reducible] def forInstances : Inhabited Nat := ⟨5⟩
instance made : Inhabited Nat := ⟨5⟩
opaque madeHidden : Inhabited Nat := ⟨5⟩
def twice (n : Nat) : Nat := n + n
opaque twiceHidden (n : Nat) : Nat := n + n
@[irreducible] def twiceSealed (n : Nat) : Nat := n + n
def count (n : Nat) : Nat := match n with | 0 => 0 | n + 1 => count n + 1
def halves (n : Nat) : Nat := if h : n = 0 then 0 else halves (n / 2) + 1
termination_by n
def least (n : Nat) : Nat := if n = 5 then n else least (n + 1)
partial_fixpoint
def cases (n : Nat) : Nat := match n with | 0 => 5 | _ + 1 => 6
theorem sum : 2 + 3 = 5 := rfl
def ofProof (h : 2 + 3 = 5) : Nat := 5
def anyProof : 2 + 3 = 5 := rfl
def decides : Bool := true
opaque decidesHidden : Bool := true
def type : Type := Nat
opaque typeHidden : Type := Nat
structure Box where
  val : Nat
  same : val = val := rfl
def box : Box := { val := 5 }
opaque boxHidden : Nonempty Box := ⟨box⟩
instance : Inhabited Box := ⟨box⟩
opaque boxOpaque : Box := box
end K
/-- The terms, each with what it would be if everything unfolded. -/
def terms : List (String × String) := [("K.plain", "5"), ("K.short", "5"), ("K.sealed", "5"), ("K.hidden", "5"), ("K.ax", "5"), ("K.forever 0", "5"),
  ("K.other", "5"), ("K.otherHidden", "5"), ("K.classical", "5"), ("K.foreign", "5"), ("K.own", "5"), ("K.forInstances.default", "5"), ("K.made.default", "5"),
  ("K.madeHidden.default", "5"), ("K.twice 2", "4"), ("K.twiceHidden 2", "4"), ("K.twiceSealed 2", "4"), ("K.count 3", "3"), ("K.halves 4", "3"), ("K.least 3", "5"),
  ("K.cases 0", "5"), ("K.cases 7", "6"), ("K.ofProof K.sum", "5"), ("K.ofProof K.anyProof", "5"), ("K.decides", "true"), ("K.decidesHidden", "true"), ("K.box.val", "5"),
  ("K.boxOpaque.val", "5"), ("(K.sum.casesOn (motive := fun _ _ => Nat) 5 : Nat)", "5"), ("(cast (congrArg (fun _ => Nat) K.anyProof) 5 : Nat)", "5"), ("(id K.hidden : Nat)", "5"), ("K.hidden + 1", "6"), ("K.twice K.hidden", "10"),
  ("(if K.hidden = 5 then 1 else 0)", "1"), ("(if K.plain = 5 then 1 else 0)", "1"), ("(K.hidden, 1).1", "5"), ("(fun n : Nat => n + 1) K.hidden", "6"),
  ("(match K.hidden with | 0 => 0 | n + 1 => n)", "4"), ("(match K.boxOpaque with | ⟨n, _⟩ => n)", "5"), ("List.length [K.hidden]", "1"), ("(K.hidden == 5)", "true")]
def tactics : List String := ["rfl", "eq_refl", "exact rfl", "decide", "decide +kernel", "native_decide", "simp", "simp only []", "simp +ground", "simp +autoUnfold", "simp +decide", "simp +ground +decide",
  "simp only [reduceIte]", "dsimp", "dsimp only []", "dsimp +ground", "dsimp +autoUnfold", "omega", "grind", "cbv", "ac_rfl", "trivial", "constructor", "with_reducible rfl", "with_unfolding_all rfl",
  "unfold K.hidden K.twiceHidden K.sealed; rfl", "simp [K.hidden, K.twiceHidden, K.ax]", "simp [K.sealed, K.twiceSealed]", "delta K.hidden; rfl", "simp_arith", "bv_decide", "sym => finish"]
def parse (cat : Name) (s : String) : CoreM Syntax := do
  match Parser.runParserCategory (← getEnv) cat s with
  | .ok s => return s
  | .error e => throwError e
def shown (act : MetaM MessageData) : MetaM String := do
  let state ← saveState
  let r ← tryCatchRuntimeEx (do let m ← act; return (← m.toString)) fun e => do
    -- (where in a loop the limit is met says nothing about what unfolds)
    if e.isMaxRecDepth || ((← e.toMessageData.toString).splitOn "maximum recursion depth").length > 1 then return "error: a loop"
    return s!"error: {← e.toMessageData.toString}"
  state.restore
  return (r.replace "\n" " ").take 150 |>.toString
run_cmd Command.liftTermElabM do
  for (t, v) in terms do
    let e ← instantiateMVars (← Term.elabTermAndSynthesize (← parse `term t) none)
    let value ← instantiateMVars (← Term.elabTermEnsuringType (← parse `term v) (← inferType e))
    let mut out := #[]
    let say (name : String) (act : MetaM MessageData) : MetaM String := return s!"  {name}: {← shown act}"
    for (n, tr) in [("none", TransparencyMode.none), ("reducible", .reducible), ("instances", .instances), ("default", .default), ("all", .all)] do
      out := out.push (← say s!"whnf {n}" do return m!"{← withTransparency tr (whnf e)}")
      out := out.push (← say s!"isDefEq {n}" do return m!"{← withTransparency tr (isDefEq e value)} {← withTransparency tr (isDefEq value e)}")
      out := out.push (← say s!"unfoldDefinition? {n}" do return m!"{← withTransparency tr (unfoldDefinition? e)}")
    out := out.push (← say "whnfCore" do return m!"{← whnfCore e}")
    out := out.push (← say "reduce" do return m!"{← reduce e}")
    out := out.push (← say "reduce all" do return m!"{← withTransparency .all <| reduce e (skipTypes := false) (skipProofs := false)}")
    out := out.push (← say "delta?" do return m!"{← delta? e}")
    out := out.push (← say "deltaExpand" do return m!"{← deltaExpand e fun _ => true}")
    out := out.push (← say "reduceNat?" do return m!"{← reduceNat? e}")
    out := out.push (← say "getNatValue?" do return m!"{← getNatValue? e}")
    out := out.push (← say "kernel whnf" do return m!"{← ofExceptKernelException (Kernel.whnf (← getEnv) (← getLCtx) e)}")
    out := out.push (← say "kernel isDefEq" do return m!"{← ofExceptKernelException (Kernel.isDefEq (← getEnv) (← getLCtx) e value)}")
    for (n, cfg) in [("", ({} : Simp.Config)), (" +ground", { ground := true }), (" +autoUnfold", { autoUnfold := true }), (" +ground +decide", { ground := true, decide := true })] do
      let ctx := do Simp.mkContext cfg (simpTheorems := #[← getSimpTheorems]) (congrTheorems := ← getSimpCongrTheorems)
      out := out.push (← say s!"simp{n}" do return m!"{(← simp e (← ctx) #[← Simp.getSimprocs]).1.expr}")
      out := out.push (← say s!"dsimp{n}" do return m!"{(← dsimp e (← ctx) #[← Simp.getSimprocs]).1}")
    IO.println s!"{t}:\n{"\n".intercalate out.toList}"
/-- What `tac` makes of `t = v`: proved, refused by the kernel, or nothing. -/
def outcome (t v tac : String) : Command.CommandElabM String := do
  let state ← get
  let r ← try
      match Parser.runParserCategory (← getEnv) `command s!"theorem made_ : {t} = {v} := by {tac}" with
      | .error _ => pure "no such tactic"
      | .ok stx =>
        -- (a proof checked in the background would say nothing yet)
        Command.withScope (fun sc => { sc with opts := (Elab.async.set sc.opts false) }) do Command.elabCommandTopLevel stx
        let errors := (← get).messages.toList.filter (·.severity == .error)
        let texts ← errors.mapM fun m => m.toString
        pure (if texts.any fun s => (s.splitOn "(kernel)").length > 1 then "kernel" else if texts.isEmpty then "proved" else "")
    catch _ => pure "throws"
  set state
  return r
run_cmd do
  for (t, v) in terms do
    let mut out := #[]
    for tac in tactics do
      let r ← outcome t v tac
      if r != "" then out := out.push (if r == "proved" then tac else s!"{tac} ({r})")
    IO.println s!"{t} = {v}: {", ".intercalate out.toList}"
