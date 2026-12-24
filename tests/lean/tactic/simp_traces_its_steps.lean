import Lean
/-!
spec 023 FR79: what a call of `simp` traces, in Lean's order: the lines of `simp`'s own classes, those of its debugging class, and
what `isDefEq`, type class search and its congruence theorems trace on its way; a discharger and a simproc of a user's between
them; and the node that an exception ends. No slean until 1.12.0 traced more of it than `simp`'s own classes, type class searches
and what Lean's code that it ran traced.
-/
open Lean Meta

/-- `s` with the generated numbers taken out: `?m.12` is `?m`. -/
def named (s : String) : String := Id.run do
  let mut out := ""
  let mut skip := false
  let mut last := "  "
  for c in s.toList do
    if skip && c.isDigit then continue
    skip := false
    if c == '.' && (last == "?m" || last == "?u") then
      skip := true
      continue
    out := out.push c
    last := (last.drop 1).toString.push c
  return out

/-- What `simp` makes of `e`, and what it traced in these classes. -/
def shown (classes : List Name) (what : String) (e : Expr) (thms : List Name := []) (cfg : Simp.Config := {})
    (procs : Array Name := #[]) (disch : Option Simp.Discharge := none) (default_ := false) (congr := true) : MetaM Unit :=
  withoutModifyingState do
    let mut s : SimpTheorems := {}
    if default_ then s ← getSimpTheorems
    for t in thms do s ← s.addConst t
    let mut ps : Simprocs := {}
    if default_ then ps ← Simp.getSimprocs
    for p in procs do ps ← ps.add p false
    let congrs ← if congr then getSimpCongrTheorems else pure {}
    let ctx ← Simp.mkContext cfg (simpTheorems := #[s]) (congrTheorems := congrs)
    resetTraceState
    let r ← withOptions (fun o => classes.foldl (fun o c => o.setBool (`trace ++ c) true) o) do
      try
        let (r, _) ← simp e ctx (simprocs := #[ps]) (discharge? := disch)
        return toString (← ppExpr r.expr)
      catch e => return s!"error: {← e.toMessageData.toString}"
    IO.println s!"{what}: {named r}"
    for t in ← getTraces do
      IO.println (named (← t.msg.toString))
    resetTraceState

axiom f : Nat → Nat
axiom g : Nat → Nat → Nat
axiom P : Nat → Prop
axiom f_eq (x : Nat) (h : P x) : f x = x
axiom g_eq (x y : Nat) : g x (f y) = g y x
axiom g_comm (x y : Nat) : g x y = g y x
axiom f_loop (x : Nat) : f x = f (x + 0)
axiom of_inst (α : Type) [Inhabited α] (x : α) : (x = default) = True
axiom G {α : Type} (x : α) : Nat
axiom of_search (α : Type) [Inhabited α] (x : α) : G x = 0
axiom under (p : Nat → Prop) : (∀ x, p x) = p 0

abbrev own : List Name :=
  [`Meta.Tactic.simp.rewrite, `Meta.Tactic.simp.unify, `Meta.Tactic.simp.discharge, `Meta.Tactic.simp.congr, `Meta.Tactic.simp.heads,
    `Meta.Tactic.simp.ground, `Meta.Tactic.simp.backwardDefEq, `congr.thm]
abbrev steps : List Name := [`Meta.Tactic.simp.rewrite, `Meta.Tactic.simp.unify, `Meta.Tactic.simp.discharge, `Meta.isDefEq]
abbrev debug : List Name := [`Debug.Meta.Tactic.simp, `Debug.Meta.Tactic.simp.congr, `Meta.Tactic.simp.rewrite]

simproc_decl loud (f _) := fun e => do
  trace[Meta.Tactic.simp.rewrite] "a user's simproc sees {e}"
  discard <| isDefEq e (← mkFreshExprMVar (mkConst ``Nat))
  return .continue

/-! ## Unification -/

run_meta withLocalDeclD `x (mkConst ``Nat) fun x => withLocalDeclD `y (mkConst ``Nat) fun y => do
  let nat := mkConst ``Nat
  let f := mkApp (mkConst ``f)
  let g := mkApp2 (mkConst ``g)
  let eq := mkApp3 (mkConst ``Eq [1]) nat
  shown steps "a theorem" (g x (f y)) [``g_eq]
  shown steps "one that doesn't fit" (g x (g y x)) [``g_eq]
  shown steps "one that permutes" (g y x) [``g_comm]
  shown steps "one that permutes, rejected" (g x y) [``g_comm]
  shown steps "a hypothesis that isn't found" (f x) [``f_eq]
  shown steps "a discharger of a user's" (f x) [``f_eq] (disch := some fun t => do
    trace[Meta.Tactic.simp.discharge] "asked for {t}"
    if ← isDefEq t (mkApp (mkConst ``P) x) then return some (← mkSorry t true) else return none)
  shown steps "one that throws" (f x) [``f_eq] (disch := some fun t => throwError "no {t}")
  shown steps "one that isn't at its end" (g (f x) (f y)) [``f_eq] (disch := some fun t => do
    trace[Meta.Tactic.simp.discharge] "asked for {t}"
    if (← instantiateMVars t).appArg! == y then throwError "no {t}" else return some (← mkSorry t true))
  shown steps "a simproc of a user's" (g (f x) (f y)) [``g_eq] (procs := #[``loud])
  shown steps "an equation" (eq (f x) (f x)) (default_ := true)
  shown steps "under a binder" (← mkForallFVars #[y] (eq (g x (f y)) (g y x))) [``g_eq] (default_ := true)
  shown steps "an instance" (eq x (← mkAppOptM ``default #[nat, none])) [``of_inst]
  shown (steps ++ [`Meta.synthInstance]) "an instance that the term has" (eq x (← mkAppOptM ``default #[nat, none])) [``of_inst]
  shown (steps ++ [`Meta.synthInstance]) "an instance, and how it's found" (mkApp2 (mkConst ``G) nat x) [``of_search]
  shown (steps ++ [`Meta.isDefEq.assign, `Meta.isLevelDefEq]) "assignments" (g x (f y)) [``g_eq]
  shown steps "contextual" (mkForall `h .default (mkApp (mkConst ``P) x) (eq (f x) x)) [``f_eq] { contextual := true } (default_ := true)

/-! ## `simp`'s own classes -/

run_meta withLocalDeclD `x (mkConst ``Nat) fun x => withLocalDeclD `y (mkConst ``Nat) fun y => do
  let f := mkApp (mkConst ``f)
  let eq := mkApp3 (mkConst ``Eq [1]) (mkConst ``Nat)
  let p := mkApp (mkConst ``P)
  shown own "a congruence theorem" (mkAnd (p (f x)) (eq (f x) x)) [``f_eq, ``and_congr] (default_ := true)
  shown own "ground" (eq (mkNatAdd (mkNatLit 2) (mkNatLit 3)) (mkNatLit 5)) (cfg := { ground := true }) (default_ := true)
  shown own "a decision" (← mkDecide (eq x y)) (default_ := true)
  shown own "an `if`" (← mkAppM ``ite #[eq x x, x, y]) (default_ := true)

/-! ## Its debugging class -/

run_meta withLocalDeclD `x (mkConst ``Nat) fun x => withLocalDeclD `y (mkConst ``Nat) fun y => do
  let nat := mkConst ``Nat
  let f := mkApp (mkConst ``f)
  let g := mkApp2 (mkConst ``g)
  let eq := mkApp3 (mkConst ``Eq [1]) nat
  let p := mkApp (mkConst ``P)
  shown debug "a rewrite" (g x (f y)) [``g_eq]
  shown debug "to the same" (g x x) [``g_comm]
  shown debug "an arrow" (mkForall `h .default (p x) (eq (f x) x)) [``f_eq]
  shown debug "an arrow, contextual" (mkForall `h .default (p x) (eq (f x) x)) [``f_eq] { contextual := true }
  shown debug "a ∀" (← mkForallFVars #[y] (p (g x (f y)))) [``g_eq]
  shown debug "a redex" (mkApp (mkLambda `z .default nat (g (mkBVar 0) (f y))) x) [``g_eq]
  shown debug "a `let`" (mkLet `z nat (g x (f y)) (g (mkBVar 0) (f y))) [``g_eq] { zeta := false }
  shown debug "a `have`" (mkLet `z nat (g x (f y)) (g (mkBVar 0) (f y)) (nondep := true)) [``g_eq] { zeta := false }
  shown debug "one that nobody uses" (mkLet `z nat (g x (f y)) (g x (f y)) (nondep := true)) [``g_eq] { zeta := false, zetaUnused := false }
  shown debug "a simproc" (mkNatAdd (mkNatLit 2) (mkNatLit 3)) (default_ := true)
  shown debug "a congruence theorem" (mkAnd (p (g x (f y))) (p x)) [``g_eq, ``and_congr] (default_ := true)
  shown debug "with too many arguments" (mkApp (mkApp (mkLambda `a .default nat (mkLambda `b .default nat (g (mkBVar 0) (f y)))) x) y) [``g_eq]
  shown debug "without the index" (g x (f y)) [``g_eq] { index := false }

/-! ## As a tactic -/

set_option trace.Meta.Tactic.simp true
example (n m : Nat) (h : n = m) : m = n ∧ True := by simp [h]
example (n : Nat) (h : ∀ x, P x) : f (f n) = n := by simp only [f_eq, h]
