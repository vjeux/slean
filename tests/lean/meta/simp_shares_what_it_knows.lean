import Lean

/-! What code of Lean's meets that `simp` runs in the middle of a theorem's use: a simproc, a `dsimproc`, a tactic as discharger, a
tactic's own methods. It must know what `simp` knows by then. A hole in a term is shown as `·`. -/

open Lean Meta Simp Elab Tactic
universe u v w a b
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.checkUnivs false

axiom «·».{x} (α : Sort x) : α
def shown (e : Expr) : MetaM MessageData := do
  let e ← instantiateMVars e
  let e ← Meta.transform e (pre := fun e => do
    if e.getAppFn.isMVar then return .done (← mkAppM ``«·» #[← inferType e]) else return .continue)
  let e := e.replaceLevel fun l => if l.isMVar then some (.param `hole) else none
  withOptions (·.setBool `pp.explicit false) do addMessageContextFull m!"{e}"
@[app_unexpander «·»] def unexpandHole : Lean.PrettyPrinter.Unexpander := fun _ => `(«·»)

opaque mean {α : Type u} (f : α → Nat) : Nat
axiom Semi (α : Type u) (β : Type v) : Type (max u v)
axiom pair {α : Type u} {β : Type v} : α × β → Semi α β
class Size (α : Type u) where size : Nat
instance [Size α] [Size β] : Size (α × β) := ⟨Size.size α * Size.size β⟩
instance : Size Nat := ⟨3⟩
instance : Size Bool := ⟨2⟩

/-! ## The binders it is under: their types, universes, instances and values

In each theorem a hypothesis alone gives `g`. -/

section
variable {α : Type u} {β : Type v} {f : α → Nat} {g : β → Nat}
axiom byType (e : β → α) (h : ∀ x, f (e x) = g x) : mean f = mean g
axiom byLocalInst (e : β → α) (h : ∀ x, ∀ [Size β], f (e x) = g x) : mean f = mean g
axiom byLet (e : β → α) (h : ∀ x, let y := (x, x); f (e y.1) = g x) : mean f = mean g
axiom byTwo (e : β → α) (h : ∀ x : β, ∀ y : β × β, y.1 = x → f (e x) = g x) : mean f = mean g
axiom byFun (e : β → α) (h : ∀ x, ∀ k : β → β → Prop, k x x → f (e x) = g x) : mean f = mean g
axiom byValue (e : β → α) (n : Nat) (h : ∀ x, ∀ i : Fin n, f (e x) = g x) : mean f = mean g
end

/-- The term, and of each declaration around it whether all it names is declared, its type's type, whether that is type correct,
whether an instance is found for it, and whether a new hole can stand for it. -/
def look (what : String) (e : Expr) : MetaM Unit := do
  let ask (x : MetaM MessageData) : MetaM MessageData := do
    let s ← saveState
    let r ← try x catch _ => pure "throws"
    s.restore
    return r
  let mctx ← getMCtx
  let known (t : Expr) : Bool :=
    (collectLevelMVars {} t).result.all (fun u => (mctx.findLevelDepth? u).isSome) &&
    (t.collectMVars {}).result.all fun m => (mctx.findDecl? m).isSome
  let mut out := #[m!"{what}: {← shown e}, holes: {e.hasExprMVar}, declared: {known e}"]
  for d in ← getLCtx do
    if d.isImplementationDetail || d.userName.toString.length > 2 then continue
    let t := d.type
    out := out.push m!"  {d.userName} : {← shown t} : {← ask do shown (← inferType t)}, declared: {
      known t && d.value?.all known}, correct: {← ask do return m!"{← isTypeCorrect t}"}, instance: {
      ← ask do return m!"{(← synthInstance? (mkApp (mkConst ``Size [← getDecLevel t]) t)).isSome}"}, a hole for it: {
      ← ask do let m ← mkFreshExprMVar none; return m!"{← isDefEq m d.toExpr}"}"
  let insts ← (← getLocalInstances).mapM fun i => return m!"{i.className} {← isTypeCorrect (← inferType i.fvar)}"
  logInfo (MessageData.joinSep (out.push m!"  instances: {insts}").toList "\n")

simproc_decl looks (_ = _) := fun e => do if e.hasExprMVar then look "simproc" e
                                          return .continue
/-- Gives the hole of an equation its value. -/
simproc_decl compares (_ = _) := fun e => do
  let some (_, a, b) := e.eq? | return .continue
  if e.hasExprMVar then logInfo m!"compared: {← isDefEq a b}"
  return .continue
/-- After [`compares`]: the term still has its hole, which has a value now. -/
simproc_decl after (_ = _) := fun e => do
  if e.hasExprMVar then logInfo m!"after it: {← shown e}, holes: {(← instantiateMVars e).hasExprMVar}"
  return .continue
dsimproc_decl dlooks (pair _) := fun e => do look "dsimproc" e.appArg!; return .continue

section
variable (f : Semi Nat Bool → Nat) {α : Type u} {β : Type v} (k : Semi α β → Nat)
example : mean f = 3 := by simp only [↓byType pair, looks, compares, after, implies_true]; trace_state; sorry
example : mean k = 3 := by simp only [↓byType pair, looks, compares, after, implies_true]; trace_state; sorry
example : mean k = 3 := by simp only [↓byLocalInst pair, looks, compares, implies_true]; trace_state; sorry
example : mean k = 3 := by simp -zeta only [↓byLet pair, looks, compares, implies_true]; trace_state; sorry
example : mean k = 3 := by simp only [↓byTwo pair, looks, compares, implies_true]; trace_state; sorry
example : mean k = 3 := by simp only [↓byFun pair, looks, compares, implies_true]; trace_state; sorry
example : mean f = 3 := by simp only [↓byValue pair, looks, compares, implies_true]; trace_state; sorry
example : mean k = 3 := by simp only [↓byType pair, dlooks, implies_true]; trace_state; sorry
example (h : mean f = 3) : mean f = 3 := by simp_all [↓byType pair, compares, looks]
example (h : mean f = 3) : False := by simp [↓byType pair, compares, looks] at h; trace_state; sorry

elab "looks_and_rfl" : tactic => withMainContext do
  look "discharger" (← getMainTarget)
  let (_, g) ← (← getMainGoal).intros
  g.withContext do
    look "under its binders" (← g.getType)
    let some (_, a, b) := (← instantiateMVars (← g.getType)).eq? | throwError "no equation"
    unless ← isDefEq a b do throwError "not equal"
    g.assign (← mkEqRefl a)
  replaceMainGoal []
example : mean k = 3 := by simp (disch := looks_and_rfl) only [↓byType pair]; trace_state; sorry
example : mean k = 3 := by simp (disch := looks_and_rfl) only [↓byTwo pair]; trace_state; sorry

/-- `simp`'s methods, a tactic's own, as `norm_num`, `ring_nf` and `push_cast` have them. -/
def methods : Methods where
  pre e := do if e.isAppOfArity ``Eq 3 && e.hasExprMVar then look "pre" e
              rewritePre (rflOnly := false) e
  dpre e := do if e.isAppOfArity ``pair 3 then look "dpre" e
               return .continue
  discharge? e := do
    look "discharge?" e
    forallTelescope e fun xs e => do
      let some (_, a, b) := e.eq? | return none
      logInfo m!"compared: {← isDefEq a b}"
      return some (← mkLambdaFVars xs (← mkEqRefl a))
elab "own " t:term : tactic => withMainContext do
  let r ← abstractMVars (← instantiateMVars (← elabTerm t none true))
  let thms ← ({} : SimpTheorems).add (.other `own) r.paramNames r.expr (post := false)
  let ctx ← Simp.mkContext {} #[thms] (← getSimpCongrTheorems)
  let (r, _) ← Simp.main (← getMainTarget) ctx (methods := methods)
  logInfo m!"{r.expr}"
  check (← r.getProof)
example : mean k = 3 := by own byType pair; sorry
example : mean k = 3 := by own byTwo pair; sorry
end

/-! ## What it learns of a hole after that code has seen it -/

axiom Q : Prop
axiom P {n : Nat} (k : Fin n) : Prop
axiom R {n : Nat} (k : Fin n) : Prop
axiom anyP {n : Nat} (k : Fin n) : P k = True
axiom seven : Fin 7
axiom fifth : Fin 5
axiom R7 : R seven
axiom R5 : R fifth
opaque twice (n : Nat) : Nat
axiom T1 (n : Nat) (k : Fin n) (h1 : P k) (h : n = 5) (h2 : R k) : Q = True
axiom T2 (n m : Nat) (k : Fin n) (h1 : P k) (h : n = m) (h' : m = 5) (h2 : R k) : Q = True
axiom T3 (n m : Nat) (k : Fin n) (h1 : P k) (h : n = twice m) (h2 : R k) (h3 : k.val = m) : Q = True
/-- It looks at a hole first, -/
simproc_decl sees (P _) := fun e => do logInfo m!"first: {← shown (← inferType e.appArg!)}"; return .continue
/-- and gives it `seven` then, or where that doesn't fit, `fifth`. -/
simproc_decl gives (R _) := fun e => do
  let k := e.appArg!
  unless k.isMVar do return .continue
  logInfo m!"then: {← shown (← inferType k)}, declared: {← isTypeCorrect (← inferType k)}"
  for (v, r) in [(``seven, ``R7), (``fifth, ``R5)] do
    if ← isDefEq k (mkConst v) then
      return .visit { expr := mkConst ``True, proof? := ← mkEqTrue (mkConst r) }
  return .continue
theorem byEq : Q := by simp [T1, ↓sees, gives, anyP]
theorem byEqs : Q := by simp only [T2, ↓sees, gives, anyP]
example : Q := by simp only [T3, ↓sees, gives, anyP]

/-! ## A hole's type

It is the hole that it was made with, which has a value by now: `norm_num` asks for the type, and writes a number otherwise
where that isn't `Nat` to its eyes. -/

axiom Other {α : Type u} (a : α) : Prop
axiom Same {α : Type u} (a b : α) : Prop
axiom same {α : Type u} (a : α) : Same a a = True
axiom viaOne {α : Type u} (x a : α) (h : Same a a) (h' : a = x) : Other x = True
axiom viaTwo {α : Type u} {β : α → Type v} (x : α) (a : (y : α) → β y) (h : Same a a) (h' : a = a) : Other x = True
axiom viaList {α : Type u} (x : α) (l : List α) (h : Same l l) (h' : l = [x]) : Other x = True
axiom count {α : Type u} (a : α) : Nat
axiom viaValue {α : Type u} (x a : α) (n : Nat) (h1 : n = count a) (h : Same n n) (h' : a = x) : Other x = True
/-- The type of the hole, of each hole in it, and what stands for that one by now; and of the holes in its own value. -/
simproc_decl typed (Same _ _) := fun e => do
  let holes (t : Expr) : MetaM MessageData := do
    return m!"{← (t.collectMVars {}).result.mapM fun m => do
      let k ← inferType (.mvar m)
      return m!"{← shown (.mvar m)} : {← shown k}, a hole in that: {k.hasExprMVar}, {k.hasLevelMVar}"}"
  let t ← inferType e.appArg!
  logInfo m!"its type: {← shown t}, holes in it: {← holes t}; its type's type: {← shown (← inferType t)}; {
    ← holes (← instantiateMVars e.appArg!)}"
  return .continue
example : Other 3 := by simp only [viaOne, ↓typed, same]
example (X : Type a) (x : X) : Other x := by simp only [viaOne, ↓typed, same]
example (X : Type a) (x : X) : Other x := by simp only [viaTwo, ↓typed, same]
example : Other (3, "s") := by simp only [viaList, ↓typed, same]
example : Other (3, "s") := by simp only [viaValue, ↓typed, same]

/-! ## Universe constraints that wait

`max ?x ?y = max a b` waits after the theorem has matched. The end of a tactic solves what waits, or fails. -/

axiom foo (α : Type w) : Nat
axiom C : Prop
axiom c : C
axiom At (α : Type u) : Prop
axiom at_a : At PUnit.{a + 1}
axiom at_b : At PUnit.{b + 1}
axiom late.{x, y} (α : Type (max x y)) (h1 : C) (h2 : At PUnit.{x + 1}) (h3 : At PUnit.{y + 1}) : foo.{max x y} α = 0
axiom early.{x, y} (α : Type (max x y)) (h2 : At PUnit.{x + 1}) (h3 : At PUnit.{y + 1}) : foo.{max x y} α = 0
section
variable (X : Type (max a b)) (ha : At PUnit.{a + 1}) (hb : At PUnit.{b + 1})
include ha hb
set_option linter.unusedSectionVars false
theorem waits : foo.{max a b} X = 0 := by simp (disch := first | exact at_a.{a} | exact at_b.{b}) only [early]
theorem waits_not : foo.{max a b} X = 0 := by simp (disch := first | exact c | exact at_a.{a} | exact at_b.{b}) only [late]
theorem by_name : foo.{max a b} X = 0 := by simp (disch := first | exact ha | exact hb) only [early]
theorem one_way (hc : C) : foo.{max a b} X = 0 := by simp only [late, hc, ha, hb]
end
theorem all_zero (X : Type) : foo.{0} X = 0 := by simp (disch := first | exact c | exact at_a.{0}) only [late]
/-- How many wait, and where a tactic is at its end none. -/
elab "waiting" : tactic => do logInfo m!"{(← getPostponed).size} wait"
example (X : Type (max a b)) : foo.{max a b} X = 0 := by simp (disch := (waiting; exact at_a.{a})) only [early]
