import Lean
/-!
spec 027 FR47: how many objects a metavariable's value has. `checkAssignment` takes a quick look at a value first, and one that
passes stays the object that it is, with its copies of equal terms. Else `CheckAssignment.check` makes each application with a
variable or a metavariable anew, and once: equal ones are one object. So the proof that a `calc` gives a goal, whose steps name each
other's metavariables, has many equal parts and few objects.
-/
open Lean Meta Elab Tactic
set_option linter.all false
/-- The whole applications in `e` that have a variable or a metavariable, not the functions of others: how many terms, and as how
many objects. -/
unsafe def countImpl (e : Expr) : Nat × Nat := Id.run do
  let mut todo := #[e]
  let mut seen : Std.HashSet USize := {}
  let mut objects := 0
  let mut terms : Std.HashSet Expr := {}
  while !todo.isEmpty do
    let e := todo.back!
    todo := todo.pop
    if seen.contains (ptrAddrUnsafe e) || !(e.hasFVar || e.hasExprMVar || e.hasLooseBVars) then continue
    seen := seen.insert (ptrAddrUnsafe e)
    if e.isApp then
      objects := objects + 1
      terms := terms.insert e
    todo := match e with
      | .app .. => todo.push e.getAppFn ++ e.getAppArgs
      | .lam _ t b _ | .forallE _ t b _ => (todo.push t).push b
      | .letE _ t v b _ => ((todo.push t).push v).push b
      | .mdata _ b | .proj _ _ b => todo.push b
      | _ => todo
  return (terms.size, objects)
@[implemented_by countImpl] opaque count (e : Expr) : Nat × Nat

/-- `f (g x) … (g x)`, each `g x` an object of its own -/
def tree (leaf : Unit → Expr) : Nat → Expr
  | 0 => leaf ()
  | n + 1 => mkApp2 (mkConst ``Nat.add) (tree leaf n) (tree (fun u => leaf u) n)
run_meta do
  let nat := mkConst ``Nat
  let says (what : String) (m : Expr) (ok : Bool) : MetaM Unit := do
    IO.println s!"{what}: {ok} {(← getExprMVarAssignment? m.mvarId!).map count}"
  let f (x : Expr) : Unit → Expr := fun _ => mkApp (mkConst ``Nat.succ) x
  withLocalDeclD `x nat fun x => do
    let assigned ← mkFreshExprMVar nat
    assigned.mvarId!.assign x
    let open' ← mkFreshExprMVar nat
    for (what, t) in [("a variable", tree (f x) 4), ("an assigned metavariable", tree (f assigned) 4),
        ("another one", tree (f open') 4), ("none", tree (f (mkNatLit 0)) 4),
        ("an assigned one at one place", mkApp2 (mkConst ``Nat.add) (tree (f x) 4) (f assigned ()))] do
      let m ← mkFreshExprMVar nat
      says s!"{what}, checked" m (← m.mvarId!.checkedAssign t)
      let r ← checkAssignment (← mkFreshExprMVar nat).mvarId! #[] t
      IO.println s!"{what}, checkAssignment: {r.map count}"
    for (what, t) in [("a variable", tree (f x) 4), ("another one", tree (f open') 4)] do
      let m ← mkFreshExprMVar nat
      says s!"{what}, isDefEq" m (← isDefEq m t)
      let m ← mkFreshExprMVar nat
      says s!"{what}, isDefEq, turned" m (← isDefEq t m)

/-! A value that shares its parts, `s + s` of `t + t` … with `t` one object, in a pattern beside a `let`: `?m x := …`. Under the new
binder such a part has neither a free variable nor a metavariable. It's made anew and once all the same. -/
def shared (e : Expr) : Nat → Expr
  | 0 => e
  | n + 1 => let t := shared e n; mkApp2 (mkConst ``Nat.add) t t
run_meta do
  let nat := mkConst ``Nat
  withLocalDeclD `x nat fun x => withLetDecl `w nat (mkApp (mkConst ``Nat.succ) x) fun w => do
    for n in [2, 6, 12] do
      let without := ((← getLCtx).erase w.fvarId!).erase x.fvarId!
      let m ← withLCtx without #[] (mkFreshExprMVar (← mkArrow nat nat))
      let r ← isDefEq (mkApp m x) (mkApp2 (mkConst ``Nat.mul) w (shared (mkApp (mkConst ``Nat.succ) x) n))
      let some v ← getExprMVarAssignment? m.mvarId! | throwError "no value"
      IO.println s!"a pattern beside a let, {n}: {r} {← v.numObjs}"

/-- `calc`, and how the proof is made that the goal gets -/
elab "counted_calc " steps:calcSteps : tactic => do
  let steps ← Term.mkCalcStepViews steps
  let g ← getMainGoal
  g.withContext do
    let target := (← instantiateMVars (← g.getType)).consumeMData
    let (val, _) ← withCollectingNewGoalsFrom (parentTag := `a) (tagSuffix := `calc) <| runTermElab do
      let (val, ty) ← Term.elabCalcSteps steps
      unless ← isDefEq ty target do throwError "another relation"
      return val
    let given := count val
    unless ← g.checkedAssign val do throwError "not assigned"
    let some v ← getExprMVarAssignment? g | throwError "no value"
    let after ← instantiateMVars (mkMVar g)
    IO.println s!"calc: given {given}, assigned {count v}, instantiated {count after}"
    setGoals []

example (a b c d : Nat) (h : a = b) (k : b * c = d) : (a + 0) * c + d = d + d := by
  counted_calc (a + 0) * c + d = a * c + d := by simp
    _ = b * c + d := by rw [h]
    _ = d + d := by rw [k]

example (a b c d : Nat) : (a + b) * (c + d) + 0 = d * b + c * b + (d * a + c * a) := by
  counted_calc (a + b) * (c + d) + 0 = (a + b) * (c + d) := by simp
    _ = a * (c + d) + b * (c + d) := by rw [Nat.add_mul]
    _ = a * c + a * d + (b * c + b * d) := by rw [Nat.mul_add, Nat.mul_add]
    _ = d * b + c * b + (d * a + c * a) := by simp only [Nat.mul_comm, Nat.add_comm, Nat.add_left_comm]

example (p q r s : Prop) : ((p ∧ q) ∧ r) ∧ s ↔ s ∧ (r ∧ (q ∧ p)) := by
  counted_calc ((p ∧ q) ∧ r) ∧ s ↔ (p ∧ q) ∧ r ∧ s := by simp only [and_assoc]
    _ ↔ (r ∧ s) ∧ (p ∧ q) := by rw [and_comm]
    _ ↔ (s ∧ r) ∧ (q ∧ p) := by simp only [and_comm]
    _ ↔ s ∧ (r ∧ (q ∧ p)) := by simp only [and_assoc]
