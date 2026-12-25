import Lean
open Lean Meta
/-!
spec 027 FR47: what `Meta` makes for a question is one object in all that the question leaves: in the values that it gives metavariables,
in what it answers and in the proof. (`rw`'s values were written out apart from its answer, so `a + 4` was another object in the two.)
-/
opaque f : Nat → Nat
opaque g : Nat → Nat → Nat
opaque P : Nat → Prop
axiom f_succ (x y : Nat) : f (x + 1) = g x (x + y)
axiom g_succ (x y : Nat) (h : P x) : g (x + 1) y = f x
axiom f_lit (n : Nat) : f (n + 2) = g n n

def same (a b : Expr) : Bool := (unsafe ptrAddrUnsafe a) == (unsafe ptrAddrUnsafe b)

/-- The objects of the parts of `e` that are equal to `x`. -/
def objects (e x : Expr) : Array Expr := Id.run do
  let mut seen : Array Expr := #[]
  let mut todo := #[e]
  while todo.size > 0 do
    let t := todo.back!
    todo := todo.pop
    if t == x && !seen.any (same t) then seen := seen.push t
    match t with
    | .app a b | .lam _ a b _ | .forallE _ a b _ => todo := (todo.push a).push b
    | .letE _ a b c _ => todo := ((todo.push a).push b).push c
    | .mdata _ a | .proj _ _ a => todo := todo.push a
    | _ => pure ()
  return seen

/-- For each value that a metavariable got since `before` and that has a part: as how many objects it stands in each of `es`, and in all
of them and the other values. -/
def report (what : String) (before : MetavarContext) (es : List (String × Expr)) : MetaM Unit := do
  IO.println s!"{what}: {", ".intercalate (← es.mapM fun (n, e) => return s!"{n} {← ppExpr e}")}"
  let values := (← getMCtx).eAssignment.toList.filter (fun (m, _) => !before.eAssignment.contains m) |>.map (·.2)
  let mut told : Array Expr := #[]
  for v in values do
    unless v.isFVar || v.isConst || v.isMVar || v.isLit || told.contains v do
      told := told.push v
      let all := (es.map (·.2) ++ values).foldl (init := #[]) fun all e =>
        (objects e v).foldl (init := all) fun all o => if all.any (same o) then all else all.push o
      IO.println s!"  {← ppExpr v}: {es.map fun (n, e) => s!"{(objects e v).size} in {n}"}, {all.size} in all"

run_meta
  let nat := mkConst ``Nat
  withLocalDeclD `a nat fun a => withLocalDeclD `b nat fun b => withLocalDeclD `h (mkApp (mkConst ``P) (mkNatAdd a (mkNatLit 4))) fun h => do
    let goal ← mkFreshExprMVar (← mkEq a a)
    let rw_ (what : String) (e : Expr) (rule : Expr) (config : Rewrite.Config := {}) := do
      let before ← getMCtx
      try
        let r ← goal.mvarId!.rewrite e rule (config := config)
        report what before [("new", r.eNew), ("proof", r.eqProof)]
      catch ex => IO.println s!"{what}: {← ex.toMessageData.toString}"
    let fa := mkApp (mkConst ``f) (mkNatAdd a (mkNatLit 5))
    rw_ "a + 5 as x + 1" (← mkEq fa b) (mkConst ``f_succ)
    rw_ "twice" (← mkEq fa fa) (mkConst ``f_succ)
    rw_ "a literal" (← mkEq (mkApp (mkConst ``f) (mkNatLit 7)) b) (mkConst ``f_succ)
    rw_ "with a condition" (← mkEq (mkApp2 (mkConst ``g) (mkNatAdd a (mkNatLit 5)) b) b) (mkConst ``g_succ)
    rw_ "with a condition and its proof" (← mkEq (mkApp2 (mkConst ``g) (mkNatAdd a (mkNatLit 5)) b) b)
      (.lam `y nat (mkApp3 (mkConst ``g_succ) (mkNatAdd a (mkNatLit 4)) (.bvar 0) h) .default)
    rw_ "a + 5 as n + 2" (← mkEq fa b) (mkConst ``f_lit)
    let before ← getMCtx
    let m ← mkAppM ``f_lit #[mkNatAdd a (mkNatLit 5)]
    report "mkAppM" before [("the term", m)]
