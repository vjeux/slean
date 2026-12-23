import Lean

/-! `acLt` (spec 027 FR66) of the same terms in both of slean's forms: as Lean's code sees them, where `acLt` is
called by name (`compiler.small`: else its body, Lean's own code, stands in its place), and as `simp` does, which keeps
a commuted term only if it's smaller. -/

open Lean Meta

set_option linter.unusedVariables false
set_option compiler.small 0

universe u v w
opaque op {α : Sort u} (a b : α) : Nat
axiom comm {α : Sort u} (a b : α) : op a b = op b a

structure S where
  x2 : Nat
  x10 : Nat
  f : Nat → Nat

opaque a.b.x2 : Nat
opaque a.b.x10 : Nat
opaque b.a : Nat
opaque g : (α : Type) → [Inhabited α] → α → Nat
opaque k (α : Sort u) (n : Nat) : Nat
instance other : Inhabited Nat := ⟨7⟩
@[reducible] def two : Nat := 2
def three : Nat := 3

/-- Whether `simp` commutes `op x y`, and what `acLt` says of the terms that it compares; `none` where `simp` does
something with `x` or `y` themselves. -/
def compare (x y : Expr) : MetaM (Option (Bool × Bool)) := do
  let e ← mkAppM ``op #[x, y]
  let e' ← mkAppM ``op #[y, x]
  let thms ← ({} : SimpTheorems).addConst ``comm
  let ctx ← Simp.mkContext (simpTheorems := #[thms])
  if x == y || (← simp x ctx).1.expr != x || (← simp y ctx).1.expr != y then return none
  let (r, _) ← simp e ctx
  return some (r.expr == e', ← acLt e' e .reduceSimpleOnly)

/-- The order of each two of `es`: `<`, `>`, or `=` for neither. -/
def orders (es : Array Expr) : MetaM Unit := do
  for mode in [ACLt.ReduceMode.none, .reduce, .reduceSimpleOnly] do
    let mut rows := #[]
    for x in es do
      let mut row := ""
      for y in es do
        let (lt, gt) := (← acLt x y mode, ← acLt y x mode)
        row := row ++ if lt && gt then "?" else if lt then "<" else if gt then ">" else "="
      rows := rows.push row
    logInfo m!"{"\n".intercalate rows.toList}"
  let mut n : Nat := 0
  let mut all : Nat := 0
  for x in es do
    for y in es do
      let some (bySimp, byName) ← compare x y | continue
      if bySimp then n := n + 1
      all := all + 1
      unless bySimp == byName do
        logError m!"simp and acLt differ: {x}, {y}: {bySimp} {byName}"
  logInfo m!"{n} of {all} commuted"

elab "#orders " ts:term,* : command => Elab.Command.liftTermElabM do
  let es ← ts.getElems.mapM fun t => do
    let e ← Elab.Term.elabTerm t none
    Elab.Term.synthesizeSyntheticMVarsNoPostponing
    instantiateMVars e
  Elab.Term.levelMVarToParam (← mkListLit (mkConst ``Nat) es.toList) |> discard
  orders es

-- Constants by name, numbers by value (2^64 and beyond too), unfolded only where reducible.
#orders Nat.zero, a.b.x2, a.b.x10, b.a, two, three, 0, 1, 2, 10, 18446744073709551615, 18446744073709551616,
  18446744073709551617, 1606938044258990275541962092341162602522202993782792835301376, Nat.succ 0, two + 1,
  "a".length, "b".length, "".length, "é".length, (S.mk 1 2 id).x2, (S.mk 1 2 id).x10

-- Instances don't count, and neither do universes; binders, `let`s and projections.
#orders g Nat 1, @g Nat other 1, @g Nat ⟨7⟩ 1, g Nat 2, g (Nat × Nat) (1, 2), k (Sort u) 1, k (Sort v) 1, k (Sort (max u v)) 1,
  k (Sort (max v u)) 1, k (Sort (imax u v)) 1, k (Sort (u + 1)) 1, k (Sort (u + 2)) 1, k Prop 1, k (Nat → Nat) 1,
  k ((n : Nat) → Fin n) 1, k ({n : Nat} → Fin n) 1, op (fun x : Nat => x + 1) (fun x => 1 + x), op (fun x y : Nat => x) (fun x y => y),
  (let x := 1; x + x), (let x := 2; x), (have x := 1; x + x), op (@S.x2) (@S.x10), op Prop Prop, op (Sort u) (Sort u)

-- Variables in the order they were declared in, whatever their names; metadata doesn't count.
run_meta
  withLocalDeclD `x10 (mkConst ``Nat) fun x => withLocalDeclD `x2 (mkConst ``Nat) fun y =>
  withLocalDeclD (.num `x2 1) (mkConst ``Nat) fun z => withLetDecl `v (mkConst ``Nat) x fun v => do
    let nat := mkConst ``Nat
    let s ← withLocalDeclD `s (mkConst ``S) fun s => mkLambdaFVars #[s] (Expr.proj ``S 1 s)
    let m ← mkFreshExprMVar nat
    let m' ← mkFreshExprMVar nat
    let l ← mkFreshLevelMVar
    let l' ← mkFreshLevelMVar
    let sorts := #[l, l', .succ l, .max l l', .imax l' l, .param `u, .param (.num `u 2), .param (.num `u 10), .param `u.a].map fun l =>
      mkApp2 (mkConst ``k [.succ l]) (.sort l) (mkNatLit 1)
    orders <| #[x, y, z, v, m, m', .mdata (KVMap.empty.insert `t true) x, mkNatAdd x y, mkNatAdd y x, mkNatAdd z m,
      mkNatAdd m z, .app (Expr.proj ``S 2 (mkApp3 (mkConst ``S.mk) x y (.lam `n nat (.bvar 0) .default))) x,
      Expr.proj ``S 1 (mkApp3 (mkConst ``S.mk) x y (.lam `n nat (.bvar 0) .default)), mkNatAdd (.mdata {} y) x,
      mkApp2 (mkConst ``k [1]) (.forallE `s (mkConst ``S) nat .instImplicit) y,
      mkApp2 (mkConst ``k [1]) (.forallE `s (mkConst ``S) nat .default) y,
      mkNatAdd (.app s (mkApp3 (mkConst ``S.mk) y x (.lam `n nat (.bvar 0) .default))) x] ++ sorts

-- The limit on heartbeats stops the comparison where stock Lean's does.
axiom sumRange (n : Nat) (f : Nat → Nat) : Nat
axiom sumRange_add (m n) (f : Nat → Nat) : sumRange (m + n) f = sumRange m f + sumRange n (f <| m + ·)

run_meta
  withLocalDeclD `x (mkConst ``Nat) fun x => do
    let mut a := x
    for i in [0:40] do a := mkNatAdd (mkNatAdd a (mkNatLit i)) (mkNatAdd x a)
    let mut b := x
    for i in [0:40] do b := mkNatAdd (mkNatAdd x b) (mkNatAdd b (mkNatLit i))
    try
      withTheReader Core.Context ({ · with maxHeartbeats := 20000 * 1000 }) <| withCurrHeartbeats do
        discard <| acLt a b .reduceSimpleOnly
    catch ex => logInfo ex.toMessageData
