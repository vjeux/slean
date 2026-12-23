import Lean
open Lean Meta
/-! spec 023 FR113: `abstractMVars` of terms with metavariables of each kind (natural, with a value, of an outer
depth, delayed, in another's type, in universes, under binders and metadata), with and without universes; and what it
leaves behind: the values it put in, and the names it took. -/

partial def level (ls : Array Level) (u : Level) : Level :=
  match u with
  | .mvar _ => .param (.num `L ((ls.idxOf? u).getD 99))
  | .succ u => .succ (level ls u)
  | .max u v => .max (level ls u) (level ls v)
  | .imax u v => .imax (level ls u) (level ls v)
  | _ => u

/-- `e` with the metavariables that stay named by their place in `ms` and `ls`. -/
def shown (ls : Array Level) (ms : Array Expr) (e : Expr) : String :=
  toString <| e.replace fun
    | m@(.mvar _) => some (mkConst (.num `M ((ms.idxOf? m).getD 99)))
    | .sort u => some (.sort (level ls u))
    | .const c us => some (.const c (us.map (level ls)))
    | .fvar _ => some (mkConst `x)
    | _ => none

def ask (what : String) (ls : Array Level) (ms : Array Expr) (e : Expr) : MetaM Unit := do
  for levels in [true, false] do
    let s ← saveState
    let before := (← getNGen).idx
    let r ← abstractMVars e levels
    let shown := shown ls ms
    IO.println s!"{what} {levels}: {r.paramNames} {r.mvars.map shown} {shown r.expr} ({(← getNGen).idx - before} names)"
    for m in ms do
      let some v ← getExprMVarAssignment? m.mvarId! | continue
      if s.meta.mctx.getExprAssignmentCore? m.mvarId! != some v then
        IO.println s!"  {shown m} := {shown v}"
    let (xs, bis, e') ← openAbstractMVarsResult r
    IO.println s!"  {xs.size} {bis.map (·.toUInt64)} {(← instantiateMVars e').hasExprMVar}"
    s.restore

run_meta do
  let nat := mkConst ``Nat
  let u ← mkFreshLevelMVar
  let v ← mkFreshLevelMVar
  let w ← mkFreshLevelMVar
  assignLevelMVar w.mvarId! (mkLevelMax u (mkLevelSucc v))
  let ls := #[u, v, w]
  let a ← mkFreshExprMVar nat (userName := `a)
  let b ← mkFreshExprMVar nat
  let c ← mkFreshExprMVar (mkApp (mkConst ``Fin) b) (userName := `c)
  let α ← mkFreshExprMVar (mkSort (.succ u)) (userName := `α)
  let x ← mkFreshExprMVar α
  let d ← mkFreshExprMVar nat
  d.mvarId!.assign (mkNatAdd a b)
  let f ← mkFreshExprMVar (← mkArrow nat nat) (userName := `f)
  f.mvarId!.assign (.lam `y nat (mkNatAdd (.bvar 0) d) .default)
  let s ← mkFreshExprSyntheticOpaqueMVar nat `tag.s
  let ty ← mkFreshTypeMVar (userName := `ty)
  let y ← mkFreshExprMVar ty
  let α' ← mkFreshExprMVar (mkSort 1)
  let r ← mkFreshExprMVar (mkApp (.lam `X (mkSort 1) (.bvar 0) .default) α')
  let ms := #[a, b, c, α, x, d, f, s, ty, y, α', r]
  let k (e : Expr) := .mdata (KVMap.empty.insert `k (.ofNat 3)) e
  let terms : List (String × Expr) := [
    ("nothing", nat), ("a", a), ("twice", mkNatAdd a a), ("value", d), ("applied value", mkApp f b), ("types", c),
    ("order", mkNatAdd b (mkApp (.lam `z nat (.bvar 0) .default) a)),
    ("universes", mkApp (mkConst ``List [u]) α), ("both", mkApp2 (mkConst ``List.cons [u]) α x),
    ("level value", mkSort w), ("levels", mkConst ``Prod.mk [mkLevelMax u v, mkLevelIMax v (.succ u)]),
    ("max of itself", mkSort (mkLevelMax u u)), ("max", mkSort (.max (.succ v) (.max v w))), ("imax", mkSort (.imax u (.imax v v))),
    ("lambda", .lam `z (mkApp (mkConst ``Fin) b) (mkApp f (mkNatAdd a d)) .implicit),
    ("pi", .forallE `z (mkApp (mkConst ``Fin) a) (.app (mkConst ``Fin) b) .strictImplicit),
    ("let", .letE `z nat a (mkNatAdd (.bvar 0) b) false), ("have", .letE `z nat a (mkNatAdd (.bvar 0) b) true),
    ("mdata", k (mkNatAdd (k a) b)), ("proj", .proj ``Prod 1 (k x)), ("opaque", mkNatAdd s a), ("type of a type", y),
    ("type to reduce", r),
    ("beta", mkApp2 (.lam `g (.forallE `_ nat nat .default) (.app (.bvar 0) a) .default) (.lam `_ nat b .default) c)]
  for (what, e) in terms do ask what ls ms e
  -- under a deeper context what was there before stays
  withNewMCtxDepth do
    let a' ← mkFreshExprMVar nat (userName := `a')
    let u' ← mkFreshLevelMVar
    let ls := ls.push u'
    let ms := ms.push a'
    ask "deep" ls ms (mkNatAdd a' (mkNatAdd d c))
    ask "deep levels" ls ms (mkConst ``Prod.mk [mkLevelMax u u', mkLevelIMax u' w])
    ask "deep type" ls ms (← mkFreshExprMVar (mkApp (mkConst ``Fin) (mkNatAdd a' a)) (userName := `t))
  -- a delayed assignment, with and without its value
  let g ← mkFreshExprSyntheticOpaqueMVar (← mkArrow nat nat) `g
  let (z, h) ← g.mvarId!.intro `z
  let ms := ms.push g |>.push (.mvar h)
  ask "delayed" ls ms (mkApp g a)
  h.withContext do h.assign (mkNatAdd (.fvar z) b)
  ask "delayed with its value" ls ms (mkApp g a)
  -- shared parts of a large term
  let mut e := mkNatAdd a b
  for _ in [0:14] do e := mkNatAdd e e
  let r ← abstractMVars e
  IO.println s!"{r.mvars.size} {r.expr.sizeWithoutSharing} {r.expr.hash}"

/-! Metavariables that nobody declared: Lean panics and goes on. -/
run_meta do
  let twice (e : Expr) := mkNatAdd e e
  -- (Lean panics each time it meets one: a shared one too)
  for e in [Expr.mvar ⟨`nobody⟩, mkSort (.mvar ⟨`nobody⟩), mkApp (.mvar ⟨`nobody⟩) (mkNatLit 1),
      twice (twice (mkApp (.mvar ⟨`nobody⟩) (mkNatLit 1))), twice (mkApp (.const `f [.mvar ⟨`nobody⟩]) (mkNatLit 1))] do
    let r ← abstractMVars e
    IO.println s!"{r.paramNames} {r.mvars} {r.expr}"
    withNewMCtxDepth do
      let r ← abstractMVars e
      IO.println s!"{r.paramNames} {r.mvars} {r.expr}"
