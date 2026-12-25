import Lean
/-!
spec 002 FR36: metavariables that the context doesn't declare. Some of `Meta`'s functions throw, others report a panic and go on with a declaration at depth 0,
which can be assigned at that depth.
-/
open Lean Meta
def say (what : String) (x : MetaM String) : MetaM Unit := do
  let s ← saveState
  let r ← try x catch e => pure s!"error: {repr (← e.toMessageData.toString)}"
  IO.println s!"{what}: {r}"
  s.restore
/-- what a metavariable's own names are written as, whatever they are here -/
def show' (e : Expr) : MetaM String := do
  let mut m : NameMap Nat := {}
  let mut r := e
  for v in (← getMVars e) do
    if v.name != `nowhere then m := m.insert v.name m.size
  for (n, i) in m.toList do r := r.replace fun | .mvar ⟨k⟩ => if k == n then some (.mvar ⟨.num `made i⟩) else none | _ => none
  return s!"{r}"
run_meta do
  let nat := mkConst ``Nat
  let nn ← mkArrow nat nat
  withLocalDeclD `x nat fun x => withLocalDeclD `f nn fun f => withLetDecl `y nat x fun y => do
    let u : Expr := .mvar ⟨`nowhere⟩
    let known ← mkFreshExprMVar nat
    let lu : Level := .mvar ⟨`noLevel⟩
    let terms : List (String × Expr) := [("?u", u), ("?u x", mkApp u x), ("succ ?u", mkApp (mkConst ``Nat.succ) u), ("f ?u", mkApp f u), ("fun a => ?u", .lam `a nat u .default), ("∀ a, ?u", .forallE `a nat u .default), ("let a := ?u; a", .letE `a nat u (.bvar 0) false),
      ("?u = x", mkApp3 (mkConst ``Eq [1]) nat u x), ("?k", known), ("f ?k", mkApp f known), ("x", x), ("y", y), ("?u.1", .proj ``Prod 0 u), ("md ?u", .mdata {} u), ("id.{?l}", mkConst ``id [lu]), ("Sort ?l", mkSort lu), ("(fun a => a) ?u", mkApp (.lam `a nat (.bvar 0) .default) u), ("f", f), ("@id ?u x", mkApp2 (mkConst ``id [1]) u x)]
    for (s, a) in terms do
      say s!"whnf {s}" (do show' (← whnf a))
      say s!"whnfR {s}" (do show' (← whnfR a))
      say s!"whnfCore {s}" (do show' (← whnfCore a))
      say s!"inferType {s}" (do show' (← inferType a))
      say s!"isProp {s}" (return s!"{← isProp a}")
      say s!"isProof {s}" (return s!"{← isProof a}")
      say s!"isType {s}" (return s!"{← isType a}")
      say s!"isTypeFormer {s}" (return s!"{← isTypeFormer a}")
      say s!"reduce {s}" (do show' (← reduce a))
      say s!"instantiateMVars {s}" (do show' (← instantiateMVars a))
      say s!"hasAssignableMVar {s}" (return s!"{← hasAssignableMVar a}")
      say s!"hasAssignableMVar, deeper {s}" (withNewMCtxDepth do return s!"{← hasAssignableMVar a}")
      say s!"abstractMVars {s}" (do let r ← abstractMVars a; return s!"{r.paramNames.size} {r.mvars} {← show' r.expr}")
      say s!"abstractMVars, deeper {s}" (withNewMCtxDepth do let r ← abstractMVars a; return s!"{r.paramNames.size} {r.mvars} {← show' r.expr}")
      say s!"getLevel {s}" (return s!"{← getLevel a}")
      say s!"check {s}" (do check a; return "ok")
      say s!"dsimp {s}" (do let (r, _) ← dsimp a (← Simp.mkContext); show' r)
      say s!"simp {s}" (do let (r, _) ← simp a (← Simp.mkContext); show' r.expr)
      say s!"synthInstance? {s}" (return s!"{← synthInstance? a}")
      say s!"synthInstance? Inhabited {s}" (return s!"{← synthInstance? (mkApp (mkConst ``Inhabited [1]) a)}")
      say s!"mkEqRefl {s}" (do show' (← mkEqRefl a))
      say s!"mkEqSymm {s}" (do show' (← mkEqSymm a))
      say s!"mkAppM succ {s}" (do show' (← mkAppM ``Nat.succ #[a]))
      say s!"mkAppM id {s}" (do show' (← mkAppM ``id #[a]))
      say s!"mkAppOptM id {s}" (do show' (← mkAppOptM ``id #[none, some a]))
      say s!"mkLambdaFVars x {s}" (do show' (← mkLambdaFVars #[x] a))
      say s!"mkForallFVars y {s}" (do show' (← mkForallFVars #[y] a))
      say s!"mkLetFVars y {s}" (do show' (← mkLetFVars #[y] a))
      say s!"mkLambdaFVars it {s}" (do show' (← mkLambdaFVars #[a] x))
      say s!"exprDependsOn {s}" (return s!"{← exprDependsOn a x.fvarId!}")
      say s!"instantiateForall {s}" (do show' (← instantiateForall a #[x]))
      say s!"forallMetaTelescope {s}" (do let (xs, _, b) ← forallMetaTelescope a; return s!"{xs.size} {← show' b}")
      say s!"unfoldDefinition? {s}" (return s!"{← unfoldDefinition? a}")
      say s!"getMVars {s}" (return s!"{(← getMVars a).size}")
      say s!"ppExpr {s}" (return s!"{← ppExpr a}")
      say s!"transform {s}" (do show' (← Meta.transform a))
      say s!"isDefEqStuck {s}" (withNewMCtxDepth do return s!"{← isDefEq a x}")
      for (t, b) in terms do
        say s!"isDefEq {s}, {t}" (do let r ← isDefEq a b; return s!"{r} {← show' (← instantiateMVars a)}")
        say s!"kabstract {s}, {t}" (do show' (← kabstract a b))
      let g ← mkFreshExprMVar (mkConst ``True)
      say s!"assign {s}" (do known.mvarId!.assign a; show' (← instantiateMVars known))
      say s!"generalize {s}" (do let (_, g) ← g.mvarId!.generalize #[{ expr := a }]; show' (← g.getType))
      say s!"revert {s}" (do let g ← (← mkFreshExprMVar a).mvarId!.intro1; show' (← g.2.getType))
      say s!"cases {s}" (do let r ← (← mkFreshExprMVar a).mvarId!.apply (mkConst ``rfl [1]); return s!"{r.length}")

/-! Under a binder type class search asks one time more -/
run_meta do
  let u : Expr := .mvar ⟨`nowhere⟩
  let nat := mkConst ``Nat
  for t in [.forallE `a nat u .default, u, mkApp u nat, .forallE `a u nat .default, .forallE `a nat (mkApp (mkConst ``Inhabited [1]) u) .default, .forallE `a nat (.forallE `b nat u .default) .default] do
    IO.println s!"-- {t}"
    let r ← try pure s!"{← synthInstance? t}" catch e => e.toMessageData.toString
    IO.println r

/-! More than once in a term: a type class question and the others report it at each place, in Lean's order -/
class C (a b : Nat) : Prop
class L.{u} (a : Sort u) : Prop
run_meta do
  let nat := mkConst ``Nat
  withLocalDeclD `x nat fun x => do
    let (u, w) : Expr × Expr := (.mvar ⟨`first⟩, .mvar ⟨`second⟩)
    let (l, k) : Level × Level := (.mvar ⟨`firstLevel⟩, .mvar ⟨`secondLevel⟩)
    let add (a b : Expr) := mkApp2 (mkConst ``Nat.add) a b
    let terms : List (String × Expr) := [("add ?u ?u", add u u), ("add ?u ?w", add u w), ("add ?w ?u", add w u), ("?u ?w", mkApp u w), ("?u ?w ?u", mkApp2 u w u), ("add (add ?u ?u) (add ?u ?u)", add (add u u) (add u u)),
      ("fun _ => ?u ?w", .lam `a nat (mkApp u w) .default), ("let _ := ?w; ?u", .letE `a u w u false), ("add ?u x", add u x)]
    for (s, a) in terms do
      say s!"synthInstance? C ({s}) ({s})" (return s!"{← synthInstance? (mkApp2 (mkConst ``C) a a)}")
      say s!"synthInstance? C ({s}) x" (return s!"{← synthInstance? (mkApp2 (mkConst ``C) a x)}")
      say s!"synthInstance?, deeper, C ({s}) ({s})" (withNewMCtxDepth do return s!"{← synthInstance? (mkApp2 (mkConst ``C) a a)}")
      say s!"mkLambdaFVars twice {s}" (return s!"{← mkLambdaFVars #[x] (add a a)}")
      say s!"hasAssignableMVar {s}" (return s!"{← hasAssignableMVar (add a a)}")
      say s!"abstractMVars {s}" (return s!"{(← abstractMVars (add a a)).mvars}")
      say s!"mkAppM {s}" (return s!"{← mkAppM ``Nat.succ #[add a a]}")
      say s!"simp {s}" (do let (r, _) ← simp (add a a) (← Simp.mkContext); return s!"{r.expr}")
      say s!"kabstract the second {s}" (return s!"{← kabstract (add a a) a (.pos [2])}")
    let sorts : List (String × Expr) := [("Sort ?l", mkSort l), ("Sort (max ?l ?k)", mkSort (.max l k)), ("Sort ?l → Sort ?l", .forallE `a (mkSort l) (mkSort l) .default), ("Sort (?l+1) → Sort (imax ?k ?l)", .forallE `a (mkSort l.succ) (mkSort (.imax k l)) .default)]
    for (s, a) in sorts do
      say s!"synthInstance? L ({s})" (return s!"{← synthInstance? (mkApp (mkConst ``L [2]) a)}")
      say s!"synthInstance? L.\{?l} ({s})" (return s!"{← synthInstance? (mkApp (mkConst ``L [l]) a)}")
      say s!"hasAssignableMVar {s}" (return s!"{← hasAssignableMVar a}")
      say s!"abstractMVars {s}" (return s!"{(← abstractMVars a).paramNames.size}")
