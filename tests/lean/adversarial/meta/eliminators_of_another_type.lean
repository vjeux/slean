module
public meta import Lean
import all Lean.Meta.Constructions.CasesOnSameCtor
import all Lean.Meta.Constructions.CtorElim
/-!
spec 002 FR36: the eliminators `T.casesOnSameCtor`, `T.ctorElimType`, `T.ctorElim` and `T.c.elim`, where `T.casesOn` is a constant of another type or without
universe levels, or `T` no inductive type: Lean reports a panic and throws, or goes on with a default.
-/
open Lean Meta
meta section
def say (what : String) (x : MetaM String) : MetaM Unit := do
  let r ← try withoutModifyingEnv x catch e => pure s!"error: {repr (← e.toMessageData.toString)}"
  IO.println s!"{what}: {r}"
def nat := mkConst ``Nat
/-- the first `n` binders of a type, or all but the last, or with more of them -/
def cutAt : Nat → Expr → Expr
  | 0, _ => mkSort 0
  | n+1, .forallE x d b i => .forallE x d (cutAt n b) i
  | _, e => e
def more (e : Expr) : Expr → Expr
  | .forallE x d b i => .forallE x d (more e b) i
  | _ => e
/-- the types that the constructions are for: one of two constructors, one with fields, one of one constructor, one with a parameter and an index -/
def types : List (Name × Nat × Expr × List Constructor) :=
  let s := mkSort 1
  [(`T, 0, s, [{ name := `T.a, type := mkConst `T }, { name := `T.b, type := mkConst `T }]),
   (`F, 0, s, [{ name := `F.a, type := .forallE `n nat (mkConst `F) .default }, { name := `F.b, type := .forallE `f (mkConst `F) (.forallE `n nat (mkConst `F) .default) .default }]),
   (`U, 0, s, [{ name := `U.u, type := .forallE `n nat (mkConst `U) .default }]),
   (`V, 1, .forallE `α s (.forallE `n nat s .default) .default, [{ name := `V.a, type := .forallE `α s (mkApp2 (mkConst `V) (.bvar 0) (mkRawNatLit 0)) .default },
      { name := `V.b, type := .forallE `α s (.forallE `n nat (.forallE `x (.bvar 1) (mkApp2 (mkConst `V) (.bvar 2) (.bvar 1)) .default) .default) .default }])]
def constant (n : Name) (us : List Name) (t : Expr) : MetaM Unit :=
  addDecl (.axiomDecl { name := n, levelParams := us, type := t, isUnsafe := false })
def ran (x : MetaM Unit) (made : List Name) : MetaM String := do
  x
  let mut r := "done"
  for n in made do
    if let some c := (← getEnv).find? n then r := r ++ s!"\n  {n} {c.levelParams}: {c.type}\n    := {c.value?.getD (.const .anonymous [])}"
  return r
run_meta do
  for (ty, ps, t, cs) in types do
    addDecl (.inductDecl [] ps [{ name := ty, type := t, ctors := cs }] false)
    let made := cs.map fun c => c.name ++ `elim
    let good ← withoutModifyingEnv do mkCasesOn ty; return (← getConstInfo (ty ++ `casesOn))
    let idx ← withoutModifyingEnv do
      mkCasesOn ty; mkCtorIdx ty
      return ((← getEnv).find? (ty ++ `ctorIdx)).map (·.type)
    let u := mkLevelParam `u
    let shapes : List (String × List Name × Expr) := [("as it is", good.levelParams, good.type), ("no levels", [], good.type.instantiateLevelParams good.levelParams [1]), ("two levels", `v :: good.levelParams, good.type), ("a type", [`u], nat), ("a sort", [`u], mkSort u),
      ("a function", [`u], .forallE `m (mkSort u) (mkSort u) .default), ("one binder", [`u], cutAt 1 good.type), ("two binders", [`u], cutAt 2 good.type), ("three binders", [`u], cutAt 3 good.type), ("four binders", [`u], cutAt 4 good.type), ("more", [`u], more (.forallE `x nat nat .default) good.type)]
    for (s, us, c) in shapes do for withIdx in [true, false] do
      let within (x : MetaM String) : MetaM String := do
        constant (ty ++ `casesOn) us c
        if withIdx then if let some i := idx then constant (ty ++ `ctorIdx) [] i
        x
      say s!"{ty}, {s}, {withIdx}: mkCasesOnSameCtorHet" (within (ran (mkCasesOnSameCtorHet (ty ++ `het) ty) [ty ++ `het]))
      say s!"{ty}, {s}, {withIdx}: mkCasesOnSameCtor" (within (ran (mkCasesOnSameCtor (ty ++ `same) ty) [ty ++ `same, ty ++ `same ++ `het]))
      say s!"{ty}, {s}, {withIdx}: mkCtorElim" (within (ran (mkCtorElim ty) ([ty ++ `ctorElimType, ty ++ `ctorElim] ++ made)))
      say s!"{ty}, {s}, {withIdx}: both" (within (ran (do mkCtorElim ty; mkCasesOnSameCtor (ty ++ `same) ty) [ty ++ `same, ty ++ `same ++ `het]))
  for n in [``Nat.add, ``Nat.zero, ``Nat, ``Eq, ``False, ``True, ``Unit, ``Empty, `no.such, .anonymous] do
    say s!"{n}: mkCasesOnSameCtorHet" (ran (mkCasesOnSameCtorHet `het n) [`het])
    say s!"{n}: mkCasesOnSameCtor" (ran (mkCasesOnSameCtor `same n) [`same])
    say s!"{n}: mkCtorElim" (ran (mkCtorElim n) [])
/-! The levels of a lookup table, and what's lifted -/
run_meta do
  let u := mkLevelParam `u; let v := mkLevelParam `v
  for (l : Level) in [0, 1, u, .max u v, .max (.max u v) 1, .max u (.max v (.max 1 u)), .imax u v, .succ (.max u v), .max (.max (.max u 1) v) (.max 2 u)] do IO.println s!"{l}: {reassocMax l}"
  let up (e : Expr) (us := [1, 1]) := mkApp (mkConst ``PULift us) e
  for (s, es) in [("none", #[]), ("Nat", #[nat]), ("Nat, Prop", #[nat, mkSort 0]), ("0", #[mkRawNatLit 0]), ("Nat, 0", #[nat, mkRawNatLit 0]), ("Type 3, Nat, Type", #[mkSort 4, nat, mkSort 1])] do
    say s!"maxLevels {s}" (return s!"{← maxLevels es}")
    say s!"mkNatLookupTableLifting {s}" (return s!"{← mkNatLookupTableLifting (mkRawNatLit 0) es}")
    for e in es do say s!"mkPULift {e}" (return s!"{← mkPULift 1 e}")
  for (s, e) in [("Nat", nat), ("PULift Nat", up nat), ("PULift", mkConst ``PULift [1, 1]), ("PULift, no levels", up nat []), ("0", mkRawNatLit 0), ("PULift 0", up (mkRawNatLit 0))] do
    say s!"withMkPULiftUp {s}" (return s!"{← withMkPULiftUp e (fun t => return mkApp (mkConst `f) t)}")
    withLocalDeclD `x e fun x => say s!"mkPULiftDown {s}" (return s!"{(← mkPULiftDown x).replaceFVar x (mkConst `x)}")
end
