import Lean
/-!
spec 027 FR43, FR55: which types `Meta` remembers once the variables' scope has ended. Each of 37 questions is asked in scope
about each of 21 terms, and `isDefEq` about all pairs of them, on empty caches; then, in an empty local context, the type of
every part of the terms. Lean has the types that the question asked for, since `Meta`'s cache isn't tied to the context, and
throws `unknown free variable` for the others: so the engine must have asked for the same ones. A line says how many are
known, and has one number for all of them.
-/
open Lean Meta Elab

/-- Whether every type is printed. -/
def whole := false

partial def parts (e : Expr) (acc : Array Expr := #[]) : Array Expr :=
  if !e.hasFVar || acc.contains e then acc else
  let acc := acc.push e
  match e with
  | .app f a => parts a (parts f acc)
  | .mdata _ b | .proj _ _ b => parts b acc
  | .lam _ d _ _ | .forallE _ d _ _ => parts d acc
  | .letE _ t v _ _ => parts v (parts t acc)
  | _ => acc

structure Two where
  a : Nat
  b : Fin a
class Cls (α : Type) where
  v : α
instance : Cls Nat := ⟨0⟩
instance [Cls α] : Cls (List α) := ⟨[]⟩
def twice (n : Nat) := n + n
@[reducible] def same (α : Type) := α
theorem two_eq (n : Nat) (_h : n = n) : n + 0 = n := rfl

def run (q : String) (terms : Array (String × Expr)) (k : MetaM Unit) (x : FVarId) : MetaM Unit := do
  let s ← get
  -- a `Meta` state without caches
  set { s with cache := {} }
  let r ← try k; pure "answers" catch _ => pure "throws"
  let (known, unknown, all) ← withLCtx {} #[] do
    let mut (known, unknown, all) := (0, 0, "")
    for (n, e) in terms do
      for p in parts e do
        if p.isFVar then continue
        let t ← try pure (some s!"{← inferType p}") catch _ => pure none
        if t.isSome then known := known + 1 else unknown := unknown + 1
        all := all ++ s!"{n}: {p} : {t}\n"
    return (known, unknown, all)
  -- the numbers of variables, from the first one of the program's own
  let base := (x.name.updatePrefix .anonymous |> toString |>.toNat?).getD 0
  let parts := all.splitOn "_uniq."
  let all := parts.head! ++ String.join (parts.tail!.map fun b =>
    let d := (b.takeWhile Char.isDigit).toString
    s!"_u{(d.toNat?.getD 0) - base}" ++ (b.drop d.length).toString)
  IO.println s!"{q} | {terms.map (·.1)} {r}: {known} known, {unknown} not, {hash all}"
  if whole then IO.println all
  set s

run_meta do
  let nat := mkConst ``Nat
  let arrow ← mkArrow nat nat
  withLocalDeclD `x nat fun x => withLocalDeclD `y nat fun y => withLocalDeclD `f arrow fun f =>
  withLocalDeclD `s (mkConst ``Two) fun s => withLocalDeclD `α (mkSort 1) fun α =>
  withLocalDecl `i .instImplicit (mkApp (mkConst ``Cls) α) fun i => withLocalDeclD `l (mkApp (mkConst ``List [0]) α) fun l =>
  withLetDecl `z nat (mkApp f x) fun z => do
  withLocalDeclD `h (← mkEq x y) fun h => withLocalDeclD `p (mkSort 0) fun p => withLocalDeclD `hp p fun hp => do
    let one := mkNatLit 1
    let add ← mkAdd (mkApp f x) one
    let terms : Array (String × Expr) := #[
      ("f x", mkApp f x), ("f (f x)", mkApp f (mkApp f x)), ("add", add), ("twice", mkApp (mkConst ``twice) (mkApp f y)),
      ("proj", mkProj ``Two 0 s), ("projfn", mkApp (mkConst ``Two.b) s), ("fun", .lam `n nat (mkApp f (mkApp2 (mkConst ``Nat.add) (.bvar 0) x)) .default),
      ("all", .forallE `n nat (← mkEq (mkApp f (.bvar 0)) x) .default), ("cls", ← mkAppOptM ``Cls.v #[α, i]),
      ("list", ← mkAppM ``List.cons #[← mkAppOptM ``Cls.v #[α, i], l]), ("clsl", mkApp (mkConst ``Cls) (mkApp (mkConst ``List [0]) α)),
      ("z", ← mkAdd z x), ("eqrefl", ← mkEqRefl (mkApp f z)), ("symm", ← mkEqSymm h), ("congr", ← mkCongrArg f h),
      ("same", mkApp (mkConst ``id [1]) (mkApp (mkConst ``same) nat)), ("ite", ← mkAppM ``ite #[← mkEq x y, mkApp f x, mkApp f y]),
      ("let", .letE `u nat (mkApp f x) (mkApp f (.bvar 0)) false), ("have", .letE `u nat (mkApp f y) (mkApp f (.bvar 0)) true),
      ("thm", mkApp2 (mkConst ``two_eq) (mkApp f x) (← mkEqRefl (mkApp f x))), ("hp", mkApp2 (mkConst ``id [0]) p hp)]
    let x0 := x.fvarId!
    let one2 (n : String) (e : Expr) : MetaM Unit := do
      let t := #[(n, e)]
      run s!"nothing" t (pure ()) x0
      run s!"inferType" t (discard <| inferType e) x0
      run s!"whnf" t (discard <| whnf e) x0
      run s!"whnfR" t (discard <| whnfR e) x0
      run s!"whnfCore" t (discard <| whnfCore e) x0
      run s!"reduce" t (discard <| reduce e) x0
      run s!"isProp" t (discard <| isProp e) x0
      run s!"isType" t (discard <| isType e) x0
      run s!"isProof" t (discard <| isProof e) x0
      run s!"isTypeFormer" t (discard <| isTypeFormer e) x0
      run s!"check" t (check e) x0
      run s!"getLevel" t (discard <| getLevel e) x0
      run s!"itself" t (discard <| isDefEq e e) x0
      run s!"=?= 1" t (discard <| isDefEq e one) x0
      run s!"=?= x" t (discard <| isDefEq e x) x0
      run s!"?m" t (do discard <| isDefEq (← mkFreshExprMVar none) e) x0
      run s!"?m : _" t (do let m ← mkFreshExprMVar (← withNewMCtxDepth (inferType e)); let s ← get; set { s with cache := {} }; discard <| isDefEq m e) x0
      run s!"?m x" t (do discard <| isDefEq (mkApp (← mkFreshExprMVar (← mkArrow nat nat)) x) e) x0
      run s!"instantiateMVars" t (discard <| instantiateMVars e) x0
      run s!"mkLambdaFVars" t (discard <| mkLambdaFVars #[x] e) x0
      run s!"abstract" t (discard <| kabstract e x) x0
      run s!"kabstract f x" t (discard <| kabstract e (mkApp f x)) x0
      run s!"simp" t (do discard <| Meta.simp e (← Simp.mkContext (simpTheorems := #[← getSimpTheorems]))) x0
      run s!"simp only" t (do discard <| Meta.simp e (← Simp.mkContext (simpTheorems := #[{}]))) x0
      run s!"dsimp" t (do discard <| Meta.dsimp e (← Simp.mkContext (simpTheorems := #[← getSimpTheorems]))) x0
      run s!"synth" t (discard <| trySynthInstance e) x0
      run s!"mkAppM" t (do discard <| mkAppM ``id #[e]) x0
      run s!"mkEq" t (do discard <| mkEq e e) x0
      run s!"mkEqRefl" t (do discard <| mkEqRefl e) x0
      run s!"funInfo" t (discard <| getFunInfo e.getAppFn) x0
      run s!"congrSimp" t (discard <| mkCongrSimp? e.getAppFn) x0
      run s!"discr" t (discard <| DiscrTree.mkPath e) x0
      run s!"unfold" t (discard <| unfoldDefinition? e) x0
      run s!"zeta" t (discard <| zetaReduce e) x0
      run s!"typeCorrect" t (discard <| isTypeCorrect e) x0
      run s!"assert" t (do let g ← mkFreshExprSyntheticOpaqueMVar (mkConst ``True); discard <| g.mvarId!.assert `q (← inferType e) e) x0
      run s!"generalize" t (do let g ← mkFreshExprSyntheticOpaqueMVar (← mkEq e e); discard <| g.mvarId!.generalize #[{ expr := e }]) x0
    for (n, e) in terms do one2 n e
    -- pairs
    for (n, e) in terms do
      for (n', e') in terms do
        run s!"{n} =?= {n'}" #[(n, e), (n', e')] (discard <| isDefEq e e') x0
