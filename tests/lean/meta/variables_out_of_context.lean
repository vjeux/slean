import Lean
/-!
spec 027 FR55: questions to `Meta` about terms whose variables the current local context doesn't have, as a tactic asks them that
forgets `withContext`. Lean throws "unknown free variable" at the first look at such a variable, and also for the type of a
compound term that nobody asked for in the variable's scope. 703 questions on terms of 19 kinds.
-/
open Lean Meta Elab

/-- `s` without the numbers of variables and metavariables. -/
def blur (s : String) : String :=
  ["_fvar.", "_uniq.", "_mvar.", "?m.", "?u."].foldl (init := s) fun s tag =>
    let ps := s.splitOn tag
    tag.intercalate (ps.head! :: ps.tail!.map fun p => (p.dropWhile Char.isDigit).toString)

def ask {α : Type} [ToMessageData α] (n : String) (x : MetaM α) : MetaM Unit := do
  let s ← saveState
  let r ← try let a ← x; pure m!"{a}" catch e => pure m!"throws {e.toMessageData}"
  s.restore
  let text ← (← addMessageContext r).toString
  IO.println s!"{n} ⟹ {blur text}"
run_meta do
  let nat := mkConst ``Nat
  let u := Level.one
  let arrow ← mkArrow nat nat
  withLocalDeclD `x nat fun x => withLocalDeclD `f arrow fun f => withLocalDeclD `p (mkSort .zero) fun p =>
  withLocalDeclD `t (mkSort u) fun t => withLetDecl `z nat (mkNatLit 3) fun z => withLocalDeclD `s (mkApp2 (mkConst ``Prod [.zero, .zero]) nat nat) fun s => do
    let one := mkNatLit 1
    let terms := #[("x", x), ("f x", mkApp f x), ("f (f x)", mkApp f (mkApp f x)), ("x + 1", ← mkAdd x one), ("1 + 1 = x", ← mkEq (← mkAdd one one) x), ("z", z), ("z + 1", ← mkAdd z one),
      ("p", p), ("fun y => x", .lam `y nat x .default), ("∀ y, f y = x", .forallE `y nat (← mkEq (mkApp f (.bvar 0)) x) .default), ("s.1", .proj ``Prod 0 s), ("Prod.fst s", ← mkAppM ``Prod.fst #[s]),
      ("(fun y => y) x", .app (.lam `y nat (.bvar 0) .default) x), ("let y := x; y", .letE `y nat x (.bvar 0) false), ("t", t), ("Nat.succ x", mkApp (mkConst ``Nat.succ) x),
      ("match", ← mkAppM ``ite #[← mkEq x one, one, x]), ("id x", ← mkAppM ``id #[x]), ("Nat.rec", mkApp4 (mkConst ``Nat.rec [Level.one]) (.lam `y nat nat .default) one (.lam `y nat (.lam `i nat (.bvar 0) .default) .default) x)]
    withLCtx {} #[] do
      for (n, e) in terms do
        ask s!"whnf {n}" (whnf e)
        ask s!"whnfR {n}" (whnfR e)
        ask s!"whnfCore {n}" (whnfCore e)
        ask s!"inferType {n}" (inferType e)
        ask s!"reduce {n}" (reduce e)
        ask s!"isProp {n}" (return (← isProp e))
        ask s!"isType {n}" (return (← isType e))
        ask s!"isProof {n}" (return (← isProof e))
        ask s!"check {n}" (check e)
        ask s!"isTypeCorrect {n}" (isTypeCorrect e)
        ask s!"{n} =?= itself" (isDefEq e e)
        ask s!"{n} =?= 1" (isDefEq e one)
        ask s!"1 =?= {n}" (isDefEq one e)
        ask s!"{n} =?= x" (isDefEq e x)
        ask s!"{n} =?= f x" (isDefEq e (mkApp f x))
        ask s!"?m =?= {n}" (do isDefEq (← mkFreshExprMVar none) e)
        ask s!"?m : Nat =?= {n}" (do isDefEq (← mkFreshExprMVar nat) e)
        ask s!"telescope {n}" (forallTelescopeReducing e fun xs b => return m!"{xs} {b}")
        ask s!"bounded {n}" (forallBoundedTelescope e (some 1) fun xs b => return m!"{xs} {b}")
        ask s!"lambda {n}" (lambdaTelescope e fun xs b => return m!"{xs} {b}")
        ask s!"synth Inhabited {n}" (do return (← synthInstance? (mkApp (mkConst ``Inhabited [Level.one]) e)).isSome)
        ask s!"synth Decidable {n}" (do return (← synthInstance? (mkApp (mkConst ``Decidable) e)).isSome)
        ask s!"simp {n}" (do let (r, _) ← Meta.simp e (← Simp.mkContext (simpTheorems := #[← getSimpTheorems])); return r.expr)
        ask s!"dsimp {n}" (do let (r, _) ← Meta.dsimp e (← Simp.mkContext (simpTheorems := #[← getSimpTheorems])); return r)
        ask s!"decLevel {n}" (do return m!"{← getLevel e}")
        ask s!"unfold {n}" (do return m!"{← unfoldDefinition? e}")
        ask s!"evalNat {n}" (do return m!"{← Meta.evalNat e}")
        ask s!"isClass {n}" (do return m!"{← isClass? e}")
        ask s!"mkAppM {n}" (mkAppM ``Nat.add #[e, one])
        ask s!"mkEq {n}" (mkEq e e)
        ask s!"mkLambda {n}" (mkLambdaFVars #[] e)
        ask s!"abstract {n}" (return (← abstractMVars e).expr)
        ask s!"kabstract {n}" (kabstract (mkApp f x) e)
        ask s!"ppExpr {n}" (return m!"{← ppExpr e}")
        ask s!"funInfo {n}" (return m!"{(← getFunInfo e).paramInfo.size}")
        ask s!"zetaReduce {n}" (Meta.zetaReduce e)
        ask s!"instMVars {n}" (instantiateMVars e)

