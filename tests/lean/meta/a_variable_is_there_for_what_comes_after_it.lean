import Lean
/-!
spec 027 FR69: where `Meta` opens a function's parameters to say what they are, each is in the local context for the ones after it, and is a local instance if its type is a class; also where the function's information is worked out once for all
(`realizeValue`). A `have`'s variable is in the local context for the types after it. The variable that `mkNoConfusion` makes is asked whether it's an instance.

What's worked out for all takes none of the names that the question's own metavariables get.
-/
open Lean Meta

class C (n : Nat) where
  x : Nat
class D (n : Nat) where
  y : Nat

def f (n : Nat) : Nat := n
unif_hint (n : Nat) [C n] where ⊢ f n =?= n
attribute [irreducible] f

/-- `α`, for whoever finds that `f a` is `a` (where `b` is `f a`): the hint says so wherever there's an instance of `C a`. -/
@[reducible] def by' (a b : Nat) (h : a = b) (α : Type) : Type := match b, h with | _, rfl => α

def names (x : MetaM α) : MetaM (α × String) := do
  let (first, c) := ((← getNGen).idx, ← getMCtx)
  let r ← x
  let d ← getMCtx
  return (r, s!"({(← getNGen).idx - first} names, {d.mvarCounter - c.mvarCounter} and {d.lmvarCounter - c.lmvarCounter} numbers)")

/-- `∀ (n : Nat) [i : C n] (h : n = f n) {x : by' n (f n) h (D n)} (p : by' n (f n) h Prop) (q : p), Nat`, or with an `i` that says nothing. -/
def type (i : Expr → Expr) : MetaM Expr :=
  withLocalDeclD `n (mkConst ``Nat) fun n =>
  withLocalDecl `i .instImplicit (i n) fun i => do
  let fn := mkApp (mkConst ``f) n
  withLocalDeclD `h (← mkEq n fn) fun h =>
  withLocalDecl `x .implicit (mkAppN (mkConst ``by') #[n, fn, h, mkApp (mkConst ``D) n]) fun x =>
  withLocalDeclD `p (mkAppN (mkConst ``by') #[n, fn, h, mkSort 0]) fun p =>
  withLocalDeclD `q p fun q => mkForallFVars #[n, i, h, x, p, q] (mkConst ``Nat)

def inhabited : Expr := mkApp (mkConst ``Inhabited [1]) (mkConst ``Nat)
run_meta
  for (c, i) in [(`withInst, mkApp (mkConst ``C)), (`without, fun _ => inhabited)] do
    addDecl <| .axiomDecl { name := c, levelParams := [], type := ← type i, isUnsafe := false }
    -- the same, whose information is worked out once for all
    let r := c.appendAfter "Realized"
    addDecl <| .axiomDecl { name := r, levelParams := [], type := ← type i, isUnsafe := false }
    enableRealizationsForConst r

def shown (i : ParamInfo) : String :=
  s!"{if i.isProp then "a proof" else "-"}{if i.isInstance then ", an instance" else ""}{if i.isDecInst then ", decides" else ""}{if i.hasFwdDeps then ", needed" else ""} {i.backDeps}"

run_meta
  for c in [`withInst, `without] do
    let (i, n) ← names (getFunInfo (mkConst c))
    logInfo m!"{c}: {i.paramInfo.toList.map shown} {n}"
    withLocalDeclD `g (← inferType (mkConst c)) fun g => do
      let (i, n) ← names (getFunInfo g)
      logInfo m!"a variable: {i.paramInfo.toList.map shown} {n}"

-- two proofs of `p`: that they are proofs is what the function's own instance says, and no other is there. (It's `isDefEq` that asks for the information first.)
run_meta
  withLocalDeclD `n (mkConst ``Nat) fun n => do
  let fn := mkApp (mkConst ``f) n
  withLocalDeclD `i (mkApp (mkConst ``C) n) fun i => do
  withLocalDeclD `j inhabited fun j => do
  withLocalDeclD `h (← mkEq n fn) fun h => do
  withLocalDeclD `p (mkAppN (mkConst ``by') #[n, fn, h, mkSort 0]) fun p => do
  withLocalDeclD `q p fun q => withLocalDeclD `r p fun r => do
    withLCtx (← getLCtx) #[] do
      for (c, i) in [(`withInstRealized, i), (`withoutRealized, j), (`withInst, i), (`without, j)] do
        for when in ["first", "again"] do
          let x ← mkFreshExprMVar (mkAppN (mkConst ``by') #[n, fn, h, mkApp (mkConst ``D) n])
          let g := mkAppN (mkConst c) #[n, i, h, x, p]
          let (b, k) ← names <| isDefEq (mkApp g q) (mkApp g r)
          logInfo m!"{c} {when}: {b} {k}"
        logInfo m!"{(← getFunInfo (mkConst c)).paramInfo.toList.map shown}"

-- with the instance there, too: the names are those of the question's own comparisons
opaque inContext (n : Nat) (h : n = f n) (x : by' n (f n) h Nat) : Nat
run_meta
  withLocalDeclD `n (mkConst ``Nat) fun n => do
  withLocalDecl `i .instImplicit (mkApp (mkConst ``C) n) fun _ => do
  withLocalDeclD `h (← mkEq n (mkApp (mkConst ``f) n)) fun h => do
    let g := mkAppN (mkConst ``inContext) #[n, h]
    let .forallE _ t _ _ ← inferType g | return
    withLocalDeclD `x t fun x => do
      let y := mkApp (mkApp (mkConst ``id [1]) t) x
      for t in [TransparencyMode.reducible, .instances, .default] do
        for when in ["first", "again"] do
          let (b, k) ← names <| withTransparency t <| isDefEq (mkApp g x) (mkApp g y)
          logInfo m!"inContext {repr t} {when}: {b} {k}"

-- `have x := 1 + 0; have y : g x := w x; …`, where `g x` is a type by an instance of `C x` that's there for every number
run_meta
  let nat := mkConst ``Nat
  let all (t : Expr → MetaM Expr) := withLocalDeclD `k nat fun k => do mkForallFVars #[k] (← t k)
  withLocalDeclD `all (← all fun k => return mkApp (mkConst ``C) k) fun _ => do
  withLocalDeclD `H (← all fun k => mkEq k (mkApp (mkConst ``f) k)) fun H => do
  withLocalDeclD `g (← all fun k => return mkAppN (mkConst ``by') #[k, mkApp (mkConst ``f) k, mkApp H k, mkSort 0]) fun g => do
  withLocalDeclD `w (← all fun k => return mkApp g k) fun w => do
  withLocalDeclD `Q (← mkArrow nat (mkSort 0)) fun Q => do
    let x := mkBVar 0
    let one := mkApp (mkConst ``Nat.succ) (mkNatLit 0)
    let sum := mkApp6 (mkConst ``HAdd.hAdd [0, 0, 0]) nat nat nat (mkApp2 (mkConst ``instHAdd [0]) nat (mkConst ``instAddNat)) one (mkNatLit 0)
    for (what, body) in [("Q x", mkApp Q (mkBVar 1)), ("x = x", mkApp3 (mkConst ``Eq [1]) nat (mkBVar 1) (mkBVar 1))] do
      let e := Expr.letE `x nat sum (.letE `y (mkApp g x) (mkApp w x) body true) true
      let said (x : MetaM MessageData) : MetaM MessageData := do
        let (r, k) ← names <| try x catch e => return m!"error: {e.toMessageData}"
        return m!"{what}: {r} {k}"
      logInfo (← said do
        let i ← getHaveTelescopeInfo e
        return m!"{i.haveInfo.size} haves, level {i.level}, {i.haveInfo.map (·.level)}")
      for cfg in [{ zeta := false }, { zetaHave := false }, { zeta := false, zetaUnused := false }, { zeta := false, letToHave := false }, ({} : Simp.Config)] do
        let c ← Simp.mkContext cfg (simpTheorems := #[← getSimpTheorems]) (congrTheorems := ← getSimpCongrTheorems)
        logInfo (← said do
          let (r, _) ← simp e c
          return m!"{r.expr} {r.proof?.isSome}")

-- `fun P => P`, `P` of a type that says at once whether it's a class, or has to be reduced to
@[reducible] def Goal := ∀ a b : Nat, a = b
def Irreducible := ∀ a b : Nat, a = b
run_meta
  for t in [mkConst ``False, mkConst ``Goal, mkConst ``Irreducible] do
    for (a, b) in [(mkConst ``Nat.zero, mkConst ``Nat.zero), (mkNatLit 1, mkConst ``Nat.zero), (mkConst ``true, mkConst ``true), (mkConst ``true, mkConst ``false)] do
      withLocalDeclD `h (← mkEq a b) fun h => do
        let (e, k) ← names <| mkNoConfusion t h
        logInfo m!"{t}, {a} = {b}: {e} {k}"
