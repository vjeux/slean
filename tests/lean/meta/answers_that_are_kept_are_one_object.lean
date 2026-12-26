import Lean
/-!
spec 027 FR47. Each kind of question asked for one term, for it again, for an equal one of other objects, and for the first again: which
answers are one object, and is a part of the answer the question's? An answer that `Meta` keeps is one object: whoever asks again gets it.
(Not here: `whnf` and `unfoldDefinition?` of a definition, which official Lean answers from a cache from 4.37.0 on and slean doesn't. And a
theorem that's made for a constant alone: it has no variable, and slean hands back the one that it made before, where Lean makes another.)
-/
open Lean Meta
set_option Elab.async false
unsafe def sameImpl (a b : Expr) : Bool := ptrEq a b
@[implemented_by sameImpl] opaque same (a b : Expr) : Bool
partial def again : Expr → Expr
  | .app f a => .app (again f) (again a)
  | .forallE n d b i => .forallE n (again d) (again b) i
  | .lam n d b i => .lam n (again d) (again b) i
  | .letE n t v b i => .letE n (again t) (again v) (again b) i
  | .proj s i x => .proj s i (again x)
  | .mdata d x => .mdata d (again x)
  | .const n us => .const n (us.map id)
  | .lit (.natVal n) => .lit (.natVal n)
  | .lit (.strVal n) => .lit (.strVal n)
  | .fvar x => .fvar ⟨x.name⟩
  | .mvar x => .mvar ⟨x.name⟩
  | e => e
class C (α : Type) where x : Nat
instance listInst [C α] : C (List α) := ⟨0⟩
instance prodInst [C α] [C β] : C (α × β) := ⟨0⟩
instance natInst : C Nat := ⟨0⟩
def c (α : Expr) := mkApp (mkConst ``C) α
def list (α : Expr) := mkApp (mkConst ``List [0]) α
def prod (α β : Expr) := mkApp2 (mkConst ``Prod [0, 0]) α β
def nat := mkConst ``Nat
def pair (_ : Type) (n : Nat) : Nat × Nat := (n, n + 1)
@[reducible] def rpair (_ : Type) (n : Nat) : Nat × Nat := (n, n + 1)
structure S (α : Type) where
  a : List α
  b : a = a
def eq (t a b : Expr) := mkApp3 (mkConst ``Eq [1]) t a b
theorem plus_zero (n : Nat) : n + 0 = n := rfl

/-- `f`'s answers for `e`, `e` again, and `again e`: the pairs that are one object; and whether a part that `at` finds is `e`'s. -/
def thrice (what : String) (e : Expr) (f : Expr → MetaM Expr) (part : Option ((Expr → Expr) × (Expr → Expr)) := none) : MetaM Unit := do
  let a ← f e
  let b ← f e
  let d ← f (again e)
  let g ← f e
  let mut line := s!"{what}: {same a b} {same a d} {same b g}"
  if let some (p, q) := part then line := line ++ s!"; its part {same (p a) (q e)} {same (p b) (q e)} {same (p g) (q e)}"
  IO.println line

run_meta withLocalDeclsDND #[(`α, mkSort 1), (`β, mkSort 1), (`n, nat)] fun xs => do
  let #[α, β, n] := xs | unreachable!
  withLocalDecl `i .instImplicit (c α) fun i => withLocalDecl `j .instImplicit (c β) fun j => do
  let _ := (i, j)
  let q := list (prod α β)
  thrice "synthInstance, from the context" (c α) synthInstance
  thrice "synthInstance, one step" (c (list α)) synthInstance (some (fun x => x.appFn!.appArg!, fun x => x.appArg!.appArg!))
  thrice "synthInstance, three steps" (c q) synthInstance (some (fun x => x.appFn!.appArg!, fun x => x.appArg!.appArg!))
  thrice "synthInstance, no variable" (c (list (prod nat nat))) synthInstance (some (fun x => x.appFn!.appArg!, fun x => x.appArg!.appArg!))
  thrice "synthInstance?" (c (prod q α)) fun e => return (← synthInstance? e).get!
  thrice "trySynthInstance" (c (prod α q)) fun e => return (← trySynthInstance e).toOption.get!
  thrice "synthInstance, reducible" (c (prod β q)) fun e => withReducible (synthInstance e)
  thrice "synthInstance with a metavariable" (c (list β)) fun e => do
    let m ← mkFreshExprMVar (mkSort 1); m.mvarId!.assign e.appArg!.appArg!; synthInstance (c (list m))
  thrice "synthPending" (c (prod q q)) fun e => do
    let m ← mkFreshExprMVar e .synthetic
    discard <| isDefEq (mkApp2 (mkConst ``C.x) e.appArg! m) (mkNatLit 0); instantiateMVars m
  thrice "synthPending, then synthInstance" (c (prod q β)) fun e => do
    let m ← mkFreshExprMVar e .synthetic
    discard <| isDefEq (mkApp2 (mkConst ``C.x) e.appArg! m) (mkNatLit 0); synthInstance e
  thrice "mkAppOptM's instance" q fun e => return (← mkAppOptM ``C.x #[some e, none]).appArg!
  thrice "mkAppM's instance" (mkApp (mkConst ``List.nil [0]) (prod q α)) fun e => do
    return (← withLocalDeclD `z (.forallE `t (mkSort 1) (.forallE `i (c (.bvar 0)) (.forallE `x (.bvar 1) nat .default) .instImplicit) .implicit) fun z => mkAppM' z #[e]).appFn!.appArg!
  -- types
  thrice "inferType of a constant" (mkConst ``pair) inferType
  thrice "inferType of a variable" n inferType
  thrice "inferType of an application" (mkApp2 (mkConst ``pair) α n) inferType
  thrice "inferType, a dependent one" (mkApp (mkConst ``List.nil [0]) q) inferType (some (fun x => x.appArg!, fun x => x.appArg!))
  withLocalDeclD `k (.forallE `γ (mkSort 1) (.forallE `_h (eq (list (.bvar 0)) (mkApp (mkConst ``List.nil [0]) (.bvar 0)) (mkApp (mkConst ``List.nil [0]) (.bvar 0))) (list (.bvar 1)) .default) .default) fun k => do
    thrice "inferType, an instantiated one" (.app k q) inferType (some (fun x => x.bindingBody!.appArg!, fun x => x.appArg!))
    thrice "inferType, reducible" (.app k (prod q q)) (withReducible <| inferType ·) (some (fun x => x.bindingBody!.appArg!, fun x => x.appArg!))
    thrice "the domain of a type" (.app k (prod q α)) (fun e => return (← inferType e).bindingDomain!)
  thrice "inferType of a fun" (.lam `x q (.bvar 0) .default) inferType (some (fun x => x.bindingDomain!, fun x => x.bindingDomain!))
  thrice "inferType of a ∀" (.forallE `x q (list q) .default) inferType
  thrice "inferType of a projection" (.proj ``Prod 0 (mkApp2 (mkConst ``pair) α n)) inferType
  thrice "getLevel" (.forallE `x q (list q) .default) fun e => return .sort (← getLevel e)
  -- reductions
  let applied := mkApp2 (mkConst ``pair) q n
  thrice "whnf, no variable" (mkApp2 (mkConst ``pair) nat (mkNatLit 7)) whnf (some (fun x => x.appFn!.appArg!, fun x => x.appArg!))
  thrice "whnf of it, as it is" (list q) whnf
  thrice "whnfCore, beta" (.app (.lam `x (mkSort 1) (list (.bvar 0)) .default) q) whnfCore (some (fun x => x.appArg!, fun x => x.appArg!))
  thrice "whnfCore, a projection" (.proj ``Prod 0 (mkApp4 (mkConst ``Prod.mk [0, 0]) nat nat n n)) whnfCore
  thrice "delta?" applied (fun e => return (← delta? e).get!)
  thrice "reduce" applied (fun e => reduce e) (some (fun x => x.appFn!.appArg!, fun x => x.appArg!))
  -- simp
  let ctx ← Simp.mkContext (simpTheorems := #[← ({} : SimpTheorems).addConst ``plus_zero]) (congrTheorems := ← getSimpCongrTheorems)
  let plus (a b : Expr) := mkApp6 (mkConst ``HAdd.hAdd [0, 0, 0]) nat nat nat (mkApp2 (mkConst ``instHAdd [0]) nat (mkConst ``instAddNat)) a b
  let z := mkNatLit 0
  thrice "simp" (eq nat (plus n z) (plus (plus n z) z)) (fun e => return (← simp e ctx).1.expr)
  thrice "simp, its proof" (eq nat (plus n z) n) (fun e => return ((← simp e ctx).1.proof?).getD (mkConst `none))
  thrice "simp, nothing to do" (eq (mkSort 1) q (list q)) (fun e => return (← simp e ctx).1.expr)
  thrice "dsimp" (eq nat (plus n z) n) (fun e => return (← dsimp e ctx).1)
  -- made terms
  thrice "mkEqRefl" n mkEqRefl
  thrice "mkEq" n (mkEq · n) (some (fun x => x.appFn!.appArg!, id))
  thrice "mkCongrSimp?" (.app (mkConst ``C.x) α) (fun e => return ((← mkCongrSimp? e).map (·.proof)).getD (mkConst `none))
  thrice "mkHCongr" (.app (mkConst ``pair) α) (fun e => return (← mkHCongr e).proof)
  thrice "instantiateMVars, nothing to do" (list q) instantiateMVars
  thrice "abstractMVars" (list q) (fun e => return (← abstractMVars e).expr)
  thrice "mkLambdaFVars" (eq nat n n) (fun e => mkLambdaFVars #[n] e)
