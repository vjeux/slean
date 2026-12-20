import Lean

/-! spec 023 FR84: cross-declaration type class caching for `.mvarsNoOutputParams` queries must not
persist answers containing `Lam`/`ForallE`/`LetE` binders across declarations, because
`SynthInstanceCacheKey` compares keys with `Expr.eqv` (alpha-equivalence, ignoring binder names):
otherwise an earlier declaration's `_hygCtx` hash (as in `Nobeling.Span`) or user binder name (as
in `VectorField.mlieBracketWithin_zero_right`: `x` vs `x₀`) would leak into later declarations. -/

class XCachePred {α : Type u} (P : α → Prop) where
  val : Nat := 0

instance instXCachePred {α : Type u} (P : α → Prop) : XCachePred P where
  val := 0

def useXCachePred {α : Type _} (P : α → Prop) [c : XCachePred P] : Nat := c.val

def predDecl1 {α : Type _} (a : α) : Nat := useXCachePred (· = a)
def predDecl2 {α : Type _} (a : α) : Nat := useXCachePred (· = a)

class XCacheZero (α : Type u) where
  z : α

instance instXCacheZeroPi {α : Type u} {β : α → Type v} [∀ a, XCacheZero (β a)] :
    XCacheZero (∀ a, β a) where
  z _ := XCacheZero.z

class XCacheOfNat (α : Type u) (n : Nat) where
  val : α

instance instXCacheOfNatZero (α : Type u) [XCacheZero α] : XCacheOfNat α 0 where
  val := XCacheZero.z

set_option warn.classDefReducibility false in
def piDecl1 {M : Type _} (T : M → Type _) [∀ x, XCacheZero (T x)] :
    XCacheOfNat (∀ (x : M), T x) 0 := inferInstance

set_option warn.classDefReducibility false in
def piDecl2 {M : Type _} (T : M → Type _) [∀ x, XCacheZero (T x)] :
    XCacheOfNat (∀ (x₀ : M), T x₀) 0 := inferInstance

open Lean in
partial def collectBinderNames (e : Expr) : List Name :=
  let rec go (e : Expr) (acc : List Name) : List Name :=
    let acc := match e with
      | .lam n _ _ _ | .forallE n _ _ _ | .letE n _ _ _ _ => n :: acc
      | _ => acc
    match e with
    | .app f a => go a (go f acc)
    | .lam _ d b _ | .forallE _ d b _ => go b (go d acc)
    | .letE _ t v b _ => go b (go v (go t acc))
    | .mdata _ b | .proj _ _ b => go b acc
    | _ => acc
  (go e []).reverse

open Lean in
#eval show MetaM Unit from do
  let env ← getEnv
  -- In `predDecl2`, both the explicit `(· = a)` lambda and the synthesized `instXCachePred`
  -- lambda must carry `predDecl2`'s own `_hygCtx` binder name (not `predDecl1`'s).
  let p1 := (collectBinderNames (env.find? `predDecl1).get!.value!).filter (·.hasMacroScopes)
  let p2 := (collectBinderNames (env.find? `predDecl2).get!.value!).filter (·.hasMacroScopes)
  IO.println s!"pred1_pair_eq={p1[0]! == p1[1]!}"
  IO.println s!"pred2_pair_eq={p2[0]! == p2[1]!}"
  IO.println s!"pred1_ne_pred2={p1[1]! != p2[1]!}"
  -- In `piDecl2`, `instXCacheOfNatZero`'s type argument must keep binder `x₀` (not `piDecl1`'s `x`).
  let z2 := (collectBinderNames (env.find? `piDecl2).get!.value!).filter (fun n => n == `x || n == `x₀)
  IO.println s!"piDecl2_binders={z2}"
