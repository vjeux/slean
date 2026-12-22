import Lean
/-! spec 023 FR108: metadata that slean once wrote for its own (an object of Lean's by its number): what `Meta`
gives back has it as the program made it. -/
open Lean Meta

def withData (k : Name) (v : DataValue) (e : Expr) : Expr := .mdata (KVMap.empty.insert k v) e

partial def dataOf (e : Expr) : List (List (Name × DataValue)) :=
  match e with
  | .mdata d b => d.entries :: dataOf b
  | .app f a => dataOf f ++ dataOf a
  | .lam _ t b _ | .forallE _ t b _ => dataOf t ++ dataOf b
  | .letE _ t v b _ => dataOf t ++ dataOf v ++ dataOf b
  | .proj _ _ b => dataOf b
  | _ => []

instance : Repr DataValue where
  reprPrec v _ := match v with
    | .ofNat n => s!"nat {n}"
    | .ofBool b => s!"bool {b}"
    | .ofString s => s!"string {s}"
    | .ofName n => s!"name {n}"
    | .ofInt i => s!"int {i}"
    | .ofSyntax s => s!"syntax {s}"

def show' (what : String) (e : Expr) : MetaM Unit :=
  IO.println s!"{what}: {repr (dataOf e)}"

def data : List (Name × DataValue) :=
  [(.anonymous, .ofNat 0), (.anonymous, .ofNat 1), (`_sleanKV, .ofNat 0), (`_sleanKV, .ofNat 1),
   (.anonymous, .ofInt (-5)), (`k, .ofInt 7), (`borrowed, .ofBool true)]

run_meta
  let nat := mkConst ``Nat
  let mut i := 0
  for (k, v) in data do
    let name := Name.num `d i
    i := i + 1
    addDecl <| .defnDecl { name, levelParams := [], type := nat, hints := .abbrev, safety := .safe
                           value := mkApp (mkConst ``Nat.succ) (withData k v (mkNatLit 3)) }
    show' s!"{name}, unfolded" ((← unfoldDefinition? (mkConst name)).get!)
    show' "whnfCore" (← whnfCore (.beta (.lam `x nat (mkApp (mkConst ``Nat.succ) (.bvar 0)) .default) #[withData k v (mkNatLit 3)]))
    show' "whnfR" (← whnfR (mkApp (.lam `x nat (mkApp (mkConst ``Nat.succ) (.bvar 0)) .default) (withData k v (mkNatLit 3))))
    let m ← mkFreshExprMVar nat
    discard <| isDefEq m (withData k v (mkNatLit 4))
    show' "assigned" (← instantiateMVars m)
    show' "type" (← inferType (.lam `x (withData k v nat) (.bvar 0) .default))
    let (r, _) ← Meta.dsimp (mkApp2 (mkConst ``id [1]) nat (withData k v (mkConst ``Nat.zero))) (← Simp.mkContext)
    show' "dsimp" r
