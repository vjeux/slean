import Lean

/-! spec 027 FR28: Stage 4c native elaboration (`arena_elab`) preserves stock Lean's exact
`nextMacroScope` / `_hyg.<N>` numbering across:
1. type ascriptions `(e : T)` and `(· ...)` leaves inside `binop%` / `binrel%` / `unop%`,
2. out-of-order named arguments containing macros or fresh `_` binders,
3. skippable `[inst]` holes `_` before macros or fresh `_` binders (`@f _ (fun _ => ...)`, `@f _ (· + 1)`),
4. multi-identifier binder groups in `fun (a _ : A)` vs `∀ (a _ : A)`. -/

class HygDummy (α : Type) where
  val : Nat := 0

instance : HygDummy Nat := ⟨0⟩

def useHygDummy (α : Type) [HygDummy α] (f : Nat → Nat) : Nat := f 0
def mkHygPair (a : Nat → Nat) (b : Nat → Nat) : Nat := a (b 0)
def hygPair2 (_ : α) (y : Nat → Nat) : Nat := y 0

def sBinopAsc1 : Nat := hygPair2 ((1 : Nat) + 2) (fun _ => 0)
def sBinopAsc2 : Nat := hygPair2 ((1 : Nat) + (2 : Nat)) (fun _ => 0)
def sUnopAsc : Nat := hygPair2 (-(1 : Int)) (fun _ => 0)
def sUnopBinopAsc : Nat := hygPair2 (-(1 : Int) + -(2 : Int)) (fun _ => 0)
def sNamedOrder : Nat := hygPair2 (mkHygPair (b := (· + 1)) (a := (· + 2))) (fun _ => 0)
def sInstHoleFun : Nat := hygPair2 (@useHygDummy Nat _ (fun _ => 1 + 2)) (fun _ => 0)
def sInstHoleCdot : Nat := hygPair2 (@useHygDummy Nat _ (· + 1)) (fun _ => 0)
def sFunBinderGroup : Nat := hygPair2 (fun (a _ : Nat → Nat) => a 0) (fun _ => 0)
def sForallBinderGroup : Nat := hygPair2 (∀ (a _ : Nat → Nat), a 0 = 0) (fun _ => 0)
def sFunImpGroup : {α β γ : Type} → α → β → γ → Nat := fun {_ _ _} _ _ _ => 0
def sFunImpTypedGroup : {α β γ : Type} → α → β → γ → Nat := fun {_ _ _ : Type} _ _ _ => 0
def sFunStrictGroup : ⦃α β γ : Type⦄ → α → β → γ → Nat := fun ⦃_ _ _⦄ _ _ _ => 0

structure HygStructFields where
  fExp3 : (Nat → Nat) → (Nat → Nat) → (Nat → Nat) → Nat
  fExpMix : (Nat → Nat) → (Nat → Nat) → Nat
  fImp3 : {α β γ : Type} → α → β → γ → Nat
  fImpPair : {α β : Type} → α → β → Nat

def sStructBinderGroups : HygStructFields where
  fExp3 (_ _ _ : Nat → Nat) := 0
  fExpMix (a _ : Nat → Nat) := a 0
  fImp3 {_ _ _} _ _ _ := 0
  fImpPair {_ _} _ _ := 0

open Lean in
partial def collectHygNums (e : Expr) : List Nat :=
  let rec go (e : Expr) (acc : List Nat) : List Nat :=
    let acc := match e with
      | .lam n _ _ _ | .forallE n _ _ _ | .letE n _ _ _ _ =>
        match n with
        | .num (.str _ "_hyg") k => k :: acc
        | _ => acc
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
  for n in [`sBinopAsc1, `sBinopAsc2, `sUnopAsc, `sUnopBinopAsc, `sNamedOrder,
            `sInstHoleFun, `sInstHoleCdot, `sFunBinderGroup, `sForallBinderGroup,
            `sFunImpGroup, `sFunImpTypedGroup, `sFunStrictGroup, `sStructBinderGroups] do
    let va := (env.find? n).get!.value!
    IO.println s!"{n}: {collectHygNums va}"
