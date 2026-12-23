import Lean
open Lean Meta
/-! spec 023 FR113: what `getFunInfo` and `getFunInfoNArgs` say of 3,000 constants of `Init`, as they are,
with universe metavariables, and applied to some of their arguments as variables and as metavariables,
under each transparency: a digest for every 25 constants. And the names they take. -/

def bits (i : ParamInfo) : String :=
  let b (x : Bool) := if x then "1" else "0"
  s!"{i.binderInfo.toUInt64}{b i.hasFwdDeps}{b i.isProp}{b i.isDecInst}{b i.isInstance}{b i.higherOrderOutParam}{b i.dependsOnHigherOrderOutParam}{i.backDeps}"

def text (i : FunInfo) : String := s!"{i.paramInfo.map bits}{i.resultDeps}"

def ask (k : MetaM FunInfo) : MetaM String :=
  try return text (← k) catch _ => return "threw"

def answers (c : ConstantInfo) : MetaM String := do
  let f := mkConst c.name (c.levelParams.map mkLevelParam)
  let mut r := (← ask (getFunInfo f)) ++ (← ask (getFunInfo (← mkConstWithFreshMVarLevels c.name)))
  let arity := c.type.getForallBinderNames.length
  for n in [0, 1, arity / 2, arity + 1] do
    r := r ++ (← ask (getFunInfoNArgs f n))
  r := r ++ (← forallBoundedTelescope c.type (some (arity / 2)) fun xs _ => ask (getFunInfo (mkAppN f xs)))
  r := r ++ (← forallBoundedTelescope c.type (some (arity / 2)) fun xs _ => ask (getFunInfoNArgs (mkAppN f xs) 2))
  let (ms, _, _) ← forallMetaBoundedTelescope c.type (arity / 2 + 1)
  return r ++ (← ask (getFunInfo (mkAppN f ms)))

run_meta do
  let env ← getEnv
  let all := env.constants.map₁.fold (init := #[]) fun r n c =>
    match env.getModuleIdxFor? n with
    | some m => if n.isInternal || env.header.moduleNames[m.toNat]!.getRoot != `Init then r else r.push c
    | none => r
  let all := all.qsort fun a b => a.name.lt b.name
  let some3000 := (Array.range 3000).map fun i => all[i * (all.size / 3000)]!
  for i in [0:120] do
    let mut h : UInt64 := 7
    for c in some3000[i * 25 : i * 25 + 25] do
      for t in [TransparencyMode.reducible, .instances, .default, .all] do
        h := mixHash h (hash (← withTransparency t (answers c)))
    IO.println s!"{some3000[i * 25]!.name}: {h}"

/-! Arguments that `getFunInfo` marks by what they are. -/
class Cl (α : Type) (β : outParam (Type → Type)) where x : β α
theorem one (p : Prop) [Decidable p] (_ : p) (n : Nat) (v : Fin n) {m : Type → Type} [Cl Nat m] (_ : m Nat) : v = v := rfl
abbrev Dec (α : Type) (p : α → Prop) := ∀ x, Decidable (p x)
def two (p : Nat → Prop) [Dec Nat p] (f : p 0 → Prop) (_ : (h : p 0) → f h) : Prop := ∀ h, f h
def Named := (n : Nat) → Fin n → Prop
axiom three : Named
def four (α β : Type) (e : α = β) (x : α) : β := e ▸ x
def five (α : Type) (β : α → Type) (x : α) (y : β x) (_ : y = y) : outParam (Type 1) := (h : β x) → h = y → Type
run_meta do
  for c in [``one, ``two, ``three, ``four, ``five] do
    IO.println s!"{c}: {text (← getFunInfo (mkConst c))}"
  for n in [2 ^ 32, 2 ^ 32 + 1, 2 ^ 64 - 1, 2 ^ 64, 2 ^ 64 + 2] do
    IO.println s!"{text (← getFunInfoNArgs (mkConst ``one) n)}"
  IO.println s!"{text (← getFunInfoNArgs (mkConst ``one) 1)}"

/-! The names an answer takes from the generator, and none when it's asked again. -/
run_meta do
  for n in [``List.map, ``bind, ``ite, ``Array.foldlM, ``Nat.rec, ``Eq.subst, ``HAdd.hAdd, ``congr, ``List.Perm.recOnSwap'] do
    let some c := (← getEnv).find? n | continue
    let f := mkConst n (c.levelParams.map mkLevelParam)
    let taken ← forallBoundedTelescope c.type (some 1) fun xs _ => do
      let mut taken := #[]
      for ask in [(getFunInfo ·), (getFunInfo ·), (getFunInfoNArgs · 1), (withTransparency .all <| getFunInfo ·)] do
        let before := (← getNGen).idx
        discard <| ask (mkAppN f xs)
        taken := taken.push ((← getNGen).idx - before)
      return taken
    IO.println s!"{n}: {taken}"

/-! What isn't a function, and terms that don't fit. -/
run_meta do
  let e := mkConst ``Nat.zero
  for f in [e, mkApp e e, mkSort 0, mkNatLit 3, .bvar 0, .fvar ⟨`x⟩, .mvar ⟨`m⟩, mkConst `none.such, .proj ``Prod 5 e,
      .lam `x (mkConst ``Nat) (.bvar 0) .implicit, .lam `x e (.bvar 0) .default, .mdata {} (mkConst ``one),
      .letE `x (mkConst ``Nat) e (mkApp (mkConst ``Nat.add) (.bvar 0)) false] do
    let r ← try pure (text (← getFunInfo f)) catch ex => ex.toMessageData.toString
    IO.println r
