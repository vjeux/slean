import Lean

/-!
spec 020 FR10: a goal's argument that reduces through a match on a structure-typed local takes the
local's type with its assigned metavariables replaced, as Meta's `toCtorWhenStructure` does
(`instantiateMVars (← whnf majorType)`): with `x : Prod ?α Bool` and `?α := Nat` assigned after
`x` was declared, `h x` reduces to the inner match on `Prod.fst Nat Bool x`, a stuck matcher whose
discriminant has no metavariable, so the discrimination tree lookup of `C (h x)` finds no
candidate and the resolution fails, as in Lean. Positive control: with the local's type taken as it
is the discriminant reads `Prod.fst ?α Bool x` and the lookup throws `isDefEqStuck`
(`getUnifyKeyArgs`: a matcher a discriminant of which has a metavariable).
-/

open Lean Meta

@[reducible] def h (p : Nat × Bool) : Nat :=
  match p with
  | (a, _) => match a with
    | 0 => 1
    | _ + 1 => 2

class C (n : Nat) : Prop where
instance : C 0 := ⟨⟩
instance (n : Nat) : C (n + 1) := ⟨⟩

#eval show MetaM Unit from do
  let u ← mkFreshLevelMVar
  let α ← mkFreshExprMVar (mkSort (.succ u))
  let pTy := mkApp2 (.const ``Prod [u, Level.zero]) α (.const ``Bool [])
  withLocalDeclD `x pTy fun x => do
    α.mvarId!.assign (.const ``Nat [])
    assignLevelMVar u.mvarId! Level.zero
    let goal := mkApp (.const ``C []) (mkApp (.const ``h []) x)
    try
      let r ← synthInstance? goal
      IO.println s!"answer {r.isSome}"
    catch e =>
      IO.println s!"error {← e.toMessageData.toString}"
