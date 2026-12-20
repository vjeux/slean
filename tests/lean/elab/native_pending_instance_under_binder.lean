-- spec 027 FR28: a numeral's instance left pending under a `fun` (its type still unknown there:
-- `pure 0`, `pure : (a : α) → StatePreserving (Verity.pure a)`) is abstracted over the binder when
-- the `fun` closes (`elimMVarDeps`: `?inst := ?n x`), and `synthesizeInstMVarCore` assigns the
-- abstraction through its registered instance once `α` is known (`isDefEq (?n x) inst`). The native
-- elaborator dropped the registration, so `?n` stayed in the proof: "(kernel) declaration has
-- metavariables" (lfglabs-dev/verity's Verity/Specs/StatePreserving.lean, reduced).
namespace Verity
structure ContractState where x : Nat
inductive ContractResult (α : Type) where
  | success : α → ContractState → ContractResult α
  | revert : String → ContractState → ContractResult α
abbrev Contract (α : Type) := ContractState → ContractResult α
def pure {α : Type} (a : α) : Contract α := fun s => ContractResult.success a s
def bind {α β : Type} (ma : Contract α) (f : α → Contract β) : Contract β :=
  fun s => match ma s with
    | ContractResult.success a s' => f a s'
    | ContractResult.revert msg s' => ContractResult.revert msg s'
instance : Monad Contract where
  pure := pure
  bind := bind
def requireWith (condition : Bool) (payload : String) : Contract Unit :=
  fun s => if condition then ContractResult.success () s else ContractResult.revert payload s
structure Uint256 where val : Fin (2^256)
def Uint256.ofNat (n : Nat) : Uint256 := ⟨Fin.ofNat _ n⟩
instance : OfNat Uint256 n := ⟨Uint256.ofNat n⟩
def requireSomeUint (opt : Option Uint256) (message : String) : Contract Uint256 := do
  match opt with
  | some value => return value
  | none => do
    Verity.requireWith false message
    return 0
def StatePreserving {α : Type} (c : Contract α) : Prop :=
  ∀ s a s', c s = ContractResult.success a s' → s' = s
namespace StatePreserving
theorem pure {α : Type} (a : α) : StatePreserving (Verity.pure a) := sorry
theorem bind {α β : Type} {ma : Contract α} {f : α → Contract β}
    (hm : StatePreserving ma) (hf : ∀ a, StatePreserving (f a)) :
    StatePreserving (Verity.bind ma f) := sorry
theorem requireWith (condition : Bool) (payload : String) :
    StatePreserving (Verity.requireWith condition payload) := sorry
def rsu2 (message : String) : Contract Uint256 := do
    Verity.requireWith false message
    return 0
def rsu3 (message : String) : Contract Uint256 := Verity.bind (Verity.requireWith false message) (fun _ => Verity.pure 0)
theorem t6 (message : String) :
    StatePreserving (Bind.bind (Verity.requireWith false message) (fun _ => Pure.pure 0 : Unit → Contract Uint256)) := by
  exact bind (requireWith false message) fun _ => pure 0
theorem t7 (message : String) : StatePreserving (rsu2 message) := by
  exact bind (requireWith false message) fun _ => pure 0
theorem t8 (message : String) : StatePreserving (rsu3 message) := by
  exact bind (requireWith false message) fun _ => pure 0
theorem requireSomeUint (opt : Option Uint256) (message : String) :
    StatePreserving (requireSomeUint opt message) := by
  cases opt with
  | none => exact bind (requireWith false message) fun _ => pure 0
  | some value => exact pure value
theorem requireSomeUint' (message : String) :
    StatePreserving (Verity.requireSomeUint none message) :=
  bind (requireWith false message) fun _ => pure 0
end StatePreserving
end Verity

-- The same abstraction of a `_` left unassigned under a `fun` (`?m := ?n x`): Lean reports it
-- through its error context (`logUnassignedUsingErrorInfos` reads the assigned value's
-- metavariables), with its own goal under the binder.
def f1 : Nat → Nat := fun (x : Nat) => (_ : Nat)
def f2 : Nat → Nat := fun x => Nat.add x _
def f3 (g : Nat → List Nat) : Nat → List Nat := fun x => g (List.length (_ : List Nat))
example : ∀ n : Nat, n + 0 = n := fun n => Eq.refl (_ : Nat)
