/-!
spec 023 FR114: `elabAppArgs` `propagateExpectedType` and `finalize` parity with
`src/Lean/Elab/App.lean:458, 516-523, 598, 629, 648-657`:
1. Do not propagate expected type before `_` / `?_` holes (`shouldPropagateExpectedTypeFor`).
2. `finalize` unifies `expectedType` against `inferType e` (not unfolded `f_type`) and synthesizes
   instances enabled by `expectedType` afterwards (`synthesizeAppInstMVars`).
-/

class MyMeas (α : Type) where m : Nat
instance : MyMeas Nat := ⟨1⟩
instance [a : MyMeas α] [b : MyMeas β] : MyMeas (α × β) := ⟨a.m + b.m⟩

structure Box (α : Type) [MyMeas α] where val : α
def mkBox {α : Type} [MyMeas α] (x : α) : Box α := ⟨x⟩
def unboxFst {α β : Type} [MyMeas α] [MyMeas β] (b : Box (α × β)) : α := b.val.1

-- Instance `[MyMeas (α × Nat)]` depends on `expected_ty` (`Box (α × Nat)`), determined only when
-- `finalize` unifies `expected_ty` with `inferType (mkBox _)`:
def testFinalizeSynth {α : Type} [MyMeas α] (a : α) : Box (α × Nat) :=
  mkBox (a, 0)

def testHoleNoEarlyProp {α : Type} (x : α) (f : ∀ {β : Type}, β → β → β)
    (h : x = x) : α :=
  f (by exact x) x

def testHoleSkipProp {α : Type} (x : α) (g : ∀ {β : Type} (y : β), y = y → β) : α :=
  g _ (Eq.refl x)

set_option pp.all true
#print testFinalizeSynth
#print testHoleNoEarlyProp
#print testHoleSkipProp
