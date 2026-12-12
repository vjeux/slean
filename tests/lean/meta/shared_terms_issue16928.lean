/-!
Types with deeply shared subterms (lean4#16928): `getFunInfo`'s `collectDeps` and the
`linter.unusedSectionVars` check of `elabFunValues` walk each shared subterm once in slean, as in
Lean master (lean4#17021), where Lean v4.36.0 walks them as trees, exponentially in the sharing
depth. The results must not change (spec 027 FR1, spec 001 FR1/FR3): the same messages and the
same .olean as the reference. The depth (20) keeps the reference's tree walks quick; slean also
takes depth 40, which the reference never finishes.
-/

/-- `tower% n f x` is a perfect binary tree of applications of `f`, of depth `n`, over `x`, with
`O(n)` distinct subterms. -/
syntax "tower% " num term:max term:max : term
macro_rules
  | `(tower% $n $f $x) => do
    let mut body ← `(a)
    for _ in [:n.getNat] do
      body ← `(letI a := $f a a; $body)
    `(letI a := $x; $body)

-- `getFunInfo` on `g`, whose parameter type mentions an earlier parameter of `g`
theorem t1 (f : Nat → Nat → Nat) (g : (x : Nat) → tower% 20 f x = x → Nat)
    (x : Nat) (h₁ h₂ : tower% 20 f x = x) : g x h₁ = g x h₂ := rfl

-- `getFunInfo` on `g`, whose parameter type mentions only context variables
theorem t2 (f : Nat → Nat → Nat) (x : Nat) (g : tower% 20 f x = x → Nat)
    (h₁ h₂ : tower% 20 f x = x) : g h₁ = g h₂ := rfl

class C (i : Nat) (α : Type) where

section
set_option linter.unusedSectionVars true
variable {α : Type} [C 0 α] [C 1 α] [C 2 α] (f : α → α → α) (x : α)

-- the three instances are unused: one warning listing them
theorem t3 (_h : tower% 20 f x = x) : True := trivial

-- `[C 2 α]` is used only in the value: the value is walked, the other two are listed
theorem t4 (_h : tower% 20 f x = x) : True :=
  let _i : C 2 α := inferInstance
  trivial

-- `[C 1 α]` occurs in the statement: only `[C 0 α]` and `[C 2 α]` are listed
theorem t5 (_h : tower% 20 f x = x) : (inferInstance : C 1 α) = (inferInstance : C 1 α) := rfl
end
