/-!
spec 002 FR7: `withFnRefWhenTagAppFns` delaborates the head constant with `delabConst` itself, as
its source does, not with `delab`: under `pp.tagAppFns` (SubVerso's hovers) the head takes no
`pp.maxSteps` step and no proof check, so a later argument is not omitted (verso's DemoSite
Conditionals rendered differently).
-/
structure P where
  x : Nat
  y : Nat

set_option pp.tagAppFns true in
set_option pp.maxSteps 3 in
#check ({ x := 1, y := 2 } : P)

set_option pp.tagAppFns true in
set_option pp.maxSteps 4 in
#check ({ x := 1, y := 2 } : P)

set_option pp.tagAppFns true in
set_option pp.maxSteps 5 in
#check (⟨⟨1, 2⟩, 3⟩ : P × Nat)
