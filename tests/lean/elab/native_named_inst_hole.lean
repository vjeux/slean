/-!
spec 023 FR114: a named argument `(inst := _)` for an `[inst]` parameter MUST elaborate via
`elabAndAddNewArg` as a plain natural hole (`App.lean:937`), NOT `processInstImplicitArg` /
`mkInstMVar`, so `rw [← foo (tX := _)]` unifies `tX` instead of failing typeclass synthesis
(e.g. `Mathlib.Topology.UniformSpace.Equicontinuity` `equicontinuousAt_iInf_dom`).
-/

class MyTop (X : Type) where openSet : X → Prop
opaque EquiAt {X : Type} [tX : MyTop X] (x : X) : Prop
opaque EquiWithin {X : Type} [tX : MyTop X] (s : X → Prop) (x : X) : Prop
axiom equiWithin_univ {X : Type} [tX : MyTop X] {x : X} :
    EquiWithin (tX := tX) (fun _ => True) x ↔ EquiAt (tX := tX) x

theorem test_equicont_no_inst {X' : Type} (t : Nat → MyTop X') (k : Nat) (x₀ : X')
    (hk : EquiAt (tX := t k) x₀)
    (h : EquiWithin (tX := t k) (fun _ => True) x₀ → EquiWithin (tX := t 0) (fun _ => True) x₀) :
    EquiAt (tX := t 0) x₀ := by
  rw [← equiWithin_univ (tX := _)] at hk ⊢
  exact h hk

theorem test_equicont_two_insts {X' : Type} (t1 t2 : MyTop X') (x₀ : X')
    (hk : EquiAt (tX := t1) x₀)
    (h : EquiWithin (tX := t1) (fun _ => True) x₀ → EquiWithin (tX := t2) (fun _ => True) x₀) :
    EquiAt (tX := t2) x₀ := by
  rw [← equiWithin_univ (tX := _)] at hk ⊢
  exact h hk

#check @test_equicont_no_inst
#check @test_equicont_two_insts
