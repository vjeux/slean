import Std.Tactic.Do
import Std.Internal.Do

/-!
`isWPApp?` (Lean/Elab/Tactic/VCGen/WPApp.lean) tests `head.isConstOf ``Std.Internal.Do.wp`, and
`selectProg` (Lean/Elab/Tactic/Do/Attr.lean) and `ConjunctivePre`'s matchers test ``wp``: both
resolve, through `export Std.Internal.Do.WP (wp)`, to the constant `Std.Internal.Do.WP.wp`. The Rust ports spelled
the alias `Std.Internal.Do.wp`, which names no constant, so `vcgen` stopped with `noProgress` on the
`⊤ ⊑ wp …` goal below instead of applying `spec_add`, and the unsolved goals differed.

spec 001 FR1: same messages.
-/

open Std.Internal.Do
open Lean.Order

inductive Lang where
  | nat (n : Nat)
  | add (l r : Lang)

inductive IsValue : Lang → Prop where
  | nat : IsValue (.nat _n)

def Value : Type _ := { l : Lang // IsValue l }

axiom wp : Lang → (Value → Prop) → Prop
axiom wp_mono : ∀ (post post' : Value → Prop),
  (∀ (x : Value), post x → post' x) → wp x post → wp x post'
axiom wp_nat : ∀ {n : Nat} {Φ : Value → Prop}, Φ ⟨.nat n, .nat⟩ → wp (Lang.nat n) Φ
axiom wp_add : ∀ {l r : Lang} {Φ : Value → Prop},
  wp l (fun vl => wp r (fun vr => ∀ nl nr,
    vl.val = Lang.nat nl → vr.val = Lang.nat nr → Φ ⟨.nat (nl + nr), .nat⟩)) →
  wp (Lang.add l r) Φ

instance instWP_Lang : WP Lang Value Prop EPost⟨⟩ where
  wpTrans l := ⟨fun Φ _ => wp l Φ⟩
  wp_trans_monotone x := by
    simp [PredTrans.monotone, Lean.Order.PartialOrder.rel]
    intros; apply wp_mono <;> trivial

@[spec]
theorem spec_nat {n : Nat} {Φ : Value → Prop} : ⦃ Φ ⟨.nat n, .nat⟩ ⦄ (Lang.nat n) ⦃ Φ; epost⟨⟩⦄ :=
  Triple.iff.mpr wp_nat

@[spec]
theorem spec_add {l r} {Φ : Value → Prop} :
    ⦃ Std.Internal.Do.wp l
        (fun vl => Std.Internal.Do.wp r
          (fun vr => ∀ nl nr, vl.val = Lang.nat nl → vr.val = Lang.nat nr →
            Φ ⟨.nat (nl + nr), .nat⟩) epost⟨⟩) epost⟨⟩ ⦄
      (Lang.add l r) ⦃ Φ; epost⟨⟩⦄ := by
  refine Triple.iff.mpr ?_
  simp only [Lean.Order.le_prop_eq_imp]
  intro h; exact wp_add h

example : ⦃ True ⦄ Lang.add (.add (.nat 1) (.nat 2)) (.nat 3) ⦃ fun v => v.val = Lang.nat 6 ⦄ := by
  vcgen
