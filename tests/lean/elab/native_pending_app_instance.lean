import Std.Internal.Do.WP.Lemmas

/-! spec 027 FR28: an application's own instance arguments that its `synthesizeAppInstMVars`
cannot synthesize stay pending for Lean's next `synthesizeSyntheticMVars`: neither an enclosing
application's end (which takes only its own) nor the native term's end synthesizes them. -/

/-! `mkInstanceName` elaborates the instance's type and abstracts it over the binders
(`mkForallFVars`) before any `synthesizeSyntheticMVars`: the unapplied `compare`'s `Ord ?α`, stuck
at its application's end, is still pending there, so `[TransOrd' α]` counts as used and the name
has no `OfTransOrd'` (Std/Data/Internal/Cut.lean's `instIsStrictCutCompare`). -/
class IsCut' {α : Type u} (cmp : α → α → Ordering) (cut : α → Ordering) : Prop where
  lt {k} : cut k = .lt → ∀ {k'}, cmp k k' = .lt → cut k' = .lt

class TransOrd' (α : Type u) [Ord α] : Prop where
  t : True

instance [Ord α] [TransOrd' α] {k : α} : IsCut' compare (compare k) where
  lt := sorry

#check @instIsCut'Compare

/-! An instance its search does not find (not a stuck one) is Lean's `failed to synthesize` error at
the application's end: `{ start, stop }`'s set-notation reading fails, so the structure instance is
the only one (Lean/Syntax.lean's `getRange?`). -/
structure Range' where
  start : Nat
  stop : Nat

def mkRange (start stop : Nat) : Option Range' := some { start, stop }

#eval (mkRange 1 2).map (·.stop)

/-! A pending instance argument that a later unification assigns (`WP`'s answer fixes its
`[Assertion Pred]`) is still synthesized by Lean's next `synthesizeSyntheticMVars`, and that answer
is the one the right-hand side's search finds in the cache: its lambda's binder is the instance's,
not the right-hand side's `_` (Std/Internal/Do/WP/Lemmas.lean's `wp_withReader_ReaderT_apply_eq`). -/
namespace WpCopy
open Std.Internal.Do Lean.Order
universe u v
variable {m : Type u → Type v} [Monad m] [Assertion Pred] [Assertion EPosts] [WPMonad m Pred EPosts]

theorem wp_withReader_copy (f : ρ → ρ) (x : ReaderT ρ m α) :
    wp (MonadWithReaderOf.withReader f x : ReaderT ρ m α) post eposts =
      fun r => wp x (fun a _ => post a r) eposts (f r) := rfl

end WpCopy

set_option pp.sanitizeNames false in
set_option pp.explicit true in
#print WpCopy.wp_withReader_copy
