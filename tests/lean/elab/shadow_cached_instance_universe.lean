-- min-lean: 4.34.0 (`Std.Internal.ForIn` is new there)
import Std.Internal.ForIn.Basic
import Init.Data.List.Control
import Init.Data.Array.Basic
import Init.Data.Range.Basic
import Init.Data.Range.Polymorphic.Lemmas
import Init.Data.Iterators.Lemmas.Consumers.Loop
import Init.Data.Slice.Lemmas
import Init.Data.Iterators.Lemmas.Consumers.Monadic.Loop

/-! spec 027 FR37: the differential shadow (`cargo xtask slean --elab-shadow`) runs the ported
elaborator from the caches the native run started from. A type class answer found in Meta's cache
skips the `check result` that the resolution which made it ran, and that check assigned the outer
universe metavariable the answer implies: `[IteratorLoop α Id Id]`'s `Id.{?u}` becomes `w` through
the local instance the answer of `PureForIn`'s `[ForIn Id ρ α]` uses. With the native run's answer
cached, the shadow build left it `Id.{u_1}` (Std/Internal/ForIn/Lemmas.lean: "failed to synthesize
ForIn Id (Iter γ) γ", and a kernel type mismatch). -/

universe w v

namespace Std.Internal

open Std.Iterators in
instance {α γ : Type w} {m : Type w → Type v} [Monad m] [LawfulMonad m]
    [Iterator α Id γ] [Finite α Id] [IteratorLoop α Id m] [LawfulIteratorLoop α Id m]
    [IteratorLoop α Id Id] [LawfulIteratorLoop α Id Id] :
    PureForIn m (Iter (α := α) γ) γ where
  forIn_eq _ _ _ := sorry

end Std.Internal
