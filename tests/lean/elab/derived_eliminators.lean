import Lean
/-!
spec 002 FR17 (lean-derive's eliminators): the compiler's `T.ctorElim` and `T.<c>.elim`, written
from their IR, apply the minor premise to the matched constructor's fields (scalar fields boxed),
or return it for a nullary constructor.
-/
open Lean

#eval HeadIndex.const.elim (motive := fun _ => String) (.const `foo) rfl (fun n => s!"const {n}")
#eval HeadIndex.proj.elim (motive := fun _ => String) (.proj `S 3) rfl (fun n i => s!"proj {n} {i}")
#eval HeadIndex.sort.elim (motive := fun _ => String) .sort rfl "sort"
#eval QuotKind.lift.elim (motive := fun _ => Nat) .lift rfl 7
#eval BinderInfo.instImplicit.elim (motive := fun _ => String) .instImplicit rfl "inst"
#eval (Literal.natVal.elim (motive := fun _ => Nat) (.natVal 41) rfl (· + 1))
#eval (Literal.strVal.elim (motive := fun _ => String) (.strVal "s") rfl (· ++ "!"))
