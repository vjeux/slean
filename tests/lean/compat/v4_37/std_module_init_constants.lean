import Std.Data.TreeMap.Slice
import Std.Data.TreeSet.Raw.Slice
import Std.Data.DTreeMap.Basic
import Std.Data.DTreeMap.Internal.Def
import Std.Data.ExtTreeMap.Basic
import Std.Data.Iterators.Consumers.Set
import Std.Do.SPred.SVal
import Std.Do.Triple.SpecLemmas
import Std.WP.EStack

/-!
spec 016 FR67, spec 036 FR5: the public constants of Std modules whose v4.37 initializer slean
used to leave a no-op (gen/noop-initializers.txt), so a compiled program read them as NULL. The
constants now come from `lean_const!` items transcribed from the IR (`cargo xtask const-check
--emit`), stored by the modules' initializers. The output is compared with stock Lean's.
-/

/-! ## autoParam tactic scripts (`_auto_N`) -/

#eval toString Std.TreeMap.instSliceableRiiSlice._auto_1
#eval toString Std.TreeSet.Raw.toList_roo._auto_1
#eval toString Std.DTreeMap.ofList._auto_1
#eval toString Std.ExtTreeMap.unitOfArray._auto_1
#eval toString Std.Iter.Total.toExtTreeSet._auto_1
#eval toString List.Cursor.tail._auto_1

/-! ## Numbers and units -/

#eval (Std.DTreeMap.Internal.delta, Std.DTreeMap.Internal.ratio)
#eval (fun (_ : Std.WP.EStackEnd) => "EStackEnd") Std.WP.EStackEnd.mk
