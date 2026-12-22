import Lean
open Lean Meta

/-! Diagnostics' collectAboveThreshold and subCounters against Lean, through nospecialize
wrappers: the threshold, the filter, the order (by decreasing count, ties by `Name.lt`), and the
difference of two counter maps with new and old keys. -/

@[nospecialize] def collect [BEq α] [Hashable α] (c : PHashMap α Nat) (t : Nat) (p : α → Bool) (lt : α → α → Bool) :=
  collectAboveThreshold c t p lt

@[nospecialize] def sub [BEq α] [Hashable α] (a b : PHashMap α Nat) := subCounters a b

#eval do
  let c : PHashMap Name Nat := [(`a, 5), (`b, 3), (`c, 5), (`d, 1), (`e, 7), (`f, 3)].foldl (fun m (k, v) => m.insert k v) {}
  IO.println (collect c 2 (fun _ => true) Name.lt)
  IO.println (collect c 3 (fun n => n != `e) Name.lt)
  let old : PHashMap Name Nat := [(`a, 2), (`c, 9), (`z, 4)].foldl (fun m (k, v) => m.insert k v) {}
  let d := sub c old
  IO.println ((d.toList.toArray.qsort (fun x y => Name.lt x.1 y.1)).toList)
