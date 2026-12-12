import Lean
open Lean

/-! instToFormatName_lean, NameTrie's toKey and PersistentHashMap.instInhabited against Lean
(the instances through `evalConst`, so their objects run): names formatted with escapes,
NameTrie lookups over string and numeric parts and prefixes, and the inhabited map. -/

unsafe def test : CoreM Unit := do
  let fmt ← IO.ofExcept <| (← getEnv).evalConst (Std.ToFormat Name) (← getOptions) ``instToFormatName_lean
  IO.println s!"{fmt.format `a.b} {fmt.format (Name.mkNum `x 3)} {fmt.format `«a b».c} {fmt.format .anonymous}"
  let t : NameTrie Nat := NameTrie.empty |>.insert `a.b 1 |>.insert (Name.mkNum `a 2) 2 |>.insert `a.b.c 3 |>.insert .anonymous 0
  IO.println s!"{t.find? `a.b} {t.find? (Name.mkNum `a 2)} {t.find? `a.b.c} {t.find? `a.c} {t.find? .anonymous}"
  IO.println s!"{t.findLongestPrefix? `a.b.c.d} {t.findLongestPrefix? `a.x}"
  let inh ← IO.ofExcept <| (← getEnv).evalConst (Unit → Unit → NonScalar → NonScalar → NonScalar) (← getOptions) ``PersistentHashMap.instInhabited
  let m : PersistentHashMap Nat Nat := unsafeCast (inh () () (unsafeCast (inferInstance : BEq Nat)) (unsafeCast (inferInstance : Hashable Nat)))
  IO.println s!"{m.isEmpty} {(m.insert 1 2).find? 1}"

#eval test
