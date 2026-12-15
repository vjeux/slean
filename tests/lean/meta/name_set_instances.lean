import Lean
open Lean

/-!
spec 002 FR16, spec 004 FR3: Lean/Data/NameMap/Basic.lean's instances are closed terms built in
Rust (closures of the functions or lambdas they wrap); `NameMap.filter` is ported. These print
slean's results, compared with Lean's.
-/

def s1 : NameSet := ({`a, `b, `c} : NameSet)
def s2 : NameSet := (NameSet.empty.insert `b).insert `d

#eval s1.toList
#eval (s1 ∪ s2).toList
#eval (s1 ++ s2).toList
#eval (s1 ∩ s2).toList
#eval (s1 \ s2).toList
#eval (({} : NameSet).insert `x).toList
#eval ({`q} : NameSet).toList

def m : NameMap Nat := insert (`c, 3) (insert (`b, 2) (insert (`a, 1) ({} : NameMap Nat)))

#eval m.toList
#eval (m.filter fun _ v => v > 1).toList
#eval (m.filter fun n _ => n == `a).toList

#eval (NameSSet.empty.insert `a).contains `a
#eval ((∅ : NameSSet).insert `a).contains `b
#eval (NameHashSet.empty.insert `a).contains `a
#eval (({} : NameHashSet).insert `a).toList

-- `NameMap`'s and `NameSet`'s `ForIn` instances (early exit included) and `NameMap`'s `Inhabited`.
#eval show IO Unit from do
  let m : NameMap Nat := ({} : NameMap Nat).insert `b 2 |>.insert `a 1 |>.insert `c 3
  for (k, v) in m do IO.println s!"{k} {v}"
  let s : NameSet := ({} : NameSet).insert `y |>.insert `x
  for n in s do IO.println s!"{n}"
  for (k, v) in m do
    if v == 2 then break
    IO.println s!"before 2: {k}"
  let mut total := 0
  for (_, v) in m do total := total + v
  IO.println s!"total {total}"
  IO.println s!"{(default : NameMap Nat).size}"
