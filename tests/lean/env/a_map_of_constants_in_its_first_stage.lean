module
import all Lean.Environment
import all Lean.Data.SMap
import all Lean.ResolveName
public meta import Lean
public import Lean
/-!
spec 002 FR36: a map of constants has two parts, the imports' trees and the module's own map, which counts where both have a name (until 4.37.0
it was an `SMap`, whose first stage answers from `map₁` alone). Four environments made by hand: what the kernel's lookup, the environment's and
the map's own say of the constants of one part, of the other and of both.
-/
open Lean

meta def ci (n : Name) (v : Name := n) : ConstantInfo := .axiomInfo { name := v, levelParams := [], type := .sort .zero, isUnsafe := false }
meta def sm (a b : List (Name × ConstantInfo)) : ConstMap :=
  { map₁ := .mergeModuleTreesLazy #[(0, .ofArrays (a.map (·.1)).toArray (a.map (·.2)).toArray)], map₂ := b.foldl (fun m (n, c) => m.insert n c) {} }
meta def kenv (a b : List (Name × ConstantInfo)) : Kernel.Environment :=
  { constants := sm a b, extensions := #[], irBaseExts := #[], extGens := #[] }
meta def said (c : Option ConstantInfo) : String := (c.map fun c => s!"{c.name}").getD "-"
#eval show IO Unit from do
  let a := [(`a, ci `a `a1), (`b, ci `b `b1)]
  let b := [(`b, ci `b `b2), (`c, ci `c `c2)]
  for (x, y) in [(a, b), ([], b), (a, []), ([], [])] do
    let k := kenv x y
    let e := Environment.ofKernelEnv k
    let where' := s!"{x.length} and {y.length} constants"
    for n in [`a, `b, `c, `d, `a.x, .anonymous] do
      let kernels := s!"{said (k.find? n)}, checked {said (e.checked.get.find? n)}, on this branch {e.containsOnBranch n}"
      let maps := s!"{said (k.constants.find? n)}, {said (k.constants.find?' n)}, {k.constants.contains n}"
      IO.println s!"{where'}, {n}: the kernel's {kernels}, the map's {maps}"
    let all := k.constants.fold (fun l n c => (n, c.name) :: l) []
    let own := k.constants.foldStage2 (fun l n c => (n, c.name) :: l) []
    let q := k.constants.insert `q (ci `q)
    let over := k.constants.insert `a (ci `a `a3)
    IO.println s!"{where'}: all {all}, of its own {own}; with another {said (q.find? `q)}, {q.map₂.toList.length}; over one {said (over.find? `a)}, {
      said (over.find?' `a)}, {(over.toList.filter (·.1 == `a)).map (·.2.name)}"

/-- `e` with `c` and `n.c` among the module's own constants. -/
meta def staged (e : Environment) : Environment :=
  let k (k : Kernel.Environment) : Kernel.Environment :=
    { k with constants := { k.constants with map₂ := k.constants.map₂.insert `c (ci `c) |>.insert `n.c (ci `n.c) } }
  { e with base := { «private» := k e.base.private, «public» := k e.base.public } }
-- a name's resolution asks for the constants of this branch first, then for all: the second question finds those of the second part
#eval show CoreM Unit from do
  for (which, e) in [("as it is", ← getEnv), ("with two more", staged (← getEnv))] do
    for (ns, id) in [(Name.anonymous, `c), (`n, `c), (.anonymous, `n.c), (`n, `n.c), (.anonymous, `c.x), (`n.m, `c), (.anonymous, `Nat),
        (.anonymous, `none.such)] do
      let plain := ResolveName.resolveGlobalName e {} ns [] id
      IO.println s!"{which}, {id} in {ns}: {plain}, n opened {ResolveName.resolveGlobalName e {} ns [.simple `n []] id}"
