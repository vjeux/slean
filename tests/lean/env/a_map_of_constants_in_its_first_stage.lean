module
import all Lean.Environment
import all Lean.Data.SMap
import all Lean.ResolveName
public meta import Lean
public import Lean
/-!
spec 002 FR36: a map of constants in its first stage (`SMap.stage₁`) answers from `map₁` alone. Four environments made by hand, in each
of the two stages: what the kernel's lookup, the environment's and the map's own say of the constants of one map, of the other and of both.
-/
open Lean

meta def ci (n : Name) (v : Name := n) : ConstantInfo := .axiomInfo { name := v, levelParams := [], type := .sort .zero, isUnsafe := false }
meta def sm (s : Bool) (a b : List (Name × ConstantInfo)) : ConstMap :=
  { stage₁ := s, map₁ := .ofList a, map₂ := b.foldl (fun m (n, c) => m.insert n c) {} }
meta def kenv (s : Bool) (a b : List (Name × ConstantInfo)) : Kernel.Environment :=
  { constants := sm s a b, const2ModIdx := {}, extensions := #[], irBaseExts := #[], extGens := #[] }
meta def said (c : Option ConstantInfo) : String := (c.map fun c => s!"{c.name}").getD "-"
#eval show IO Unit from do
  let a := [(`a, ci `a `a1), (`b, ci `b `b1)]
  let b := [(`b, ci `b `b2), (`c, ci `c `c2)]
  for s in [true, false] do
    for (x, y) in [(a, b), ([], b), (a, []), ([], [])] do
      let k := kenv s x y
      let e := Environment.ofKernelEnv k
      let where' := s!"stage {if s then 1 else 2}, {x.length} and {y.length} constants"
      for n in [`a, `b, `c, `d, `a.x, .anonymous] do
        let kernels := s!"{said (k.find? n)}, checked {said (e.checked.get.find? n)}, on this branch {e.containsOnBranch n}"
        let maps := s!"{said (k.constants.find? n)}, {said (k.constants.find?' n)}, {k.constants.contains n}"
        IO.println s!"{where'}, {n}: the kernel's {kernels}, the map's {maps}"
      let all := k.constants.fold (fun l n c => (n, c.name) :: l) []
      let own := k.constants.foldStage2 (fun l n c => (n, c.name) :: l) []
      let q := k.constants.insert `q (ci `q)
      let more := s!"with another {said (q.find? `q)}, {q.map₂.toList.length}; switched {said (k.constants.switch.find? `c)}"
      IO.println s!"{where'}: all {all}, of its own {own}; {more}"

/-- `e` with its map of constants in its first stage or in its second one, and `c` and `n.c` in the second part. -/
meta def staged (s : Bool) (e : Environment) : Environment :=
  let k (k : Kernel.Environment) : Kernel.Environment :=
    { k with constants := { k.constants with stage₁ := s, map₂ := k.constants.map₂.insert `c (ci `c) |>.insert `n.c (ci `n.c) } }
  { e with base := { «private» := k e.base.private, «public» := k e.base.public } }
-- a name's resolution asks for the constants of this branch first, then for all: the second question finds those of the second part
#eval show CoreM Unit from do
  for s in [true, false] do
    let e := staged s (← getEnv)
    for (ns, id) in [(Name.anonymous, `c), (`n, `c), (.anonymous, `n.c), (`n, `n.c), (.anonymous, `c.x), (`n.m, `c), (.anonymous, `Nat),
        (.anonymous, `none.such)] do
      let plain := ResolveName.resolveGlobalName e {} ns [] id
      IO.println s!"stage {if s then 1 else 2}, {id} in {ns}: {plain}, n opened {ResolveName.resolveGlobalName e {} ns [.simple `n []] id}"
