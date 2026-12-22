-- check-output
import Lean
/-!
Adversarial kernel test (spec 006 FR16, spec 014 FR15): metadata (`Expr.mdata`'s) in objects made, given
to the kernel and freed, then other metadata in objects at their addresses. The kernel reads each
object as what it is: slean took the later one for the freed one, so that it

- merged two nested occurrences that differ in metadata, giving `T.rec` 2 motives instead of 3, and
  accepted a definition of the wrong type by it, and refused one of the right type;
- gave a type's constructor and recursor another type's metadata, and `whnf` another constant's.

Each question is asked until an address came back, 50 times at most. Without one nothing is tested, which
happens to stock Lean now and then: so the output doesn't say.
-/
open Lean Meta

namespace MetadataObjects

/-- Fresh metadata `{k := i}`: a heap object of its own at every call. -/
@[noinline] def kv (i : Nat) : MData := ({} : MData).setNat `k i

@[noinline] unsafe def addr (m : MData) : USize := ptrAddrUnsafe m

def add (env : Environment) (d : Declaration) : Option Environment :=
  (env.addDeclCore 200000000 1000 d none).toOption

/-- The `k`s in the metadata of `e`, in order. -/
partial def ks : Expr → List Nat
  | .mdata m e => m.getNat `k 0 :: ks e
  | .forallE _ t b _ | .lam _ t b _ => ks t ++ ks b
  | .app f a => ks f ++ ks a
  | _ => []

/-- Runs `use` with 400 objects of metadata `{k := 1}`, each freed after; then `check` with others,
at one of their addresses each: how many of those `check` found wrong. Again until an address came
back. -/
@[noinline] unsafe def afterFreed (what : String) (use : MData → CoreM Unit)
    (check : MData → Nat → CoreM Bool) : CoreM Unit := do
  let run (from' : Nat) : CoreM (Array USize) := do
    let mut ones := #[]
    for i in [0:400] do ones := ones.push (kv ((from' + i) / 1000000 + 1))
    for m in ones do use m
    return ones.map addr
  let mut (tried, wrong) := (0, 0)
  for round in [0:50] do
    let old ← run round
    let mut held := #[]
    for i in [1000:5000] do
      let m := kv i
      held := held.push m
      if old.contains (addr m) then
        tried := tried + 1
        unless ← check m i do wrong := wrong + 1
    if held.size == 1 then IO.println s!"{held.size}"
    if tried > 0 then break
  IO.println s!"{what}: {wrong} wrong"

/-- `inductive T | mk (x : List [a T]) (y : List [b T])`, `a` and `b` metadata: one auxiliary type for
the two lists when `a` equals `b` (`T.rec` has 2 motives), two when not (3). -/
def nested (a b : MData) : Declaration :=
  let l (m : MData) := mkApp (mkConst ``List [0]) (.mdata m (mkConst `T))
  let mk : Constructor :=
    ⟨`T.mk, .forallE `x (l a) (.forallE `y (l b) (mkConst `T) .default) .default⟩
  .inductDecl [] 0 [⟨`T, .sort 1, [mk]⟩] false

/-- `inductive T | mk (x : [m Nat])`. -/
def plain (m : MData) : Declaration :=
  let mk : Constructor := ⟨`T.mk, .forallE `x (.mdata m (mkConst ``Nat)) (mkConst `T) .default⟩
  .inductDecl [] 0 [⟨`T, .sort 1, [mk]⟩] false

/-- `def c : List Nat := [[m 5]]`. -/
def list (m : MData) : Declaration :=
  let nat := mkConst ``Nat
  .defnDecl {
    name := `c, levelParams := [], type := mkApp (mkConst ``List [0]) nat
    value := mkApp3 (mkConst ``List.cons [0]) nat (.mdata m (mkRawNatLit 5)) (mkApp (mkConst ``List.nil [0]) nat)
    hints := .regular 1, safety := .safe }

unsafe def verdicts : CoreM Unit := do
  let env ← getEnv
  let some two := add env (nested (kv 1) (kv 1)) | throwError "refused"
  let some three := add env (nested (kv 1) (kv 2)) | throwError "refused"
  let recType (env : Environment) := (env.find? `T.rec).get!.type
  let (two, three) := (recType two, recType three)
  -- `def d : ty := @T.rec`
  let accepts (env : Environment) (ty : Expr) : Bool := (add env (.defnDecl {
    name := `d, levelParams := [`u], type := ty, value := mkConst `T.rec [.param `u]
    hints := .regular 1, safety := .safe })).isSome
  afterFreed "verdicts" (fun m => unless (add env (nested m m)).isSome do throwError "refused")
    fun m _ => do
      let some env := add env (nested (kv 1) m) | return false
      return !accepts env two && accepts env three

unsafe def values : CoreM Unit := do
  let env ← getEnv
  afterFreed "constructors and recursors"
    (fun m => unless (add env (plain m)).isSome do throwError "refused") fun m i => do
      let some env := add env (plain m) | return false
      let of (n : Name) := (env.find? n).map (ks ·.type)
      return of `T.rec == some [i] && of `T.mk == some [i]
  let answer (m : MData) : CoreM (List Nat) := do
    let some env' := add env (list m) | throwError "refused"
    setEnv env'
    let e ← (whnf (mkConst `c)).run'
    setEnv env
    return ks e
  afterFreed "whnf" (fun m => do unless (← answer m) == [1] do throwError "whnf") fun m i =>
    return (← answer m) == [i]

end MetadataObjects

-- (each runs until an address is used again: how long varies)
set_option maxHeartbeats 0
#eval unsafe MetadataObjects.verdicts
#eval unsafe MetadataObjects.values
