import Lean

/-! A function without an implementation, called from compiled code in an evaluation: by the runtime's own code, by
functions of the library, by a loop that was compiled while it ran, on the way through states that slean keeps
for the extent of a call. Stock Lean reports each error and goes on, and so must slean, with everything as it was
before the evaluation (spec 015 FR90): the same evaluations again, and the commands after them, say the same. -/

@[extern "no_such_function"] opaque missing (n : Nat) : Nat

namespace OfTheRuntime
example : (Thunk.mk fun _ => missing 3).get = 3 := by native_decide
example : ((Thunk.mk fun _ => 3).map missing).get = 3 := by native_decide
example : (dbgTrace "traced" fun _ => missing 3) = 3 := by native_decide
example : (dbgSleep 1 fun _ => missing 3) = 3 := by native_decide
example : ((Task.pure 3).map (sync := true) missing).get = 3 := by native_decide
example : ((Task.pure 3).bind (sync := true) fun x => Task.pure (missing x)).get = 3 := by native_decide
def mapped (_ : Unit) : Nat := unsafe unsafeBaseIO do
  let t ← BaseIO.mapTask (sync := true) (fun x => pure (missing x)) (Task.pure 3)
  return t.get
example : mapped () = 3 := by native_decide
end OfTheRuntime

namespace ALoop
@[noinline] def step (n : Nat) : Nat := missing n
def loop : Nat → Nat → Nat
  | 0, s => step s
  | n + 1, s => loop n (s + n % 7)
example : loop 100000 0 = 3 := by native_decide
#eval loop 100000 0
#eval loop 100000 0
@[noinline] def apply (f : Nat → Nat) (n : Nat) : Nat := f n
def loopOf (g : Nat → Nat) : Nat → Nat → Nat
  | 0, s => apply g s
  | n + 1, s => loopOf g n (s + n % 7)
example : loopOf (fun x => missing x) 100000 0 = 3 := by native_decide
#eval loopOf (fun x => x + 1) 100000 0
/-- Evaluations inside one another. -/
def outer (n : Nat) : Nat := if n = 0 then loop 100000 0 else (Thunk.mk fun _ => outer (n - 1)).get
#eval outer 20
end ALoop

namespace AKeptThunk
def t : Thunk Nat := Thunk.mk fun _ => missing 3
def pick (n : Nat) : Nat := if n < 100000 then n else t.get
def use (n : Nat) : Nat := Id.run do
  let mut s := 0
  for i in [0:n] do s := s + pick i
  return s
#eval use 5000
-- (the thunk is computed again, never waited for)
#eval pick 100000
#eval pick 100000
#eval use 5000
end AKeptThunk

namespace OfTheLibrary
open Lean Meta
example : #[1, 2, 3].foldl (fun a b => a + missing b) 0 = 4 := by native_decide
example : ((#[3, 1, 2].qsort fun a b => missing a < b)).size = 3 := by native_decide
example : (Std.HashMap.ofList [(1, 2), (3, 4)]).fold (fun s k v => s + missing k + v) 0 = 3 := by native_decide
example : (PersistentHashMap.empty.insert 1 2 : PersistentHashMap Nat Nat).foldl (fun s k v => s + k + missing v) 0 = 3 := by
  native_decide
example : (Std.Format.pretty f!"a{missing 1}").length = 3 := by native_decide
def e : Expr := mkApp (mkConst `f) (mkConst `x)
example : (e.find? fun e => missing e.hash.toNat = 1).isSome = true := by native_decide
example : (e.replace fun e => if missing e.hash.toNat = 1 then some e else none).approxDepth = 1 := by native_decide
example : (e.instantiateLevelParamsCore fun _ => if missing 3 == 1 then none else none).isApp = true := by native_decide
example : (mkConst `a).foldConsts 0 (fun _ n => missing n) = 4 := by native_decide
example : ((Level.succ Level.one).replace fun _ => if missing 3 == 1 then none else none).depth = 1 := by native_decide
-- `find?` and `replace` as before
#eval (e.find? fun e => e.isConst).isSome
#eval e.replace fun e => if e.isConst then some (mkConst `y) else none
end OfTheLibrary

namespace OfMeta
open Lean Meta
/-- `MetaM` run inside an evaluation, with a function that fails in it. -/
unsafe def run (act : MetaM Nat) : Nat :=
  match unsafeIO do
    let env ← mkEmptyEnvironment
    let (n, _) ← act.run'.toIO { fileName := "", fileMap := default } { env }
    return n with
  | .ok n => n
  | .error _ => 0
@[implemented_by run] opaque runs (act : MetaM Nat) : Nat
def binds (f : Nat → Nat) : MetaM Nat :=
  withLocalDeclD `x (mkSort 1) fun x => withLocalDeclD `y x fun y => do
    let t ← instantiateMVars (← inferType y)
    let same ← isDefEq t x
    let v ← mkLambdaFVars #[x, y] y
    return f (v.approxDepth.toNat + same.toNat)
example : runs (binds missing) = 1 := by native_decide
#eval runs (binds id)
example : runs (withTransparency .all (withReducible (binds missing))) = 1 := by native_decide
#eval runs (withTransparency .all (withReducible (binds id)))
example : runs (do modifyEnv fun env => if missing 3 = 1 then env else env; return 1) = 1 := by native_decide
#eval runs (do modifyEnv id; return 1)
end OfMeta

-- everything as before
example (a b : Nat) (h : a = b) : b + 0 = a := by simp [h]
example (x : Nat) (h : 2 * x < 7) : x < 4 := by omega
theorem t (p q : Prop) (hp : p) (hq : q) : p ∧ q := by constructor <;> assumption
#print axioms t
#eval "the last command"
