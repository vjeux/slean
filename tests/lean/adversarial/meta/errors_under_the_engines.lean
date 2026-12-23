import Lean
open Lean Meta Elab
/-! Evaluations that end with an error under engines of slean's own (spec 015 FR90): `simp` with a procedure of the
file's, the kernel's checks still running, `isDefEq` and instance search in progress, a reference and a mutex of
the program's, and what comes after: names that the evaluation declared, wrongly and rightly, are free, and each
engine answers as before. -/
@[extern "no_such_function"] opaque missing (n : Nat) : Nat
def K (n : Nat) : Nat := n
def K2 (n : Nat) : Nat := n + 1

unsafe def runIO (act : Environment → MetaM Nat) : Nat :=
  match unsafeIO do
    enableInitializersExecution
    let env ← importModules #[{ module := `Init }] {} 0 (loadExts := true)
    let (n, _) ← (act env).run'.toIO { fileName := "", fileMap := default } { env }
    return n with
  | .ok n => n
  | .error _ => 0
@[implemented_by runIO] opaque runs (act : Environment → MetaM Nat) : Nat

def nat (n : Nat) := mkRawNatLit n
/-- A wrong theorem and a right one of the names that the file declares later, then `f`. -/
def declares (f : Nat → Nat) (_ : Environment) : MetaM Nat := do
  addDecl <| .thmDecl { name := `right, levelParams := [], type := mkConst ``True, value := mkConst ``True.intro }
  try addDecl <| .thmDecl { name := `wrong, levelParams := [], type := mkConst ``False, value := mkConst ``True.intro } catch _ => pure ()
  addDecl <| .defnDecl { name := `value, levelParams := [], type := mkConst ``Nat, value := nat 5, hints := .abbrev, safety := .safe }
  let v ← whnf (mkConst `value)
  return f (v.rawNatLit?.getD 9)
example : runs (declares missing) = 1 := by native_decide
#eval runs (declares id)
theorem wrong : False := True.intro
theorem right : True := True.intro
def value : Nat := 6
example : value = 5 := by decide
example : value = 6 := by decide
#print axioms wrong
#print axioms right

/-- A failure in a procedure that the simplifier calls, under binders and with hypotheses of its own. -/
def simplifies (f : Nat → Nat) (_ : Environment) : MetaM Nat := do
  let proc : Simp.Simproc := fun e => do
    if e.isAppOf ``Nat.add then
      if f e.approxDepth.toNat = 0 then return .continue
    return .continue
  let n := mkConst ``Nat
  let e ← withLocalDeclD `x n fun x => withLocalDeclD `y n fun y => do
    let sum := mkApp2 (mkConst ``Nat.add) (mkApp2 (mkConst ``Nat.add) x (nat 0)) (mkApp2 (mkConst ``Nat.mul) y (nat 1))
    mkForallFVars #[x, y] (← mkEq sum sum)
  let ctx ← Simp.mkContext (simpTheorems := #[← getSimpTheorems]) (congrTheorems := ← getSimpCongrTheorems)
  let (r, _) ← Simp.main e ctx (methods := { pre := proc, post := fun e => return .done { expr := e } })
  return r.expr.approxDepth.toNat
example : runs (simplifies missing) = 1 := by native_decide
#eval runs (simplifies id)
example : runs (simplifies fun n => missing (n + 1)) = 1 := by native_decide
#eval runs (simplifies id)
example (n : Nat) (h : n = 2) : K (n + 0) = 2 := by simp [K, h]
example (x y : Nat) : x + 0 + y * 1 = x + y := by simp

/-- A failure while variables are assigned, in a predicate that `isDefEq`'s caller gives. -/
def unifies (f : Nat → Nat) (_ : Environment) : MetaM Nat := do
  let m ← mkFreshExprMVar (mkConst ``Nat)
  let g ← mkFreshExprMVar (← mkArrow (mkConst ``Nat) (mkConst ``Nat))
  let b ← withNewMCtxDepth do isDefEq m (nat 3)
  let c ← isDefEq (mkApp g (nat 1)) (mkApp2 (mkConst ``Nat.add) (nat 1) m)
  let e ← instantiateMVars (mkApp g m)
  let e ← transform e (pre := fun e => do if f 1 = e.approxDepth.toNat then return .done e else return .continue)
  return e.approxDepth.toNat + b.toNat + c.toNat
example : runs (unifies missing) = 1 := by native_decide
#eval runs (unifies id)
def synths (f : Nat → Nat) (_ : Environment) : MetaM Nat := do
  let i ← synthInstance (← mkAppM ``Add #[mkConst ``Nat])
  let r ← withReducibleAndInstances <| whnf i
  let some _ ← synthInstance? (← mkAppM ``Inhabited #[mkConst ``String]) | return f 0
  return f r.approxDepth.toNat
example : runs (synths missing) = 1 := by native_decide
#eval runs (synths id)
example : Inhabited String := inferInstance
example (a b : Nat) : a + b = b + a := by grind
/-- A failure while a table of the program's is out of its reference, and inside a mutex of the program's. -/
unsafe def refsImpl (f : Nat → Nat) : Nat := unsafeBaseIO do
  let r ← IO.mkRef (Array.replicate 5 1)
  r.modify fun a => a.map fun x => f x
  let m ← Std.Mutex.new 4
  let n ← m.atomically do modify fun x => f x; get
  return (← r.get).foldl (· + ·) n
@[implemented_by refsImpl] opaque refs (f : Nat → Nat) : Nat
example : refs missing = 1 := by native_decide
#eval refs id
theorem ok : (List.range 5).foldl (fun a b => a + b) 0 = 10 := by native_decide
#print axioms ok
example (a b : Nat) (h : a = b) : b + 0 = a := by simp [h]
example (x : Nat) (h : 2 * x < 7) : x < 4 := by omega
#eval "last"
