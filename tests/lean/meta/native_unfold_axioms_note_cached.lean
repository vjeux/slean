/-!
spec 027 FR20: the native `isDefEq` answers as Meta, its caches included. In a module, a type
mismatch's message asks `mkUnfoldAxiomsNote` for the definitions the failed check could not unfold
because they are not exposed: it runs the check again under `withSetOption diagnostics true` and
counts the unexposed definitions that this second run tries to unfold. The second run finds in
Meta's cache the `whnf` of every closed term the failed check reduced, whatever the options and
the kernel's diagnostics (`Kernel.enableDiag`, which `withSetOption diagnostics` switches on), so
an unexposed definition the failed check reached only through such a term is not tried again, and
Lean prints no note: here the unexposed instance `instLTR` is reached only through the instance
chain `MyOrder2.toMyOrder … |>.toLT` that `Ioi` names (the shape of Mathlib's `Set.Ioi` on `ℝ`,
whose order instances lead to the unexposed `Real.instLT`: morew's `MorewTest/NLP.lean`). The
native engine's caches outlived neither the option nor the kernel environment's diagnostics, so
the second run tried `instLTR` again and slean printed "instLTR ↦ 2".

A child `lean` compiles the module `NativeUnfoldAxiomsNoteA` and then elaborates a module that
imports it, and its output is printed.
-/

def moduleA : String := "module

public structure R where
  x : Nat

@[no_expose] private def lt : R → R → Prop
  | ⟨a⟩, ⟨b⟩ => a < b

@[no_expose] public instance instLTR : LT R := ⟨lt⟩

public class MyOrder (α : Type) extends LT α

public instance instMyOrderR : MyOrder R := {}

public class MyOrder2 (α : Type) extends MyOrder α

public instance instMyOrder2 {α : Type} [MyOrder α] : MyOrder2 α := {}

@[expose] public def SetOf (p : R → Prop) : R → Prop := p
@[expose] public def Ioi (a : R) : R → Prop :=
  SetOf fun x => @LT.lt R (@MyOrder2.toMyOrder R instMyOrder2).toLT a x
@[expose] public def Icc (a b : R) : R → Prop := SetOf fun x => a.x ≤ x.x ∧ x.x ≤ b.x
@[expose] public def IsOpenR (s : R → Prop) : Prop := ∃ y, s y
public theorem isOpen_Ioi (a : R) : IsOpenR (Ioi a) := ⟨⟨a.x + 1⟩, sorry⟩
"

def moduleB : String := "module

import NativeUnfoldAxiomsNoteA

example (a b : R) : IsOpenR (Icc a b) := (isOpen_Ioi a : IsOpenR (Ioi a))
"

/-- What a child `lean` prints for `args`, this directory on the search path. -/
def child (args : Array String) : IO String := do
  let cwd ← IO.currentDir
  let path := match ← IO.getEnv "LEAN_PATH" with
    | some p => s!"{cwd}:{p}"
    | none => cwd.toString
  let o ← IO.Process.output {
    cmd := (← IO.appPath).toString
    args
    env := #[("LEAN_PATH", some path)]
  }
  return s!"{o.stdout}{o.stderr}exit code {o.exitCode}"

#eval show IO Unit from do
  IO.FS.writeFile "NativeUnfoldAxiomsNoteA.lean" moduleA
  IO.FS.writeFile "NativeUnfoldAxiomsNoteB.lean" moduleB
  let a ← child #["-o", "NativeUnfoldAxiomsNoteA.olean", "NativeUnfoldAxiomsNoteA.lean"]
  IO.println a
  IO.println (← child #["NativeUnfoldAxiomsNoteB.lean"])
