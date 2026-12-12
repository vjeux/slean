import Lean
/-!
spec 040 FR33: `Lean.IR.EmitLLVM.emitLhsSlot_` is reached by name from code Lean exports for
inlining (its `_boxed` form), so slean provides its symbol: a variable's type and slot from the
state's `var2val`, else the `unable to find variable` error. Checked against the reference.
-/
open Lean IR EmitLLVM

unsafe def runSlot (x : VarId) : CoreM String := do
  let llvmctx : LLVM.Context := unsafeCast (0 : USize)
  let ctx : EmitLLVM.Context llvmctx :=
    { env := ← getEnv, modName := `Test, llvmmodule := unsafeCast (0 : USize) }
  let entry : LLVM.LLVMType llvmctx × LLVM.Value llvmctx := (unsafeCast (11 : USize), unsafeCast (12 : USize))
  let st : EmitLLVM.State llvmctx :=
    { var2val := (({} : Std.HashMap VarId _).insert ⟨3⟩ entry).insert ⟨7⟩ (unsafeCast (21 : USize), unsafeCast (22 : USize)), jp2bb := {} }
  let r ← ((emitLhsSlot_ x).run' st |>.run ctx |>.run : IO _)
  match r with
  | .ok (t, v) => return s!"ok {t.ptr} {v.ptr}"
  | .error e => return s!"error {e}"

#eval unsafe runSlot ⟨3⟩
#eval unsafe runSlot ⟨7⟩
#eval unsafe runSlot ⟨5⟩
