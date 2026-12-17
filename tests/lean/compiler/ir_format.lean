import Lean
/-!
`Lean.Compiler.IR.Format`'s private formatters (`formatArg`, `formatLitVal`, `formatCtorInfo`,
`formatExpr`, `formatIRType`, `formatParam`) reached by name from user code that inlines their
`ToFormat` instances (spec 040 FR33: such marks are live), and through the IR result trace.
-/

open Lean IR

#eval format (Arg.var ⟨3⟩)
#eval format Arg.erased
#eval format (LitVal.num 42)
#eval format (LitVal.str "hi\n\"x\"")
#eval format ({ name := `Foo.mk, cidx := 1, size := 2, usize := 1, ssize := 8 } : CtorInfo)
#eval format ({ name := `Bar.mk, cidx := 0, size := 0, usize := 0, ssize := 0 } : CtorInfo)
#eval format (Expr.fap `f #[.var ⟨1⟩, .erased])
#eval format (Expr.pap `g #[.var ⟨2⟩])
#eval format (Expr.ap ⟨5⟩ #[.var ⟨1⟩])
#eval format (Expr.proj 0 ⟨2⟩)
#eval format (Expr.uproj 1 ⟨2⟩)
#eval format (Expr.sproj 2 8 ⟨3⟩)
#eval format (Expr.ctor { name := `Foo.mk, cidx := 1, size := 2, usize := 0, ssize := 0 } #[.var ⟨1⟩, .erased])
#eval format (Expr.reset 2 ⟨4⟩)
#eval format (Expr.reuse ⟨4⟩ { name := `Foo.mk, cidx := 1, size := 2, usize := 0, ssize := 0 } true #[.var ⟨1⟩])
#eval format (Expr.box .uint8 ⟨1⟩)
#eval format (Expr.unbox ⟨1⟩)
#eval format (Expr.lit (.num 7))
#eval format (Expr.lit (.str "s"))
#eval format (Expr.isShared ⟨9⟩)
#eval toString (Expr.lit (.num 5))
#eval format IRType.tobject
#eval format IRType.object
#eval format IRType.uint8
#eval format IRType.usize
#eval format IRType.float
#eval format IRType.float32
#eval format IRType.erased
#eval format IRType.tagged
#eval format IRType.void
#eval format (IRType.struct (some `S) #[.uint8, .object])
#eval format (IRType.struct none #[.uint16])
#eval format (IRType.union `U #[.object, .uint64])
#eval toString IRType.uint32
#eval format ({ x := ⟨1⟩, borrow := true, ty := .object } : Param)
#eval format ({ x := ⟨2⟩, borrow := false, ty := .uint64 } : Param)

set_option trace.compiler.ir.result true in
def foo (x : Nat) (s : String) : Nat × String := (x + 1, s ++ "!")

set_option trace.compiler.ir.result true in
def bar (xs : Array UInt8) (i : USize) (f : Float) : UInt8 × Float :=
  (xs[i.toNat]!, f * 2.5)
