import Lean
set_option trace.Compiler.saveBase true
set_option trace.Compiler.saveMono true
set_option trace.Compiler.saveImpure true
set_option trace.compiler.ir.result true
namespace Demo
def map (f : α → β) : List α → List β
  | [] => []
  | a :: as => f a :: map f as
end Demo
def addMul (x y : UInt32) (p : UInt32 × UInt32) : UInt32 := x + y * p.1
#eval Demo.map (· * 10) [1,2,3]
