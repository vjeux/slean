import Lean
open Lean

/-!
spec 002 FR16, spec 004 FR3: Lean/ToExpr.lean's nullary `ToExpr` instances are closed terms built
in Rust (`ToExpr.mk` of the closures of the functions or lambdas they wrap, and the type). Each
instance's `toExpr` and `toTypeExpr` here print slean's, compared with Lean's.
-/

#eval toExpr true
#eval toExpr false
#eval toTypeExpr Bool
#eval toExpr 'a'
#eval toTypeExpr Char
#eval toExpr ()
#eval toTypeExpr Unit
#eval toExpr (5 : Nat)
#eval toTypeExpr Nat
#eval toExpr "str"
#eval toTypeExpr String
#eval toExpr `a.b.c
#eval toExpr (Name.mkNum `a 3)
#eval toTypeExpr Name
#eval toExpr (FVarId.mk `x)
#eval toTypeExpr FVarId
#eval toExpr (Literal.natVal 3)
#eval toExpr (Literal.strVal "s")
#eval toTypeExpr Literal
#eval toExpr (System.FilePath.mk "dir/file.lean")
#eval toTypeExpr System.FilePath
#eval toExpr (200 : UInt8)
#eval toExpr (60000 : UInt16)
#eval toExpr (4000000000 : UInt32)
#eval toExpr (18000000000000000000 : UInt64)
#eval toExpr (7 : USize)
#eval toTypeExpr UInt64
#eval toExpr (3 : Int)
#eval toExpr (-3 : Int)
#eval toExpr (-100000000000000000000000 : Int)
#eval toTypeExpr Int
#eval toExpr (-128 : Int8)
#eval toExpr (127 : Int8)
#eval toExpr (-32768 : Int16)
#eval toExpr (-5 : Int32)
#eval toExpr (-9223372036854775808 : Int64)
#eval toExpr (-7 : ISize)
#eval toExpr (7 : ISize)
#eval toTypeExpr ISize
#eval toExpr (Syntax.Preresolved.namespace `Foo.Bar)
#eval toExpr (Syntax.Preresolved.decl `Foo.bar ["x", "y"])
#eval toTypeExpr Syntax.Preresolved

-- `instToExprListOfToLevel` and `instToExprOptionOfToLevel`.
#eval toExpr [1, 2, 3]
#eval toExpr ([] : List Nat)
#eval toTypeExpr (List String)
#eval toExpr (some 5)
#eval toExpr (none : Option Nat)
#eval toTypeExpr (Option (List Nat))
#eval toExpr [some 1, none]

-- `instToExprRat`.
#eval toExpr (3 : Rat)
#eval toExpr (-1/2 : Rat)
#eval toExpr (7/3 : Rat)
#eval toTypeExpr Rat
