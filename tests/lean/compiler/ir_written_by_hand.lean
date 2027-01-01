import Lean
/-!
spec 003 FR30: IR that a metaprogram writes. Lean's compiler gives each variable and each join point a number of its own, and a
`case` its default alternative at the end; the interpreter needs neither, and compiled code does the same as it.
-/
open Lean Meta IR

def v (i : Nat) : VarId := ⟨i⟩
def j (i : Nat) : JoinPointId := ⟨i⟩
def num (n : Nat) : IR.Expr := .lit (.num n)
def p (i : Nat) (ty : IRType := .tobject) : Param := { x := v i, borrow := false, ty }
def lt (i : Nat) (e : IR.Expr) (b : FnBody) (ty : IRType := .tobject) : FnBody := .vdecl (v i) ty e b
def add (a b : Nat) : IR.Expr := .fap ``Nat.add #[.var (v a), .var (v b)]
def ret (i : Nat) : FnBody := .ret (.var (v i))
def jmp (i : Nat) (xs : List Nat) : FnBody := .jmp (j i) (xs.map (Arg.var ∘ v)).toArray

@[noinline] def f1 (n : Nat) : Nat := n
@[noinline] def f2 (n : Nat) : Nat := n
@[noinline] def f3 (n : Nat) : Nat := n
@[noinline] def f4 (n : Nat) : Nat := n
@[noinline] def f5 (n : Nat) : Nat := n
@[noinline] def f6 (n : Nat) : Nat := n
@[noinline] def f7 (b : Bool) : Nat := cond b 1 2
@[noinline] def f8 (b : Bool) : Nat := cond b 1 2
@[noinline] def f9 (n : Nat) : Nat := n
@[noinline] def g1 (n : Nat) : Nat := n
@[noinline] def g2 (n : Nat) : Nat := n

def put (n : Name) (b : FnBody) (ps := #[p 1]) : MetaM Unit :=
  modifyEnv fun env => declMapExt.addEntry env (.fdecl n ps .tobject b (by first | exact {} | exact { maxJp := 10, maxVar := 10 }))

run_meta
  -- a variable's number twice
  put ``f1 <| lt 2 (num 5) <| lt 2 (add 2 1) <| ret 2
  -- the parameter's number for a variable
  put ``f2 <| lt 1 (num 7) <| ret 1
  -- a join point's number twice, the second one is nearer
  put ``f3 <| .jdecl (j 1) #[p 2] (ret 2) <| .jdecl (j 1) #[p 2] (lt 3 (num 100) <| lt 4 (add 2 3) <| ret 4) <| jmp 1 [1]
  -- one inside the other one of the same number
  put ``f4 <| .jdecl (j 1) #[p 2] (.jdecl (j 1) #[p 3] (lt 4 (num 5) <| lt 5 (add 3 4) <| ret 5) <| jmp 1 [2]) <| jmp 1 [1]
  -- the outer one again after a block that had one of its number
  put ``f5 <| .jdecl (j 1) #[p 2] (lt 3 (num 1000) <| lt 4 (add 2 3) <| ret 4) <|
    .jdecl (j 2) #[p 5] (.jdecl (j 1) #[p 6] (ret 6) <| jmp 1 [5]) <| jmp 1 [1]
  -- a join point's parameter with the number of a variable in use
  put ``f6 <| lt 2 (num 30) <| .jdecl (j 1) #[p 2] (lt 3 (add 2 1) <| ret 3) <| jmp 1 [1]
  -- two alternatives for one constructor, and a default one before a constructor's
  put ``f7 (.case ``Bool (v 1) .uint8 #[.ctor { name := ``Bool.false, cidx := 0, size := 0, usize := 0, ssize := 0 } (lt 2 (num 1) <| ret 2),
    .ctor { name := ``Bool.true, cidx := 1, size := 0, usize := 0, ssize := 0 } (lt 2 (num 2) <| ret 2),
    .ctor { name := ``Bool.true, cidx := 1, size := 0, usize := 0, ssize := 0 } (lt 2 (num 3) <| ret 2)]) #[p 1 .uint8]
  put ``f8 (.case ``Bool (v 1) .uint8 #[.default (lt 2 (num 4) <| ret 2),
    .ctor { name := ``Bool.true, cidx := 1, size := 0, usize := 0, ssize := 0 } (lt 2 (num 5) <| ret 2)]) #[p 1 .uint8]
  -- nothing but a default one
  put ``f9 <| .case ``Nat (v 1) .tobject #[.default (lt 2 (num 9) <| ret 2)]
  -- one variable for both arguments, a call whose result is dropped, and a closure
  put ``g1 <| lt 2 (.fap ``f1 #[.var (v 1)]) <| lt 3 (add 1 1) <| ret 3
  put ``g2 <| lt 2 (.pap ``Nat.add #[.var (v 1)]) <| lt 3 (.ap (v 2) #[.var (v 1)]) <| ret 3

#eval (f1 3, f2 3, f3 3, f4 3, f5 3, f6 3)
#eval (f7 true, f7 false, f8 true, f8 false, f9 3)
#eval (g1 3, g2 4)
-- hot, so that the functions are compiled
def many (f : Nat → Nat) : Nat := (List.range 3000).foldl (fun s i => s + f i) 0
#eval [many f1, many f2, many f3, many f4, many f5, many f6, many f9, many g1, many g2]
#eval (List.range 3000).foldl (fun s i => s + f7 (i % 2 == 0) + f8 (i % 3 == 0)) 0
