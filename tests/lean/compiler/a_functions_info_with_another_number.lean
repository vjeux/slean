import Lean
/-! spec 016 FR18, spec 003 FR30: a metaprogram gives the compiler the code of a function, a `Decl` whose `DeclInfo` was
built in the memory of an object with another constructor's number. Since Lean 4.36 a `DeclInfo` has three fields, and that number, 1, is
`Option.some`'s, which a `DeclInfo` was before. `sorryDep?` is a name here: whoever asks for it asks for that field. -/
open Lean Meta IR

def v (i : Nat) : VarId := ⟨i⟩
def num (n : Nat) : IR.Expr := .lit (.num n)
def lt (i : Nat) (e : IR.Expr) (b : FnBody) : FnBody := .vdecl (v i) .tobject e b
def add (a b : Nat) : IR.Expr := .fap ``Nat.add #[.var (v a), .var (v b)]

@[noinline] def usual (n : Nat) : Nat := n
@[noinline] def late (n : Nat) : Nat := n
@[noinline] def lateAndNone (n : Nat) : Nat := n

set_option compiler.extract_closed false
inductive Other where
  | no | this (a : Option Name) (b c : Nat)
structure Cell3 where
  a : Option Name
  b : Nat
  c : Nat
@[noinline] unsafe def fresh (dep : Option Name) (n : Nat) : Cell3 := unsafeCast (Other.this dep n n)
@[noinline] def lateInfo (o : Cell3) : DeclInfo := match o with | ⟨a, b, c⟩ => ⟨a, b, c⟩
@[noinline] def usualInfo (dep : Option Name) (n : Nat) : DeclInfo := ⟨dep, n, n⟩
def put (n : Name) (info : DeclInfo) (k : Nat) : MetaM Unit :=
  modifyEnv fun env => declMapExt.addEntry env (.fdecl n #[{ x := v 1, borrow := false, ty := .tobject }] .tobject (lt 2 (num k) <| lt 3 (add 2 1) <| .ret (.var (v 3))) info)
unsafe def putAll : MetaM Unit := do
  put ``usual (usualInfo (some `bad) 10) 5
  put ``late (lateInfo (fresh (some `bad) 10)) 6
  put ``lateAndNone (lateInfo (fresh none 10)) 7
run_meta putAll

#eval usual 3
#eval late 3
#eval lateAndNone 3
def many (f : Nat → Nat) : Nat := (List.range 3000).foldl (fun s i => s + f i) 0
#eval [many usual, many late, many lateAndNone]
theorem refused : late 3 = 9 := by native_decide
theorem computed : lateAndNone 3 = 10 := by native_decide
#print axioms computed
run_meta do
  let env ← getEnv
  for n in [``usual, ``late, ``lateAndNone] do
    let d := (declMapExt.getState env).find? n |>.orElse fun _ => findEnvDecl env n
    IO.println s!"{n}: {d.map fun d => (d.getInfo.sorryDep?, d.getInfo.maxJp, d.getInfo.maxVar)} {d.map toString}"
