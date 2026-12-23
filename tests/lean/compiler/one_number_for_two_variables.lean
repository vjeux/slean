import Lean
/-!
Code that a metaprogram adds to a module by itself (`declMapExt.addEntry`): Lean's compiler didn't make it, and its checker
never saw it. One number stands for two variables here, in two alternatives of a `case`, and for two join points. Lean's
interpreter keeps a value by the number and runs it. Compiled code went by the number, too, for all that it knew of a
variable: once `scaled` had run often, `scaled 20 300` was 5120, not 5800, and `native_decide` proved `False` (spec 015 FR97).
-/

open Lean IR

abbrev object := IRType.tobject
def call (f : Name) (xs : Array Nat) : IR.Expr := .fap f (xs.map fun i => .var ⟨i⟩)
def number (n : Nat) : IR.Expr := .lit (.num n)
def small (c : Name) (i : Nat) : CtorInfo := { name := c, cidx := i, size := 0, usize := 0, ssize := 0 }
def pair : CtorInfo := { name := ``Prod.mk, cidx := 0, size := 2, usize := 0, ssize := 0 }

/-- `f x y := if x < 10 then low else high`: `x` is x_1 and `y` is x_2 -/
def branches (f : Name) (high low : FnBody) : Decl :=
  let param (i : Nat) : IR.Param := { x := ⟨i⟩, borrow := false, ty := object }
  .fdecl f #[param 1, param 2] object
    (.vdecl ⟨3⟩ .tagged (number 10) <| .vdecl ⟨4⟩ .uint8 (call ``Nat.decLt #[1, 3]) <|
      .case ``Bool ⟨4⟩ .uint8 #[.ctor (small ``Bool.false 0) high, .ctor (small ``Bool.true 1) low])
    { maxJp := 2, maxVar := 12 }

def binds (x : Nat) (e : IR.Expr) (b : FnBody) (ty := object) : FnBody := .vdecl ⟨x⟩ ty e b
def returns (x : Nat) : FnBody := .ret (.var ⟨x⟩)

/-- x_7 is `y - 10` in the one, the number 256 in the other. -/
@[noinline] def scaled (x y : Nat) : Nat := if x < 10 then x * 256 else x * (y - 10)
def scaledCode := branches ``scaled
  (binds 7 (call ``Nat.sub #[2, 3]) <| binds 8 (call ``Nat.mul #[1, 7]) <| returns 8)
  (binds 7 (number 256) (ty := .tagged) <| binds 9 (call ``Nat.mul #[1, 7]) <| returns 9)

/-- The other way round. -/
@[noinline] def scaled' (x y : Nat) : Nat := if x < 10 then x * (y - 10) else x * 256
def scaledCode' := branches ``scaled'
  (binds 7 (number 256) (ty := .tagged) <| binds 9 (call ``Nat.mul #[1, 7]) <| returns 9)
  (binds 7 (call ``Nat.sub #[2, 3]) <| binds 8 (call ``Nat.mul #[1, 7]) <| returns 8)

/-- x_7 is a pair in the one, a truth value in the other. -/
@[noinline] def mixed (x y : Nat) : Nat := if x < 10 then (if y ≤ x then 1 else 2) else x + y
def mixedCode := branches ``mixed
  (binds 7 (.ctor pair #[.var ⟨1⟩, .var ⟨2⟩]) (ty := .object) <| binds 8 (.proj 0 ⟨7⟩) <| binds 9 (.proj 1 ⟨7⟩) <|
    binds 10 (call ``Nat.add #[8, 9]) <| returns 10)
  (binds 7 (call ``Nat.decLe #[2, 1]) (ty := .uint8) <| .case ``Bool ⟨7⟩ .uint8 #[
    .ctor (small ``Bool.false 0) (binds 11 (number 2) (ty := .tagged) <| returns 11),
    .ctor (small ``Bool.true 1) (binds 12 (number 1) (ty := .tagged) <| returns 12)])

/-- block_1 adds in the one, multiplies in the other. -/
@[noinline] def jumps (x y : Nat) : Nat := if x < 10 then y * y else y + y
def jumpsCode :=
  let jumping (f : Name) (z r : Nat) : FnBody :=
    .jdecl ⟨1⟩ #[{ x := ⟨z⟩, borrow := false, ty := object }] (binds r (call f #[z, z]) <| returns r) (.jmp ⟨1⟩ #[.var ⟨2⟩])
  branches ``jumps (jumping ``Nat.add 7 8) (jumping ``Nat.mul 9 10)

run_meta modifyEnv fun env => [scaledCode, scaledCode', mixedCode, jumpsCode].foldl declMapExt.addEntry env

def often (f : Nat → Nat → Nat) : Nat → Nat → Nat
  | 0, a => a
  | k + 1, a => often f k (a + f 5 100 % 7 + f 20 300 % 7)
def all : List Nat := [scaled, scaled', mixed, jumps].flatMap fun f => [f 5 100, f 20 300, f 9 (2 ^ 64), f 10 (2 ^ 64)]

#eval all
#eval [scaled, scaled', mixed, jumps].map (often · 60000 0)
#eval all

theorem scaled_val : scaled 20 300 = 5800 := by decide
theorem ran : (often scaled 60000 0 == 0) = false := by native_decide
theorem wrong : (scaled 20 300 == 5800) = false := by native_decide
theorem absurd' : False := by
  have w := wrong
  rw [scaled_val] at w
  exact absurd w (by decide)
#print axioms absurd'
