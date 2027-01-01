import Lean
/-! Names that read alike, and functions under them. -/
open Lean
unsafe def asNatImpl (i : Int) : Nat := unsafeCast i
@[implemented_by asNatImpl] opaque asNat (i : Int) : Nat
/-- `n` as an object: what a sum with a number below zero is, however small. -/
@[noinline] def asObject (n : Nat) : Nat := asNat (-(2 ^ 40)) + (2 ^ 40 + n)
inductive Made | anonymous | str (p : Name) (s : String) (h : UInt64) | num (p : Name) (n : Nat) (h : UInt64)
unsafe def holdingImpl (n : Name) (h : UInt64) : Name := match n with
  | .anonymous => n
  | .str p s => unsafeCast (Made.str p s h)
  | .num p k => unsafeCast (Made.num p k h)
/-- `n` as an object that holds the hash `h`. -/
@[implemented_by holdingImpl] opaque holding (n : Name) (h : UInt64) : Name
/-- The function `odd.5`, and others that read like it. -/
def called : List Name := [.num `odd 5, .num `odd (asObject 5), holding (.num `odd 5) 42, .num `odd (asNat (-(2 ^ 31) - 5)), .num `odd (asNat (2 ^ 31 + 5)), .num `odd (2 ^ 31 + 5)]
def callers : List Name := [`c0, `c1, `c2, `c3, `c4, `c5]
open IR
def fn (n : Name) (k : Nat) : Decl := .fdecl n #[{ x := ⟨1⟩, borrow := false, ty := .object }] .object
  (.vdecl ⟨2⟩ .object (.lit (.num k)) <| .vdecl ⟨3⟩ .object (.fap ``Nat.add #[.var ⟨1⟩, .var ⟨2⟩]) <| .dec ⟨1⟩ 1 true false <| .ret (.var ⟨3⟩)) (by first | exact {} | exact { maxJp := 0, maxVar := 20 })
def call (n f : Name) : Decl := .fdecl n #[{ x := ⟨1⟩, borrow := false, ty := .object }] .object (.vdecl ⟨2⟩ .object (.fap f #[.var ⟨1⟩]) <| .ret (.var ⟨2⟩)) (by first | exact {} | exact { maxJp := 0, maxVar := 20 })
def loop (f : Nat → Nat) : Nat → Nat → Nat
  | 0, acc => acc
  | n + 1, acc => loop f n (f acc % 1000003)
