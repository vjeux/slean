import Lean
/-!
Adversarial elaborator test (spec 040 FR92, spec 023 FR1): names. Which declaration a name means: the
innermost namespace first, `open` in each of its forms, `export`, `private` and `protected`, `_root_`,
dotted names split into a name and fields, a local variable over a constant, sections and their
variables, `end` with several names, aliases, overloads and how they are resolved, generalized
field notation through definitions and parents, and what an unknown name's error suggests.
-/
open Lean

def top := "root top"
namespace A
def top := "A.top"
def x := "A.x"
protected def guarded := "A.guarded"
private def hidden := "A.hidden"
namespace B
def x := "A.B.x"
def y := "A.B.y"
#eval (top, x, _root_.top, _root_.A.x, A.x, B.x, A.B.x)
#eval guarded
#eval A.guarded
#eval hidden
end B
#eval (x, B.x)
#eval guarded
#eval y
end A
#eval A.hidden
#eval A.x
#eval x
section
open A
#eval (x, B.y, top)
#eval guarded
#eval A.top
end
section
open A.B A
#eval x
#eval y
#eval top
end
section
open A hiding x
#eval x
#eval top
open A hiding nothere
end
section
open A (x)
#eval x
#eval B.x
open A (x nothere)
end
section
open A renaming x → z, top → t
#eval (z, t)
#eval x
end
section
open A.B in
#eval y
#eval y
open Missing
open A Missing in
#eval x
end
namespace A.C.D
def deep := "A.C.D.deep"
end C.D
#eval (C.D.deep, x)
end A
namespace P.Q
end P
end Q
end P.Q
#where
end P
#where
namespace P
section S
def inS := 1
end P
end S
#eval inS
end P
#eval P.inS
section
end X
section X
end
end X
section Y.Z
end Y.Z
namespace «odd name».«1»
def «+» := 7
end «odd name».«1»
#eval «odd name».«1».«+»

/-! `export`, and what an exported name is under each opening. -/
namespace Src
def e1 := 1
def e2 := 2
end Src
namespace Dst
export Src (e1 e2)
#eval e1
end Dst
#eval Dst.e1
#eval e1
section
open Dst
#eval (e1, e2)
#print e1
end
export Src (e2)
#eval e2
export Src (e3)
def Dst.e1 := 10
section
open Dst
#eval e1
end

/-! Overloads. -/
namespace O1
def f (n : Nat) := n + 1
def g := 1
def h (n : Nat) := n
end O1
namespace O2
def f (s : String) := s ++ "!"
def g := "one"
def h (n : Nat) := n + 100
end O2
open O1 O2 in
#eval (f 1, f "a")
open O1 O2 in
#eval f true
open O1 O2 in
#eval (g : Nat)
open O1 O2 in
#eval (g : String)
open O1 O2 in
#eval g
open O1 O2 in
#eval h 1
open O1 O2 in
#check f
open O1 O2 in
example : f 1 = 2 := by unfold f; rfl
open O1 O2 in
example : f 1 = 2 := by simp [f]

/-! Fields. -/
structure Base where (n : Nat)
structure Mid extends Base where (m : Nat)
structure Top extends Mid where (t : Nat)
def Base.double (b : Base) := b.n * 2
def Base.addTo (k : Nat) (b : Base) := k + b.n
def Mid.sum (x : Mid) := x.n + x.m
def Mid.two (x y : Mid) := x.m + y.m
def Top.double (t : Top) := "top's"
abbrev Alias := Mid
def Alias.only (a : Alias) := a.m
def Hides := Mid
def Hides.own (h : Hides) := Mid.m h
def v : Top := { n := 1, m := 2, t := 3 }
#eval (v.n, v.m, v.t, v.double, v.toMid.double, v.toBase, v.sum, v.addTo 10, v.1, v.2)
#eval v.nothing
#eval v.4
#eval v.two v
#eval (v.toMid : Alias).only
#eval (v.toMid : Alias).sum
#eval (v.toMid : Hides).own
#eval (v.toMid : Hides).sum
#eval v.toMid.only
#eval (3).succ
#eval 3.succ
#eval (3 : Nat).toString.length
#eval [1, 2].map (·.succ) |>.length
#eval (· + 1) <| 2
#eval (fun x => x.n) v
#eval "abc".length.pred.repeat (· + 2) 1
def Nat.mine (a b : Nat) := a * 10 + b
#eval (1).mine 2
#eval Nat.mine 1 (b := 2)
#eval (1).mine (b := 2)
#eval (1).mine (a := 2)
def Function.twice (f : α → α) (x : α) := f (f x)
#eval Nat.succ.twice 1
#eval (Nat.succ).twice 1
#eval (fun x : Nat => x).twice 1
inductive Shape | circle (r : Nat) | square (a : Nat) deriving Repr
def Shape.unit : Shape := .circle 1
def Shape.scale (k : Nat) : Shape → Shape | circle r => .circle (k * r) | .square a => square (k * a)
#eval (.unit : Shape)
#eval (.scale 2 .unit : Shape)
#eval (.nothing : Shape)
#eval .unit
#eval (.unit.scale 2 : Shape)
#eval [.unit, .square 3] |>.map (Shape.scale 2)
example : Shape := .circle (.succ 3)
example : Option Shape := some .unit
example : Nat → Shape := .circle
example : Shape × Shape := (.unit, .circle .zero)

/-! Local names over global ones, and names that hold dots. -/
def y.z := "global y.z"
example (y : Nat × Nat) : Nat := y.1
example (y : Nat) : String := y.z
#eval let y := 5; y.z
#eval let y := 5; _root_.y.z
#eval (fun top => top ++ "?") "local"
#eval (fun A => A.x) v
example (A : Mid) : Nat := A.n
#eval let A := v; A.x
example (Nat : Type) (x : Nat) : Nat := x
example (Nat : Type) (x : _root_.Nat) : _root_.Nat := x
theorem A.x.y : 1 = 1 := rfl
#check A.x.y
#check (A.x).y
#check A.x.length
variable (n : Nat) in
#check n.succ.pred.x

/-! Sections and variables. -/
section Vars
variable (a : Nat) {b : Nat} [inst : Inhabited Nat] (h : a = b)
def usesA := a
def usesB := b
def usesNone := 1
theorem usesH : b = a := h.symm
theorem inProof : a = a := by have := h; rfl
include h in
theorem included : a = a := by have := h; rfl
omit inst in
theorem omitted : a = a := rfl
#check @usesA
#check @usesB
#check @usesNone
#check @usesH
#check @included
#check @omitted
variable {a}
def nowImplicit := a
#check @nowImplicit
variable (a) (c : Fin a)
def dependent := c
#check @dependent
variable (a : String)
def shadowed := a
#check @shadowed
end Vars
#check a

/-! What is suggested, and what a declaration's own name may be. -/
#check Nat.sucd
#check List.lenght
#check A.xx
#check Strin
#eval Nat.add' 1 2
example : natt := 1
theorem _root_.A.fromRoot : 1 = 1 := rfl
namespace N
theorem _root_.outside : 1 = 1 := rfl
def _root_ := 1
def N := 1
#check outside
#check N
#check N.N
end N
def A.top := 1
private def A.hidden := 2
#eval A.hidden
protected private def both := 1
#eval 1
private protected def both' := 1
#eval both'
def instHAdd := 1
#eval 1 + instHAdd
def Nat.rec := 1
def rec := 1
#eval rec
def a.b.c := 1
def a.b := 2
#eval (a.b.c, a.b)
export a (b)
#eval b
example : 1 = 1 := by exact A.fromRoot
#print A.fromRoot
#synth Inhabited Nat
#where
