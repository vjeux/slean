import Lean
/-!
`cargo xtask oracle options` (spec 040 FR127) asks this file with every value of every option. Errors in what macros expand to.
-/
macro "foo%" t:term : term => `(⟨_, $t⟩)
macro "mytac" t:term : tactic => `(tactic| exact $t)
macro "two" : tactic => `(tactic| (skip; omega))
macro "sim" : tactic => `(tactic| simp only [Nat.add_comm])
macro "dec%" : term => `(by decide)
macro "gr%" : term => `(by grind)
macro "rw%" h:term : term => `(by rw [$h:term])
macro "intr" : tactic => `(tactic| intro a b c)
example : ∃ x : Nat, x > 3 := foo% (by omega)
example (x : Nat) : x = 1 := dec%
example : 1 = 2 := dec%
example (p : Prop) : p := gr%
example (x : Nat) : x = 1 := by mytac rfl
example (x : Nat) : x = 1 := by two
example (x : Nat) (h : x = 3) : x = 1 := rw% h
example (x : Nat) : x = 1 := by sim
example (x : Nat) : x = 1 := by intr
example (x : Nat) : x = 1 := by mytac (by decide)
example (x : Nat) : x = 1 := by mytac (by simp)
macro "nat%" : term => `(by native_decide)
example (x : Nat) : x = 1 := nat%
example : 1 = 2 := nat%
macro "bv%" : term => `(by bv_decide)
example (x : BitVec 8) : x = 1 := bv%
macro "ind" x:ident : tactic => `(tactic| induction $x:ident with | zero => rfl)
example (x : Nat) : x = 1 := by ind x
macro "cs" x:ident : tactic => `(tactic| cases $x:ident <;> done)
example (x : Nat) : x = 1 := by cs x
macro "gd%" : term => `(by exact no_such_name)
example (x : Nat) : x = 1 := gd%
macro "ov%" : term => `((fun x => x.foo) 1)
#check ov%
macro "nd" : command => `(def f (n : Nat) : Nat := f (n + 1))
nd
macro "st" : command => `(structure S where (x : Nat) (y : Foo))
st
macro "ih" : command => `(instance : Inhabited Empty := inferInstance)
ih
macro "thm" : command => `(theorem foo : 1 = 2 := by decide)
thm
macro "conv%" : term => `(by conv => lhs; rw [foo])
example (x : Nat) : x + 0 = x := conv%
macro "np%" : term => `(fun (x : Nat) => match x with | 0, 1 => 1 | n => 2)
#check np%
macro "ex%" : term => `(exact?%)
example : 1 = 2 := ex%
macro "nc%" h:term : term => `(mod_cast $h)
example (a b : Nat) (h : a = b) : (a : Int) = b + 1 := nc% h
macro "nc2%" : term => `(mod_cast no_such)
example (a b : Nat) : (a : Int) = b + 1 := nc2%
macro "lr" : command => `(syntax:50 term " +++ " term : term)
lr
macro "accl" : command => `(inductive Foo : Type | mk (x : Type) : Foo)
accl
macro "accl2" : command => `(structure Foo2 : Type where (x : Type))
accl2
macro "inh" : command => `(structure P (α : Type) where (x : α) (x : α))
inh
macro "pat" : command => `(grind_pattern no_such => x)
pat
macro "nonm" : command => `(inductive T | a (x : Empty) deriving Nonempty)
nonm
macro "pm%" : term => `(match (1 : Nat) with | 0 | 1, 2 => 1 | _ => 2)
#check pm%
macro "fpr" : command => `(theorem foo (x : Nat) : x = 1 := by decide)
fpr
macro "fl" : command => `(syntax (name := q) "a b" term : term)
fl
macro "atm" : command => `(syntax "" : term)
atm
macro "lft" : command => `(syntax term " foo " : command)
lft
macro "hv" : command => `(theorem foo2 : (x : Nat) = x := rfl)
hv
