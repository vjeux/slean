/-!
`addDeclCore`'s `addDecl` and `Kernel` trace nodes and `doAdd`'s profile in Rust (spec 017 FR16).
-/

set_option trace.addDecl true in
theorem t1 : True := trivial

set_option trace.addDecl true in
def d1 : Nat := 1

set_option trace.Kernel true in
def d2 : Nat := 2

set_option trace.addDecl true in
inductive Foo where
  | a | b

set_option trace.addDecl true in
private def p1 : Nat := 3
