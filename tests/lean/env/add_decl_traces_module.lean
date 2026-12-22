module

/-!
`addDeclCore`'s exporting traces under the module system in Rust (spec 017 FR15).
-/

set_option trace.addDecl true in
public theorem t1 : True := trivial

set_option trace.addDecl true in
public def d1 : Nat := 1

set_option trace.addDecl true in
@[expose] public def d2 : Nat := 2

set_option trace.addDecl true in
def d3 : Nat := 3
