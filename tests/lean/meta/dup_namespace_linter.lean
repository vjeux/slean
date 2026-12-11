/-! The duplicated-namespace linter (its linter object and run body) against Lean: a declaration
name repeating a namespace component, the same through `namespace`, several in one `mutual`, a
clean name, and the option off. -/

set_option linter.extra.dupNamespace true

def Foo.Foo.bar : Nat := 1

namespace Baz
def Baz.qux : Nat := 2
theorem Baz.qux_eq : Baz.qux = 2 := rfl
end Baz

mutual
def A.A.f : Nat → Nat
  | 0 => 0
  | n + 1 => A.A.g n
def A.A.g : Nat → Nat
  | 0 => 1
  | n + 1 => A.A.f n
end

def Clean.name : Nat := 3

set_option linter.extra.dupNamespace false in
def Quiet.Quiet.x : Nat := 4
