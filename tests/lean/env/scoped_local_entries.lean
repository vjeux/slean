import Lean
/-!
Local and scoped entries of scoped environment extensions (Lean.ScopedEnvExtension) across scopes:
a declaration named `A.B.c` is elaborated in the implicit namespaces `A` and `A.B`, which
`end_local_scope` (`setDelimitsLocal`) makes transparent to local entries, so a local macro,
syntax or simp lemma declared under a compound name stays in effect after it; scoped entries
become active with `open`, and section-local entries end with their section. The Rust port once
cleared `delimitsLocal` on the wrong end of the scope stack, losing every local entry declared
under a compound name.
-/

local macro (name := hi) "test1" : term => `(42)
local macro (name := hi.there) "test2" : term => `(42)
local macro (name := hi.there.more) "test3" : term => `(42)
#check test1
#check test2
#check test3

def f (n : Nat) : Nat := n + 0
@[local simp] theorem Nat.Foo.f_eq (n : Nat) : f n = n := by simp [f]
example : f 3 = 3 := by simp

namespace N
scoped macro "sc" : term => `(7)
@[scoped simp] theorem g_eq : f 5 = 5 := rfl
end N
open N in #check sc
section
open N
example : f 5 = 5 := by simp only [g_eq]
#check sc
end

section
local macro "sec" : term => `(1)
#check sec
end

axiom A : Prop
namespace ex1
set_option linter.unusedVariables false in
@[local simp] axiom a : A ↔ True
example : A := by simp
end ex1
namespace ex2
open Nat in
@[local simp] axiom a : A ↔ True
example : A := by simp
end ex2
