/-!
Functions that Lean's compiler makes no boxed version of, since they take and return objects that they own (spec 015
FR10), and others that this module declares under such a version's name. `r._redArg` is `r` without the argument that it
does not use.
-/
namespace Shared

@[noinline] def g (x : List Nat) : List Nat := 1 :: x
@[noinline] def g._boxed (x : List Nat) : List Nat := 2 :: x

@[noinline] def r (_y : Nat) (x : List Nat) : List Nat := 1 :: x
@[noinline] def r._redArg._boxed (_y : Nat) (x : List Nat) : List Nat := 2 :: x

@[noinline] def c : List Nat := [1]
@[noinline] def c._boxed : List Nat := [2]

def within (n : Nat) : Nat := (g []).length + (r n []).length + c.length + n

end Shared
