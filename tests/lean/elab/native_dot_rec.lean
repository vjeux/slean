/-!
Native-arena elaboration (spec 027 FR29): dot notation inside a recursive declaration's body
elaborates natively, except an access `resolveLValAux` resolves to a local recursive call
(`localRec`), which Lean's elaborator elaborates.
-/

structure S where
  n : Nat

def S.double (s : S) : Nat := s.n + s.n

def sumLen : List Nat → Nat
  | [] => 0
  | x :: rest => x + sumLen rest + rest.length

namespace S
def iter : S → Nat → Nat
  | s, 0 => s.double
  | s, k + 1 => s.iter k + s.n
end S

theorem sumLen_nil : sumLen [] = 0 := rfl

def lenTwice (xs : List Nat) : Nat :=
  match xs with
  | [] => 0
  | _ :: t => xs.length + lenTwice t
