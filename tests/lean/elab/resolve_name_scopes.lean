/-!
Name resolution where its answers depend on the scope and on the environment, and where
`resolveLocalName`'s `globalDeclFound` decides which declaration an identifier names.

`resolveLocalName` resolves each prefix of an identifier globally only to learn whether to skip
the auxiliary declarations of the definitions being elaborated; slean runs those resolutions only
when an auxiliary declaration would match (aStructPerfIssue, #1850, #3079 below). `resolveGlobalName`
answers come from a per-scope memo: the same identifier must resolve again after the environment,
the namespace, the open declarations or `backward.privateInPublic` change.

spec 023 FR7: name resolution's shortcuts.
-/

-- aStructPerfIssue: `foo.aux` is the global `foo.aux`, not the projection `aux` of `foo`.
def foo.aux := 1
def foo : Nat → Nat
  | n => foo.aux + n
#eval foo 2

-- #3079: a local shadows a global of the same name.
def baz : Nat := 1
def bar : Nat :=
  baz.add 1
where
  baz := 10
#eval bar

-- #1850: `m` is the `where` declaration, also under projections.
def sum3 : Nat :=
  let n := 0
  n.succ + (m |>.succ) + m.succ
where
  m := 1
#eval sum3

-- A recursive call next to a global sharing its prefix.
def rec1.helper (n : Nat) : Nat := n + 100
def rec1 : Nat → Nat
  | 0 => rec1.helper 0
  | n + 1 => rec1 n + 1
#eval rec1 3

-- The same identifiers resolved again after the environment changes.
def a : Nat := 1
#eval a
namespace X
#eval a
def a : Nat := 2
#eval a
#eval _root_.a
end X
#eval a
open X in
#check a
open X (a) in
#eval a
open X renaming a → b in
#eval b
#eval X.a

-- Namespaces and open declarations, repeatedly.
namespace P.Q
def c : Nat := 3
end P.Q
namespace P
#eval Q.c
end P
section
open P
#eval Q.c
open P.Q
#eval c
end
#eval P.Q.c

-- Private declarations.
private def hidden : Nat := 7
#eval hidden
namespace Y
private def hidden2 : Nat := 8
#eval hidden2
end Y
#eval Y.hidden2

-- Projections after a global prefix, and an unknown identifier.
def str : String := "abc"
#eval str.length
#eval str.toList.length
#check (fun (s : String) => s.length)
example : Nat := nope
