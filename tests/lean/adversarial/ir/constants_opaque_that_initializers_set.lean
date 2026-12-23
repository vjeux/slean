/-!
Adversarial IR test (spec 006 FR16, spec 046 FR3, FR7 and FR11): `opaque` constants with a value that an initializer replaces, in
a program: a constructor that a function returns, a function in a structure, a number. What a function's code reads is what
the initializer made.
-/

set_option compiler.extract_closed false

inductive T where
  | a (x : Nat)
  | b (x y : Nat)
  | c
  deriving Inhabited
def makeT : IO T := return .b 7 8
@[noinline] opaque kept : T := T.b 1 2
attribute [init makeT] kept
@[noinline] def pick (n : Nat) : T := if n % 3 = 0 then kept else if n % 3 = 1 then T.a n else T.c
@[noinline] def look (n : Nat) : Nat := match pick n with
  | .a x => x
  | .b x y => x * 10 + y
  | .c => 0

structure Fn where
  run : Nat → Nat
  deriving Inhabited
def makeFn : IO Fn := return ⟨(· + 100)⟩
@[noinline] opaque fn : Fn := ⟨(· + 1)⟩
attribute [init makeFn] fn
@[noinline] def twice (f : Nat → Nat) (n : Nat) : Nat := f (f n)
@[noinline] def ran (n : Nat) : Nat := twice fn.run n
@[noinline] def once (n : Nat) : Nat := fn.run n
@[noinline] def mapped (l : List Nat) : List Nat := l.map fn.run

def makeN : IO Nat := return 5
@[noinline] opaque number : Nat := 3
attribute [init makeN] number
@[noinline] def next (n : Nat) : Nat := number + n

def main (args : List String) : IO Unit := do
  let k := args.length
  IO.println s!"{number} {next k} {next (k + 1)}"
  IO.println s!"{ran k} {once k} {ran (k + 3)} {mapped [k, 100]}"
  (← IO.getStdout).flush
  IO.println s!"{(List.range 4).map (fun n => look (n + k))}"
