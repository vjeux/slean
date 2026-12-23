/-!
Adversarial IR test (spec 006 FR16, spec 046 FR3): constructors of two types whose names have the same first part, of
the same number and of others, that one function returns by its arguments: `T.foo.a` is a constructor of `T`, `T.foo.b`
one of `T.foo`.
-/

inductive T where
  | foo.a (x : Nat)
  | foo.k (x y z : Nat)
  | z
inductive T.foo where
  | b (x y : Nat)
  | c
  | d (x : Nat)

@[reducible] def Either : Bool → Type
  | true => T
  | false => T.foo
@[noinline] def make (f : Bool) (n : Nat) : Either f := match f with
  | true => if n % 2 == 0 then T.foo.a n else T.foo.k n (n + 1) (n + 2)
  | false => if n % 2 == 0 then T.foo.b n (n + 1) else T.foo.d n
@[noinline] def same (f : Bool) (n : Nat) : Either f := match f with
  | true => T.foo.a n
  | false => T.foo.b n (n + 1)
@[noinline] def apart (f : Bool) (n : Nat) : Either f := match f with
  | true => T.foo.k n (n + 1) (n + 2)
  | false => T.foo.b n (n + 1)

@[noinline] def ofT (t : T) : Nat := match t with
  | T.foo.a x => 10 + x
  | T.foo.k x y z => 1000 + x * 100 + y * 10 + z
  | T.z => 7
@[noinline] def ofFoo (t : T.foo) : Nat := match t with
  | T.foo.b x y => 2000 + x * 10 + y
  | T.foo.c => 8
  | T.foo.d x => 30 + x

@[noinline] def takenApart (n : Nat) : List Nat := [
  match (make true n : T) with | T.foo.a x => x | T.foo.k x y z => x + y + z | T.z => 100,
  match (make false n : T.foo) with | T.foo.b x y => x * y | T.foo.c => 100 | T.foo.d x => x,
  match (same true n : T) with | T.foo.a x => x | T.foo.k x y z => x + y + z | T.z => 100,
  match (same false n : T.foo) with | T.foo.b x y => x * y | T.foo.c => 100 | T.foo.d x => x,
  match (apart true n : T) with | T.foo.a x => x | T.foo.k x y z => x + y + z | T.z => 100,
  match (apart false n : T.foo) with | T.foo.b x y => x * y | T.foo.c => 100 | T.foo.d x => x]
@[noinline] def kept (n : Nat) : List T × List T.foo :=
  ([make true n, same true n, apart true n], [make false n, same false n, apart false n])

def shown (n : Nat) : String :=
  let (ts, fs) := kept n
  s!"{takenApart n} {ts.map ofT} {fs.map ofFoo}"

#eval (List.range 3).map shown

def main (args : List String) : IO Unit := do
  for n in [0:3] do IO.println (shown (n + args.length))
