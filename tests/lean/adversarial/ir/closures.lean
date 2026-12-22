/-!
Adversarial IR test (spec 006 FR16, spec 015 FR23, spec 046): closures and calling conventions. A
function is called directly, through a closure holding some of its arguments (boxed ones, where
the function takes some unboxed), with too few arguments, with more than it has, and through a
closure of a closure; a runtime applies up to 16 arguments directly and more through an array.
Compiled code also makes closures known at their call into direct calls. Every way must compute
the same result, for every kind of argument: natural numbers past a word, every scalar width,
floats, structures, erased types and proofs, and functions.
-/

/-! Many arguments: at, below and past the 16 a call passes directly. -/

@[noinline] def f16 (a b c d e f g h i j k l m n o p : Nat) : Nat :=
  a + 2*b + 3*c + 5*d + 7*e + 11*f + 13*g + 17*h + 19*i + 23*j + 29*k + 31*l + 37*m + 41*n + 43*o + 47*p
@[noinline] def f20 (a : UInt8) (b : Nat) (c : Float) (d : UInt64) (e : String) (f : Bool) (g : UInt16) (h : Char)
    (i : Int) (j : USize) (k : Float32) (l : UInt32) (m : Nat) (n : Int8) (o : Nat) (p : UInt64) (q : Bool) (r : Nat)
    (s : Float) (t : Nat) : String :=
  s!"{a} {b} {c} {d} {e} {f} {g} {h} {i} {j} {k} {l} {m} {n} {o} {p} {q} {r} {s} {t}"
@[noinline] def apply1 (f : α → β) (x : α) : β := f x
@[noinline] def apply3 (f : α → α → α → β) (x y z : α) : β := f x y z
@[noinline] def compose (f : β → γ) (g : α → β) : α → γ := fun x => f (g x)

def partials : List Nat :=
  let g8 := f16 1 2 3 4 5 6 7 8
  let g15 := g8 9 10 11 12 13 14 15
  let gs := [g15, f16 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0, fun x => g8 x x x x x x x x]
  gs.map (· (2^64)) ++ [apply1 g15 1, (List.range 3).foldl (fun acc i => acc + g15 i) 0]
def partials20 : List String :=
  let a := f20 255 (2^64) 1.5
  let b := a 0xffffffffffffffff "s" true 65535 'λ'
  let c := b (-5) 7 0.25 0xffffffff 3 (-128) 4 5 false 6
  [c (-0.0) 1, apply1 (c 2.5) 9, (a 1 "" false 0 'a' 0 0 0 0 0 0 0 0 true 0 0) 0]

/-! Over-application: a function that returns functions, called with all its results' arguments. -/

@[noinline] def adder (n : Nat) : Nat → Nat → Nat := if n % 2 == 0 then fun a b => a * n + b else fun a => (a + ·)
@[noinline] def curried (n : Nat) : Nat → Nat → Nat → Nat → Nat :=
  match n with
  | 0 => fun a _ _ _ => a
  | 1 => f16 1 1 1 1 1 1 1 1 1 1 1 1
  | n + 2 => fun a b => curried n b a
def over : List Nat := (List.range 6).flatMap fun n => [adder n 10 20, curried n 1 2 3 4, apply3 (curried n 5) 6 7 8]

/-! Captured values of every kind, and closures kept past the call that made them. -/

@[noinline] def captures (a : UInt8) (b : Float) (c : UInt64) (d : Nat) (e : Array Nat) (f : Char) (g : Int64) :
    List (Nat → String) :=
  [fun n => s!"{a + n.toUInt8}", fun n => s!"{b * n.toFloat}", fun n => s!"{c - n.toUInt64}", fun n => s!"{d * n}",
   fun n => s!"{e.push n}", fun n => s!"{f.toNat + n}", fun n => s!"{g - n.toUInt64.toInt64}",
   fun n => s!"{a} {b} {c} {d} {e} {f} {g} {n}"]
@[noinline] def counters (n : Nat) : List (Nat → Nat) := (List.range n).map fun i => (· * i + n)
@[noinline] def makeAcc (xs : List Nat) : Nat → Nat := xs.foldl (fun f x => fun n => f (n + x) * 2 % 1000003) id

/-! Polymorphic functions at unboxed types, and functions taking proofs and types. -/

@[noinline] def mapTwice (f : α → β) (g : β → γ) (xs : Array α) : Array γ := (xs.map f).map g
@[noinline] def withProof (n : Nat) (h : n > 0) (f : (m : Nat) → m > 0 → Nat) : Nat := f n h
@[noinline] def pick {α : Type} (c : Bool) (x y : α) : α := if c then x else y
@[specialize] def spec (f : UInt64 → UInt64) (n : Nat) (x : UInt64) : UInt64 := n.fold (fun _ _ x => f x) x
@[inline] def inlined (f : Float → Float → Bool) (x y : Float) : Nat := if f x y then 1 else 2

/-! Mutual recursion through closures, a fixpoint, and continuation passing. -/

mutual
  @[noinline] def ev (n : Nat) (k : Bool → String) : String := match n with | 0 => k true | n + 1 => od n (fun b => k b)
  @[noinline] def od (n : Nat) (k : Bool → String) : String := match n with | 0 => k false | n + 1 => ev n (fun b => k (id b))
end
partial def fix (f : (Nat → Nat) → Nat → Nat) : Nat → Nat := fun n => f (fix f) n
def fact := fix fun self n => if n == 0 then 1 else n * self (n - 1)
@[noinline] def cps (xs : List Nat) (k : Nat → List Nat → Nat) : Nat :=
  match xs with | [] => k 0 [] | x :: xs => cps xs fun s ys => k (s + x) (x :: ys)

/-! Instances as arguments: structures of functions, called through their fields. -/

structure Ops (α : Type) where
  zero : α
  add : α → α → α
  scale : UInt64 → α → α
  show_ : α → String
@[noinline] def useOps (o : Ops α) (xs : List α) : String := o.show_ (xs.foldl (fun a x => o.add (o.scale 3 a) x) o.zero)
def natOps : Ops Nat := ⟨0, (· + ·), fun k x => k.toNat * x, toString⟩
def floatOps : Ops Float := ⟨0.5, (· + ·), fun k x => k.toFloat * x, toString⟩
def pairOps (a : Ops α) (b : Ops β) : Ops (α × β) :=
  ⟨(a.zero, b.zero), fun x y => (a.add x.1 y.1, b.add x.2 y.2), fun k x => (a.scale k x.1, b.scale k x.2), fun x => a.show_ x.1 ++ "|" ++ b.show_ x.2⟩

/-! More than 16 arguments, one of them a function known at the call. -/

@[noinline] def folded (flag : UInt8) (g : Nat → Nat → Nat) (a b c d e h i j k l m n o p q r s : Nat) : Nat :=
  g (g (g (g (g a b) (g c d)) (g (g e h) (g i j))) (g (g k l) (g m n))) (g (g o p) (g q (g r (g s flag.toNat))))
@[noinline] def twicePlus (x y : @& Nat) : Nat := x * 2 + y
@[noinline] def foldedWith (n : Nat) : Nat := folded 3 twicePlus n 2 3 4 5 6 7 8 9 10 11 12 13 14 15 16 17

def main : IO Unit := do
  IO.println s!"{partials}\n{partials20}\n{over}"
  for f in captures 250 1.5 3 (2^64) #[1, 2] 'é' (-7) do
    IO.println s!"{f 0} {f 1} {f 300}"
  IO.println s!"{(counters 5).map (· 7)} {makeAcc [1, 2, 3] 10} {makeAcc [] 5} {((counters 3).map (compose toString)).map (· 2)}"
  IO.println s!"{mapTwice (α := Nat) (β := UInt8) (γ := Float) (·.toUInt8) (·.toFloat / 2) #[255, 256, 257]} {mapTwice (α := Float) (β := Float) (γ := UInt64) (· + 0.5) (·.toUInt64) #[1, 2.75]}"
  IO.println s!"{withProof 5 (by decide) (fun m _ => m * 2)} {pick true (1.5 : Float) 2} {pick false (255 : UInt8) 7} {pick true 'x' 'y'}"
  IO.println s!"{spec (· * 3 + 1) 20 7} {spec (fun x => x ^^^ (x >>> 3)) 9 0xdeadbeef} {inlined (· < ·) 1 2} {inlined (· < ·) (0/0) 2}"
  IO.println s!"{ev 7 toString} {od 7 toString} {ev 1000 toString} {fact 20} {fact 25} {cps [1, 2, 3, 4] fun s ys => s * 10 + ys.length}"
  IO.println s!"{useOps natOps [1, 2, 3]} {useOps floatOps [1, 2]} {useOps (pairOps natOps floatOps) [(1, 0.25), (2^64, 1e3)]}"
  let fs := (List.range 4).map fun i => f16 i i i i i i i i i i i i i
  IO.println s!"{foldedWith fs.length} {folded 255 twicePlus 1 2 3 4 5 6 7 8 9 10 11 12 13 14 15 16 (2^64)}"
  IO.println s!"{fs.map fun f => f 1 2 3} {(fs.map fun f => (f 4 5)).map (· 6)}"

#eval main
