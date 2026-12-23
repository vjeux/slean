/-!
Test (spec 015 FR40): a `match` gets a value of a constructor that it doesn't name, which a false proof has ruled out. The
interpreter ends with "incomplete case", and code compiled just in time does the same: neither takes the value for one of
another constructor.
-/

inductive K where
  | a (n : Nat)
  | b (n : Nat)
  | c
  | d (m n : Nat)
  | e

axiom never (k : K) (x : K) : k ≠ x

-- a scalar among several others, and all scalars there are
@[noinline] def notC (k : K) (h : k ≠ .c) : Nat := match k, h with
  | .a n, _ => n | .b n, _ => n + 1 | .d m n, _ => m + n + 2 | .e, _ => 3
@[noinline] def objects (k : K) (h : k ≠ .c) (h' : k ≠ .e) : Nat := match k, h, h' with
  | .a n, _, _ => n | .b n, _, _ => n + 1 | .d m n, _, _ => m + n + 2

@[noinline] def times (f : Unit → Nat) : Nat → Nat → Nat
  | 0, r => r
  | n + 1, _ => times f n (f ())

#eval! notC .c (never _ _)
#eval! objects .e (never _ _) (never _ _)
#eval! times (fun _ => notC (.d 1 2) (never _ _)) 20000 0
#eval! times (fun _ => objects (.d 1 2) (never _ _) (never _ _)) 20000 0
#eval! times (fun _ => notC .e (never _ _)) 20000 0
#eval! times (fun _ => notC .c (never _ _)) 20000 0
#eval! times (fun _ => objects .e (never _ _) (never _ _)) 20000 0
