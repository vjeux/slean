/-!
Adversarial IR test (spec 046 FR14, #45): constructors that have fields, and nothing in them at run time. Such a one is a
scalar, and Lean's compiler calls its type `obj` all the same where one of the fields is a `Void`, as it takes only those
without fields, or with erased ones, for scalars. So the value itself has to be asked whether it is one, by each `match`
and each reference count: in the interpreter, in code compiled just in time, and in a program.
-/

/-- `Void`, which Lean 4.37.0 calls `ST.Internal.Void`. -/
abbrev Nothing : Type := by first | exact Void Unit | exact ST.Internal.Void Unit
def nothing : Nothing := by first | exact Void.mk () | exact ST.Internal.Void.mk ()

/-- One constructor that holds nothing, before the other. -/
inductive V where
  | a (x : Nothing)
  | b (n : Nat)
/-- After it. -/
inductive V' where
  | a (n : Nat)
  | b (x : Nothing)
/-- Several, among several others. -/
inductive W where
  | a (x : Nothing)
  | b (n : Nat)
  | c (x y : Nothing) (h : 0 = 0)
  | d (m n : Nat)
  | e (x : ST.Out Unit Prop)
/-- Fields that Lean erases: a proof, a type, a function to types. Of these its compiler says that they hold nothing. -/
inductive E where
  | a (h : 1 = 1) (t : Type) (f : Nat → Type)
  | b (n : Nat)
/-- Beside a number that is no object: an object, for its number. -/
inductive N where
  | a (x : Nothing) (n : UInt64)
  | b (n : Nat)
/-- Only constructors with something in them. -/
inductive O where
  | a (n : Nat)
  | b (m n : Nat)
  | c (x : Nothing) (n : Nat)
/-- None. -/
inductive Z where
  | a (x : Nothing)
  | b (x : Nothing) (h : 0 = 0)
  | c (x y : Nothing)

@[noinline] def V.of (k : Nat) : V := match k % 2 with | 0 => .a nothing | _ => .b k
@[noinline] def V'.of (k : Nat) : V' := match k % 2 with | 0 => .a k | _ => .b nothing
@[noinline] def W.of (k : Nat) : W := match k % 5 with
  | 0 => .a nothing | 1 => .b k | 2 => .c nothing nothing rfl | 3 => .d k 1 | _ => .e ⟨True, nothing⟩
@[noinline] def E.of (k : Nat) : E := match k % 2 with | 0 => .a rfl Nat (fun _ => Nat) | _ => .b k
@[noinline] def N.of (k : Nat) : N := match k % 2 with | 0 => .a nothing k.toUInt64 | _ => .b k
@[noinline] def O.of (k : Nat) : O := match k % 3 with | 0 => .a k | 1 => .b k 1 | _ => .c nothing k
@[noinline] def Z.of (k : Nat) : Z := match k % 3 with | 0 => .a nothing | 1 => .b nothing rfl | _ => .c nothing nothing

-- every constructor named; one alone, of each kind; some, the others by a default
@[noinline] def V.all : V → Nat | .a _ => 1 | .b n => 10 + n
@[noinline] def V.isA : V → Bool | .a _ => true | _ => false
@[noinline] def V.isB : V → Bool | .b _ => true | _ => false
@[noinline] def V'.all : V' → Nat | .a n => 10 + n | .b _ => 1
@[noinline] def V'.isA : V' → Bool | .a _ => true | _ => false
@[noinline] def V'.isB : V' → Bool | .b _ => true | _ => false
@[noinline] def W.all : W → Nat | .a _ => 1 | .b n => 10 + n | .c .. => 2 | .d m n => 20 + m + n | .e _ => 3
@[noinline] def W.some : W → Nat | .c .. => 2 | .d m n => 20 + m + n | _ => 0
@[noinline] def W.isA : W → Bool | .a _ => true | _ => false
@[noinline] def W.isD : W → Bool | .d .. => true | _ => false
@[noinline] def W.isE : W → Bool | .e _ => true | _ => false
@[noinline] def E.all : E → Nat | .a .. => 1 | .b n => 10 + n
@[noinline] def N.all : N → Nat | .a _ n => 1 + n.toNat | .b n => 10 + n
@[noinline] def O.all : O → Nat | .a n => 10 + n | .b m n => 20 + m + n | .c _ n => 30 + n
@[noinline] def O.isC : O → Bool | .c .. => true | _ => false
@[noinline] def Z.all : Z → Nat | .a _ => 1 | .b .. => 2 | .c .. => 3
@[noinline] def Z.isB : Z → Bool | .b .. => true | _ => false

/-- One of each, which only lends them: nothing is counted here, where Lean's own compiled code goes by the type `obj`,
and a program of it ends when it counts a scalar. -/
structure Each where
  v : V
  v' : V'
  w : W
  e : E
  n : N
  o : O
  z : Z
@[noinline] def Each.of (k : Nat) : Each := ⟨.of k, .of k, .of k, .of k, .of k, .of k, .of k⟩
@[noinline] def Each.sum (x : Each) : Nat :=
  let bit (b : Bool) (i : Nat) := b.toNat <<< (20 + i)
  x.v.all + x.v'.all + x.w.all + x.w.some + x.e.all + x.n.all + x.o.all + x.z.all
    + bit x.v.isA 0 + bit x.v.isB 1 + bit x.v'.isA 2 + bit x.v'.isB 3 + bit x.w.isA 4 + bit x.w.isD 5 + bit x.w.isE 6
    + bit x.o.isC 7 + bit x.z.isB 8
def sums (n : Nat) : Nat → Nat → Nat
  | 0, r => r
  | k + 1, r => sums n k ((r * 31 + (Each.of (k % n)).sum) % 1000003)

def main : IO Unit := do
  for k in [0:30] do
    IO.println s!"{k}: {(Each.of k).sum}"
  IO.println s!"{sums 30 3 0} {sums 30 20000 0}"

#eval main

/-! ## Counted, which only `lean` does right: held several times, passed on, let go again, their object used again. -/

@[noinline] def keep {α} (t : α) : List α := [t, t, t]
@[noinline] def V.next (t : V) : V := match t with | .a x => .a x | .b n => .b (n + 1)
instance : Inhabited V := ⟨.b 0⟩
@[noinline] def swap (a : Array V) (i j : Nat) : Array V := (a.set! i a[j]!).push a[i]!
@[noinline] def fields (x : Each) : V × V × W × Z := (x.v, x.v, x.w, x.z)
/-- An alternative that begins with a field's read, of what a function gives (found by kernel-perf). -/
@[noinline] def W.given (k : Nat) (v : Nothing) : W := if k % 2 == 0 then .a v else .d k (k + 1)

def counts : List (String × (Nat → Nat)) := [
  ("held three times", fun k => (keep (V.of k)).length + (keep (Z.of k)).length),
  ("and read", fun k => ((keep (W.of k)).map W.all).foldl (· + ·) 0),
  ("used again", fun k => (V.of k).next.next.all),
  ("given", fun k => match W.given k nothing with | .a _ => 1000 | .d m n => m + n | _ => 0),
  ("fields", fun k => let (a, b, c, d) := fields (.of k); a.all + b.all + c.all + d.all),
  ("elements", fun k => ((swap #[.of k, .of (k + 1)] 0 1).map V.all).foldl (· + ·) 0)]

def often (f : Nat → Nat) : Nat → Nat → Nat
  | 0, r => r
  | k + 1, r => often f k ((r * 31 + f (k % 30)) % 1000003)

#eval show IO Unit from do
  for (what, f) in counts do
    IO.println s!"{what}: {often f 3 0} {often f 20000 0}"
