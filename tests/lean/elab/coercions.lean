/-!
spec 001 FR1/FR3, spec 004 FR9: coercion insertion (Lean.Meta.Coe, ported in
crates/slean-meta/src/coe.rs): `CoeT` coercions, functions through `CoeFun`, types through
`CoeSort`, monad lifts (`liftM`, `Lean.Internal.coeM`, `Lean.Internal.liftCoeM`), `autoLift`
switched off, and the error messages when a coercion has the wrong type.
-/

structure Pos where
  val : Nat
  deriving Repr

instance : Coe Pos Nat := ⟨Pos.val⟩
def addPos (n : Nat) (p : Pos) : Nat := n + p

structure Fn where
  f : Nat → Nat

instance : CoeFun Fn (fun _ => Nat → Nat) := ⟨Fn.f⟩
def applyFn (g : Fn) : Nat := g 3

structure Ty where
  carrier : Type

instance : CoeSort Ty Type := ⟨Ty.carrier⟩
def elemOf (t : Ty) (x : t) : t := x

#eval addPos 1 ⟨2⟩
#eval applyFn ⟨(· * 2)⟩
#check elemOf ⟨Nat⟩ (3 : Nat)
#check fun (p : Pos) => (p : Nat)
#check fun (p : List Pos) => (p : List Nat)

-- Monad lifts.
def getN : StateM Nat Nat := get
def liftIt : StateT Nat (ReaderT String Id) Nat := do
  let s ← (read : ReaderT String Id String)
  return s.length
def coeInM (x : Id Pos) : Id Nat := x
def liftCoe (x : ReaderT String Id Pos) : StateT Nat (ReaderT String Id) Nat := x
#eval (liftIt.run 0).run "abc"
#eval coeInM (pure ⟨5⟩)
#eval ((liftCoe (pure ⟨7⟩)).run 0).run ""

set_option autoLift false in
def noLift : StateT Nat (ReaderT String Id) Nat := do
  let s ← (read : ReaderT String Id String)
  return s.length

-- A `CoeFun` instance that does not produce a function.
structure Bad where
  n : Nat
instance : CoeFun Bad (fun _ => Nat) := ⟨Bad.n⟩
def useBad (b : Bad) : Nat := b 1

-- A `CoeSort` instance that does not produce a type.
structure BadSort where
  n : Nat
instance : CoeSort BadSort Nat := ⟨BadSort.n⟩
def useBadSort (b : BadSort) (x : b) : Nat := 0

example (n : Nat) : Int := n
example (n : Nat) (f : Int → Int) : Int := f n
