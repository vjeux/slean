import Lean
/-!
spec 002 FR36: where the compiler's `toMono` meets what it doesn't expect, it reports the panic with Lean's place and goes on with Lean's default, a jump to
a join point without a name; the compiler then says that this join point isn't in scope. Above all `implemented_by` on the `casesOn` of a type without
computed fields: the compiler looks for the `_impl` type that only those have. Then each other panic of the module, on declarations made by hand.
-/
universe u v w z

-- one constructor, two, a structure, an enumeration, a type with an index, a recursive one
inductive T where | mk (x : Nat) (y : Nat)
@[noinline] unsafe def T.other {motive : T → Sort u} (t : T) (h : (x y : Nat) → motive (T.mk x y)) : motive t := match t with | .mk x y => h x y
attribute [implemented_by T.other] T.casesOn
def get (t : T) : Nat := match t with | .mk x y => x * 10 + y
#eval get (.mk 1 2)
inductive Two where | a | b (n : Nat)
unsafe def Two.fast {motive : Two → Sort u} (t : Two) (h : motive .a) (k : (n : Nat) → motive (.b n)) : motive t := Two.casesOn t h k
attribute [implemented_by Two.fast] Two.casesOn
def two (t : Two) : Nat := match t with | .a => 0 | .b n => n
#eval two (.b 3)
structure P where
  x : Nat
  y : Nat
@[noinline] unsafe def P.o {motive : P → Sort u} (t : P) (h : (x y : Nat) → motive ⟨x, y⟩) : motive t := P.casesOn t h
attribute [implemented_by P.o] P.casesOn
def p (t : P) : Nat := match t with | ⟨x, y⟩ => x * 10 + y
#eval p ⟨1, 2⟩
def p' (t : P) : Nat := t.x + t.y
#eval p' ⟨1, 2⟩
structure Single where
  x : Nat
unsafe def Single.o {motive : Single → Sort u} (t : Single) (h : (x : Nat) → motive ⟨x⟩) : motive t := Single.casesOn t h
attribute [implemented_by Single.o] Single.casesOn
def one (t : Single) : Nat := match t with | ⟨x⟩ => x
#eval one ⟨1⟩
inductive En where | a | b | c
unsafe def En.o {motive : En → Sort u} (t : En) (x : motive .a) (y : motive .b) (z : motive .c) : motive t := En.casesOn t x y z
attribute [implemented_by En.o] En.casesOn
def en (t : En) : Nat := match t with | .a => 1 | .b => 2 | .c => 3
#eval [en .a, en .b, en .c]
inductive Vec (α : Type u) : Nat → Type u where | nil : Vec α 0 | cons (n : Nat) (x : α) (xs : Vec α n) : Vec α (n+1)
unsafe def Vec.o {α : Type z} {motive : (n : Nat) → Vec α n → Sort w} {n : Nat} (t : Vec α n) (z : motive 0 .nil)
    (s : (n : Nat) → (x : α) → (xs : Vec α n) → motive (n+1) (.cons n x xs)) : motive n t := Vec.casesOn t z s
attribute [implemented_by Vec.o] Vec.casesOn
def vec {n : Nat} (t : Vec Nat n) : Nat := match t with | .nil => 0 | .cons _ x _ => x
#eval vec (.cons 0 7 .nil)
inductive Tree where | leaf | node (l r : Tree)
unsafe def Tree.o {motive : Tree → Sort u} (t : Tree) (z : motive .leaf) (s : (l r : Tree) → motive (.node l r)) : motive t := Tree.casesOn t z s
attribute [implemented_by Tree.o] Tree.casesOn
def size (t : Tree) : Nat := match t with | .leaf => 1 | .node l r => size l + size r
#eval size (.node .leaf .leaf)

open Lean Compiler LCNF
/-- What `toMono` makes of a function `t` of the variable `x` with the body `code`. -/
def mono (what : String) (code : Code .pure) (type : Expr := mkConst ``Nat) : CoreM Unit := do
  let x : Param .pure := { fvarId := ⟨`x⟩, binderName := `x, type, borrow := false }
  let decl : Decl .pure := { name := `t, levelParams := [], type := .forallE `x type type .default, params := #[x], value := .code code, inlineAttr? := none }
  let shown ← CompilerM.run (phase := .mono) do
    let d ← decl.toMono
    return toString (← ppDecl d)
  IO.println s!"{what}: {shown}"
def ret : Code .pure := .return ⟨`x⟩
def field (n : Name) (type : Expr := mkConst ``Nat) : Param .pure := { fvarId := ⟨n⟩, binderName := n, type, borrow := false }
def cases' (t : Name) (alts : Array (Alt .pure)) : Code .pure := .cases ⟨t, mkConst ``Nat, ⟨`x⟩, alts⟩
run_meta do
  -- the types that the compiler knows: no alternative, two, only a `default` one, one without its field
  for (t, c) in [(``UInt8, ``UInt8.ofBitVec), (``UInt64, ``UInt64.ofBitVec), (``Array, ``Array.mk), (``ByteArray, ``ByteArray.mk), (``FloatArray, ``FloatArray.mk),
      (``String, ``String.ofByteArray), (``Float, ``Float.ofModel), (``Float32, ``Float32.ofModel), (``Thunk, ``Thunk.mk), (``Task, ``Task.pure)] do
    let good := .alt c #[field `a] (.return ⟨`a⟩)
    mono s!"{t}, no alternative" (cases' t #[])
    mono s!"{t}, two" (cases' t #[good, good])
    mono s!"{t}, a default one" (cases' t #[.default ret])
    mono s!"{t}, no field" (cases' t #[.alt c #[] ret])
    mono s!"{t}" (cases' t #[good])
  -- a structure of one field: another constructor, no field
  for (what, alts) in [("no alternative", #[]), ("a default one", #[.default ret]), ("another constructor", #[.alt `Other.mk #[field `a] (.return ⟨`a⟩)]),
      ("no field", #[.alt ``Single.mk #[] ret]), ("right", #[.alt ``Single.mk #[field `a] (.return ⟨`a⟩)])] do
    mono s!"Single, {what}" (cases' ``Single alts)
  -- `Nat` and `Int`: an alternative without its field
  mono "Nat" (cases' ``Nat #[.alt ``Nat.zero #[] ret, .alt ``Nat.succ #[] ret])
  mono "Int" (cases' ``Int #[.alt ``Int.ofNat #[] ret, .alt ``Int.negSucc #[] ret])
-- what isn't a type at all, and what isn't one that has cases
run_meta mono "nothing" (cases' `nowhere #[.default ret])
run_meta mono "a theorem" (cases' ``Nat.add_comm #[.default ret])
run_meta mono "a function" (cases' ``Nat.add #[.alt `any #[] ret])
run_meta do
  -- `Nat.succ` with two arguments, and with none
  for args in [#[], #[.fvar ⟨`x⟩, .fvar ⟨`x⟩], #[Arg.fvar ⟨`x⟩]] do
    mono s!"Nat.succ of {args.size}" (.let { fvarId := ⟨`y⟩, binderName := `y, type := mkConst ``Nat, value := .const ``Nat.succ [] args } (.return ⟨`y⟩))
