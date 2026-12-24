import Lean
open Lean
set_option linter.constructorNameAsVariable false
set_option linter.unusedVariables false

/-! spec 040 FR100, FR108: random declarations and questions for the rules of the kernel that the other files'
cases rarely meet, or never: `cargo xtask oracle kernel-rules` breaks each rule and says which. `cargo xtask
oracle kernel-fuzz` compares the answers with stock Lean's. A case is its number: the same in every run.

`KERNEL_FUZZ_SEED` (the first case), `KERNEL_FUZZ_COUNT` (how many), `KERNEL_FUZZ_SHOW` (the case itself). -/

noncomputable section
def R (_ _ : Unit) : Prop := False
theorem Q : Acc R () := Acc.intro () (fun _ h => False.elim h)
axiom ax : Acc R ()

structure S where
  a : Nat
  b : Nat
axiom PN : Nat → Prop
axiom hp : ∀ n, PN n
structure Ex where
  n : Nat
  h : PN n
axiom rn : Nat → Nat
axiom rs : Nat → S
axiom apart : Nat → Nat → Nat
axiom V : Nat → Type
axiom opq.{u} : Sort u → Type

/-! What is found of two terms depends on what was found before. -/
def g1 (p : Acc R ()) : Nat := Acc.rec (motive := fun _ _ => Nat) (fun _ _ _ => 0) p
abbrev ga (p : Acc R ()) : Nat := Acc.rec (motive := fun _ _ => Nat) (fun _ _ _ => 0) p
def s1 (p : Acc R ()) : S := Acc.rec (motive := fun _ _ => S) (fun _ _ _ => ⟨0, 1⟩) p
abbrev sa (p : Acc R ()) : S := Acc.rec (motive := fun _ _ => S) (fun _ _ _ => ⟨0, 1⟩) p
def s4 (p : Acc R ()) : S := ⟨Acc.rec (motive := fun _ _ => Nat) (fun _ _ _ => 2) p, 1⟩
axiom allEq : ∀ a b : Nat, a = b
/-- An argument of any type that nothing reads. -/
def unread.{w} (α : Sort w) (_ : α) (n : Nat) : Nat := n
def second (_x y : Nat) : Nat := y
abbrev secondA (_x y : Nat) : Nat := y
def wrap (n : Nat) : Nat := n
/-- A function of a proof. -/
axiom ff : (g1 Q = 0 → Nat) → Nat

/-! One head on one argument and on two. -/
def hT (n : Nat) : Type := Nat.rec (motive := fun _ => Type) (Nat → Nat) (fun _ _ => Nat) n
def hd (n : Nat) : hT n := Nat.rec (motive := fun n => hT n) (fun x => x) (fun k _ => k) n
axiom hx : (n : Nat) → hT n

/-! Structures that are propositions, and one that is none. -/
structure Both : Prop where
  a : PN 0
  b : PN 1
axiom both : Both
theorem both' : Both := ⟨hp 0, hp 1⟩
axiom conj : PN 0 ∧ PN 1
theorem conj' : PN 0 ∧ PN 1 := ⟨hp 0, hp 1⟩
axiom some' : ∃ n, PN n
axiom either : PN 0 ∨ PN 1
axiom oneOf : Nat ⊕ Bool
def bothN (h : Both) : Nat := Both.rec (motive := fun _ => Nat) (fun _ _ => 5) h
def conjN (h : PN 0 ∧ PN 1) : Nat := And.rec (motive := fun _ => Nat) (fun _ _ => 5) h
def sN (s : S) : Nat := S.rec (motive := fun _ => Nat) (fun _ b => b) s
def trueN (h : True) : Nat := True.rec (motive := fun _ => Nat) 5 h
axiom pick : ∀ n, PN n → PN 7
/-- Of any Boolean, for a proof whose type is not reduced yet. -/
axiom holdsOf : ∀ b : Bool, b = true
/-- `x`, `n` steps away; a definition made of it; and one that a projection leads to. -/
def long (n x : Nat) : Nat := Nat.rec (motive := fun _ => Nat → Nat) (fun x => x) (fun _ ih x => ih x) n x
def longer (n : Nat) : Nat := long n 0
def longs (n : Nat) : S := ⟨long n 0, 1⟩

/-! Universe levels. -/
def pax'.{u} (n : Nat) : (fun (_ : Type u) => Nat) PUnit.{u+1} := n
axiom pax.{u} : Nat → (fun (_ : Type u) => Nat) PUnit.{u+1}
def lu.{u} (_ : Nat) : Prop := Sort u → True
abbrev luA.{u} (_ : Nat) : Prop := Sort u → True

/-! Containers. -/
inductive PL.{u} (α : Sort u) : Sort (max 1 u) where
  | nil : PL α
  | cons : α → PL α → PL α
inductive Vc.{u} (α : Sort u) : Nat → Sort (max 1 u) where
  | nil : Vc α 0
  | cons : (n : Nat) → α → Vc α n → Vc α (n + 1)
inductive Prm.{u} (n : Nat) (α : Sort u) : Sort (max 1 u) where
  | mk : α → n = n → Prm n α
inductive Fnc.{u} (α : Sort u) : Sort (max 1 u) where
  | mk : (Nat → α) → Fnc α
end

/-! What compiled code computes, for the kernels that ask it (`Lean.reduceBool`, up to Lean 4.34). -/
def nativeTrue : Bool := true
def nativeFalse : Bool := false
def nativeFive : Nat := 5
def nativeLarge : Nat := 2 ^ 70

structure G where
  s : UInt64
  n : Nat := 0
abbrev M := StateM G
def rnd (k : Nat) : M Nat := do
  let g ← get
  let s := g.s ^^^ (g.s <<< 13)
  let s := s ^^^ (s >>> 7)
  let s := s ^^^ (s <<< 17)
  set { g with s }
  return ((s >>> 11).toNat) % k
def oneIn (k : Nat) : M Bool := return (← rnd k) == 0
def choose [Inhabited α] (l : List α) : M α := return l[(← rnd l.length)]!
instance : Inhabited Expr := ⟨.bvar 0⟩
instance : Inhabited Level := ⟨.zero⟩

def nat := mkConst ``Nat
def lit (n : Nat) := mkRawNatLit n
def c1 (n : Name) (a : Expr) : Expr := mkApp (mkConst n) a
def c2 (n : Name) (a b : Expr) : Expr := mkApp2 (mkConst n) a b
def arrow (a b : Expr) : Expr := mkForall `a .default a b
/-- The proof variable of the statement. -/
def pv : Expr := .fvar ⟨`p⟩
def accE : Expr := mkApp3 (mkConst ``Acc [1]) (mkConst ``Unit) (mkConst ``R) (mkConst ``Unit.unit)
def eqn (a b : Expr) : Expr := mkApp3 (mkConst ``Eq [1]) nat a b
/-- `g1 Q = 0 → Nat`. -/
def onProofTy : Expr := mkForall `x .default (eqn (c1 ``g1 (mkConst ``Q)) (lit 0)) nat
def proof : M Expr := choose [pv, pv, mkConst ``Q, mkConst ``Q, mkConst ``ax]

/-- What a case asks: whether a declaration is accepted, what the kernel says of two terms, or whether
declarations are, one after the other, in an environment that holds nothing else. -/
inductive Asked where
  | decl (d : Declaration) (within : Option Nat := none) : Asked
  | terms : Expr → Expr → Asked
  | alone : List Declaration → Asked

def thm (type value : Expr) : Asked := .decl (.thmDecl { name := `fuzz, levelParams := [`u, `v], type, value })

/-- The theorem of the equations `eqs`, each with its proof, one after the other, for every proof `p`. -/
def forEvery (eqs : List (Expr × Expr)) : Asked :=
  let rec conj : List (Expr × Expr) → Expr × Expr
    | [] => (mkConst ``True, mkConst ``True.intro)
    | [e] => e
    | (t, v) :: rest =>
      let (t', v') := conj rest
      (mkApp2 (mkConst ``And) t t', mkApp4 (mkConst ``And.intro) t t' v v')
  let (t, v) := conj eqs
  thm (mkForall `p .default accE (t.abstract #[pv])) (mkLambda `p .default accE (v.abstract #[pv]))

/-- Two terms compared again and again: as they are, under a function, where nothing reads them, the other way
round, under `eagerReduce`, and after one of them was reduced. What is found the first time need not be what is
found the next. -/
def history : M Asked := do
  let onProof : M Expr := do
    let a := c1 ``g1 (← proof)
    let mot := mkLambda `z .default nat (mkLambda `h .default (eqn a (.bvar 0)) nat)
    let body := if ← oneIn 2 then lit 0 else mkAppN (mkConst ``Eq.rec [1, 1]) #[nat, a, mot, lit 0, lit 0, .bvar 0]
    return mkLambda `x .default (eqn a (lit 0)) body
  -- `n`, under a variable where nothing reads it
  let opened (n : Nat) : M Expr := do
    let x ← choose [pv, pv, mkConst ``Q]
    return c2 (← choose [``second, ``secondA]) (c1 ``g1 x) (lit n)
  let field (p : Expr) (i : Nat) (s : Name) : Expr × Nat :=
    (.proj ``S i (c1 s p), if i == 1 then 1 else if s == ``s4 then 2 else 0)
  let (ty, a, b, reduced) ← match ← rnd 5 with
    | 0 | 1 => pure (onProofTy, ← onProof, ← onProof, none)
    | 2 | 3 =>
      let some' : M (Nat × Name) := return (← rnd 2, ← choose [``s1, ``sa, ``s4, ``s4])
      let (i, s) ← some'
      let (j, r) ← if ← oneIn 4 then some' else pure (i, s)
      let (a, k) := field (← choose [mkConst ``Q, mkConst ``Q, pv]) i s
      pure (nat, a, (field (← choose [pv, pv, mkConst ``ax, mkConst ``Q]) j r).1, some (a, lit k))
    | _ =>
      let ops : List (Name × (Nat → Nat → Nat)) := [(``Nat.gcd, Nat.gcd), (``Nat.land, (· &&& ·)), (``Nat.lor, (· ||| ·)), (``Nat.mod, (· % ·)), (``Nat.div, (· / ·)), (``Nat.add, (· + ·)), (``Nat.sub, (· - ·)), (``Nat.shiftRight, (· >>> ·))]
      let k ← rnd ops.length
      let (op, f) := ops[k]!
      let (x, y) := (← rnd 40, ← rnd 5)
      let a := c2 op (← opened x) (← if ← oneIn 2 then opened y else pure (lit y))
      let v := lit (f x y + (if ← oneIn 6 then 1 else 0))
      pure (nat, a, ← if ← oneIn 3 then opened (f x y) else pure v, some (a, v))
  let f (x : Expr) : Expr := if ty == nat then c1 ``rn x else c1 ``ff x
  let within (k : Nat) (x : Expr) : Expr × Expr := match k with
    | 0 => (ty, x)
    | 1 => (nat, f x)
    | 2 => (nat, c1 ``rn (f x))
    | 3 => (nat, c1 ``Nat.succ (f x))
    | 4 => (nat, c2 ``apart (f x) (lit 3))
    | 5 => (nat, c2 ``Nat.add (if ty == nat then x else f x) (lit 1))
    | _ => (nat, c1 ``wrap (f x))
  let eq (ty a b : Expr) := mkApp3 (mkConst ``Eq [1]) ty a b
  let mut eqs := []
  for _ in [0 : ← choose [2, 3, 3, 4, 4, 5]] do
    let k ← choose [0, 0, 1, 1, 2, 3, 4, 5, 6]
    let (l, r) ← if ← oneIn 2 then pure (a, b) else pure (b, a)
    let (t, x) := within k l
    let (_, y) := within k r
    let one (t x y : Expr) : M (Expr × Expr) := do
      let refl := mkApp2 (mkConst ``Eq.refl [1]) t x
      return (eq t x y, if ← oneIn 4 then mkApp2 (mkConst ``eagerReduce [0]) (eq t x x) refl else refl)
    let hide (x : Expr) := mkApp3 (mkConst ``unread [1]) t x (lit 0)
    let e ← match ← rnd 6, reduced with
      | 0, some (x, v) => one nat x v
      | 0, none | 1, _ | 2, _ => one nat (hide x) (hide y)
      | _, _ => one t x y
    eqs := e :: eqs
  return forEvery eqs.reverse

/-- One head on another number of arguments, and at other universe levels. -/
def heads : M Asked := do
  let k ← choose [1, 2, 3]
  let form : M Expr := do
    let h ← choose [``hd, ``hd, ``hx]
    if ← oneIn 2 then return mkApp2 (mkConst h) (lit 0) (lit (← choose [k, k, k - 1, k + 1]))
    else return c1 h (lit (← choose [k, k, k + 1]))
  if ← oneIn 2 then
    let x ← form
    return forEvery [(eqn x (← form), mkApp2 (mkConst ``Eq.refl [1]) nat x)]
  let l : M Level := choose [.zero, .succ .zero, .succ (.succ .zero), .param `u, .param `v, .max (.param `u) (.param `v), .max (.param `v) (.param `u), .imax (.param `u) (.param `v)]
  let h ← choose [``lu, ``luA]
  let form : M Expr := return mkApp (mkConst h [← l]) (lit (← choose [0, 0, 1]))
  let x ← form
  return thm (mkApp3 (mkConst ``Eq [1]) (mkSort .zero) x (← form)) (mkApp2 (mkConst ``Eq.refl [1]) (mkSort .zero) x)

/-- A recursor whose major premise is no constructor: of a structure of data it is expanded, of a proof not. -/
def majors : M Asked := do
  let pn (n : Nat) := c1 ``PN (lit n)
  let two := mkApp4 (mkConst ``And.intro) (pn 0) (pn 1) (c1 ``hp (lit 0)) (c1 ``hp (lit 1))
  let bothI := c2 ``Both.mk (c1 ``hp (lit 0)) (c1 ``hp (lit 1))
  let eta := mkLambda `h .default (mkConst ``Both) (c1 ``bothN (.bvar 0))
  let (l, r) ← match ← rnd 8 with
    | 0 => pure (c1 ``bothN (← choose [mkConst ``both, bothI, mkConst ``both']), lit 5)
    | 1 => pure (c1 ``conjN (← choose [mkConst ``conj, two, mkConst ``conj']), lit 5)
    | 2 => pure (c1 ``bothN (mkConst ``both), c1 ``bothN bothI)
    | 3 => let s := c1 ``rs (lit 0); pure (c1 ``sN s, ← choose [.proj ``S 1 s, .proj ``S 1 s, .proj ``S 0 s])
    | 4 => let s := c1 ``rs (lit 0); pure (.proj ``S 1 s, c1 ``sN s)
    | 5 => pure (mkApp eta (mkConst ``both), lit 5)
    | 6 => pure (c1 ``trueN (← choose [mkConst ``True.intro, mkApp3 (mkConst ``And.left) (mkConst ``True) (pn 0) (mkConst `trueAnd)]), lit 5)
    | _ => pure (c1 ``conjN (← choose [mkConst ``conj, two, mkConst ``conj']), c1 ``bothN (← choose [mkConst ``both, bothI, mkConst ``both']))
  return forEvery [(eqn l r, mkApp2 (mkConst ``Eq.refl [1]) nat (← choose [l, l, r]))]

/-- What proofs reduce to, which only the reduced term says, since two proofs of one proposition are equal before either
is reduced: a recursor that makes proofs alone stays as it is on a proof that is no constructor, and a theorem unfolds. -/
def reducedProofs : M Asked := do
  let mot := mkLambda `h .default (mkApp2 (mkConst ``Exists [1]) nat (mkConst ``PN)) (c1 ``PN (lit 7))
  let one : M Expr := do
    let made := mkApp4 (mkConst ``Exists.intro [1]) nat (mkConst ``PN) (lit 2) (c1 ``hp (lit 2))
    if ← oneIn 3 then return mkConst (← choose [``conj', ``both'])
    return mkApp5 (mkConst ``Exists.rec [1]) nat (mkConst ``PN) mot (mkConst ``pick) (← choose [mkConst ``some', mkConst ``some', made])
  return .terms (← one) (← one)

/-- Two terms that the kernel's order of comparing them finds equal at once, or never: any other order counts down from
2^40. Under a variable that no value needs. -/
def orders : M Asked := do
  let a ← choose [2 ^ 40, 3 * 2 ^ 40, 2 ^ 50 + 6]
  let b ← choose [2 ^ 39, 2 ^ 41, 3 * 2 ^ 38 + 2]
  let slip := if ← oneIn 6 then 1 else 0
  let under (n : Nat) := c2 ``second (c1 ``g1 pv) (lit n)
  let refl (t x : Expr) := mkApp2 (mkConst ``Eq.refl [1]) t x
  let isTrue (b : Expr) := mkApp3 (mkConst ``Eq [1]) (mkConst ``Bool) b (mkConst ``Bool.true)
  let ops : List (Name × (Nat → Nat → Nat)) := [(``Nat.sub, (· - ·)), (``Nat.add, (· + ·)), (``Nat.mul, (· * ·)), (``Nat.gcd, Nat.gcd), (``Nat.div, (· / ·)), (``Nat.mod, (· % ·))]
  let (op, f) := ops[← rnd ops.length]!
  let second := if ← oneIn 2 then under b else lit b
  let numbers := c2 op (under a) second
  let v := lit (f a b + slip)
  let eager (domain type value : Expr) := (domain, mkApp2 (mkConst ``eagerReduce [0]) type value)
  let plain (x y : Expr) := (eqn x y, refl nat x)
  let long (n x : Expr) := c2 ``long n x
  let e ← match ← rnd 9 with
    -- An argument `eagerReduce _ _`: numbers are computed whatever variables are there, and a Boolean too.
    | 0 | 1 => pure (eager (eqn v numbers) (eqn v v) (refl nat v))
    | 2 | 3 => let test := c2 (← choose [``Nat.ble, ``Nat.beq]) (under a) (lit (a + slip)); pure (eager (isTrue (mkConst ``Bool.true)) (isTrue test) (c1 ``holdsOf test))
    -- Any other argument: with a variable there, they are not. (No `gcd`: Lean 4.36 never comes back from one.)
    | 4 => if op == ``Nat.gcd then pure (plain (lit (a % b + slip)) (c2 ``Nat.mod (under a) second)) else pure (plain v numbers)
    -- One definition on equal arguments; the definition that is made of the other one; a projection.
    | 5 => pure (plain (long (lit a) (under 3)) (long (lit a) (lit (3 + slip))))
    | 6 => let (x, y) := (c1 ``longer (lit a), long (lit a) (lit slip)); pure (if ← oneIn 2 then plain x y else plain y x)
    | _ => let (x, y) := (.proj ``S 0 (c1 ``longs (lit a)), long (lit a) (lit slip)); pure (if ← oneIn 2 then plain x y else plain y x)
  -- (In few heartbeats, for whatever never ends.)
  match forEvery [e, (mkConst ``True, mkConst ``True.intro)] with
  | .decl d _ => return .decl d (some 200000)
  | asked => return asked

/-- A field of every kind of value, by the name of every kind of type. -/
def fields : M Asked := do
  let pn (n : Nat) := c1 ``PN (lit n)
  let some'' := mkApp4 (mkConst ``Exists.intro [1]) nat (mkConst ``PN) (lit 2) (c1 ``hp (lit 2))
  let e ← choose [mkConst ``some', mkConst ``some', some'', mkConst ``either, mkConst ``either, mkConst ``oneOf, mkConst ``conj, mkConst ``both, lit 3, c1 ``rn (lit 0), c1 ``rs (lit 0),
    c2 ``S.mk (lit 1) (lit 2), c2 ``Ex.mk (lit 1) (c1 ``hp (lit 1)), mkConst ``True.intro, mkConst ``Unit.unit, mkConst ``Bool.true, mkStrLit "a", mkConst ``Q]
  let known := [(``some', ``Exists), (``either, ``Or), (``oneOf, ``Sum), (``conj, ``And), (``both, ``Both), (``rn, ``Nat), (``rs, ``S), (``Exists.intro, ``Exists), (``S.mk, ``S), (``Ex.mk, ``Ex), (``True.intro, ``True), (``Unit.unit, ``PUnit), (``Bool.true, ``Bool), (``Q, ``Acc)]
  let own := match e.getAppFn with
    | .const n _ => (known.lookup n).getD ``S
    | .lit (.natVal _) => ``Nat
    | _ => ``String
  let I ← if ← oneIn 4 then choose [``Nat, ``Or, ``And, ``Exists, ``S, ``Ex, `nothing, ``rn, ``String, ``Both] else pure own
  let x := Expr.proj I (← choose [0, 0, 0, 1, 1, 1, 2]) e
  if ← oneIn 2 then return .terms x (← if ← oneIn 3 then pure x else pure (Expr.proj I (← rnd 2) e))
  return .decl (.defnDecl { name := `fuzz, levelParams := [], type := ← choose [nat, pn 0, pn 2, c1 ``PN (.proj ``Exists 0 (mkConst ``some')), mkConst ``Nat], value := x, hints := .abbrev, safety := .safe })

/-- Terms whose type has a redex at its head, under binders and `let`s that it names or not. -/
def redexTypes : M Asked := do
  let l : M Level := choose [.zero, .param `u, .succ .zero]
  let redex (x : Expr) : M Expr := do
    match ← rnd 4 with
    | 0 | 1 => return mkApp (mkConst (← choose [``pax, ``pax']) [← l]) x
    | 2 => return mkApp (mkLambda `h .default (mkApp (mkLambda `n .default nat (c1 ``PN (.bvar 0))) (x.liftLooseBVars 0 0)) (.bvar 0)) (c1 ``hp x)
    | _ => return .proj ``Ex 1 (c2 ``Ex.mk x (c1 ``hp x))
  let mut e ← redex (← choose [.bvar 0, .bvar 0, lit 1, .bvar 1])
  let depth ← choose [2, 2, 3]
  for i in [0 : depth] do
    let v ← if i + 1 < depth then choose [.bvar 0, lit 4, c1 ``rn (.bvar 0)] else choose [lit 4, c1 ``rn (lit 4)]
    e ← match ← rnd 5 with
      | 0 | 1 | 2 => pure (.letE (← choose [`x, `y]) nat v e false)
      | 3 => pure (mkLambda `z .default nat e)
      | _ => pure (mkApp (mkLambda `z .default nat e) v)
  return .terms e (← redex (lit 1))

/-- Numbers next to the largest size the kernel computes, 128 MiB, and second operands past 32 bits. -/
def largeNumbers : M Asked := do
  let k := 2 ^ 30
  let e ← match ← rnd 6 with
    | 4 | 5 => pure (c2 (← choose [``Nat.pow, ``Nat.pow, ``Nat.shiftLeft, ``Nat.shiftRight]) (lit (← choose [0, 1, 1, 3])) (lit (← choose [2 ^ 32, 2 ^ 32 + 1, 2 ^ 40, 2 ^ 70])))
    | 0 => pure (c2 ``Nat.shiftLeft (lit (← choose [1, 2, 3])) (lit (k + (← choose [0, 1, 7, 64]) - (← choose [0, 8, 16, 64]))))
    | 1 => pure (c2 ``Nat.pow (lit 2) (lit (k - (← choose [0, 1, 8]) + (← choose [0, 8]))))
    | 2 => pure (c2 ``Nat.mul (c2 ``Nat.shiftLeft (lit 1) (lit (k - 70))) (lit (2 ^ (← choose [5, 61, 62, 63, 69, 70, 71]))))
    | _ => let x := c2 ``Nat.shiftLeft (lit 1) (lit (k - (← choose [9, 17, 65]))); pure (c2 ``Nat.add x x)
  let small := c2 ``Nat.mod e (lit 1000007)
  return .terms small (lit 3)

/-- A definition, a theorem or an opaque constant that uses one a safe declaration may not. -/
def restricted : M Asked := do
  let n ← choose [`aPartial, `anUnsafe, ``rn]
  let c := if n == ``rn then c1 n (lit 0) else mkConst n
  let value ← choose [c, c1 ``Nat.succ c, c2 ``second c (lit 0), mkApp (mkLambda `x .default nat (lit 0)) c]
  let T ← choose [`aPartialType, `anUnsafeType, ``V]
  let t := c1 T (lit 0)
  let safety ← choose [DefinitionSafety.safe, .safe, .partial, .unsafe]
  let hints := ReducibilityHints.opaque
  match ← rnd 7 with
  | 0 | 1 => return .decl (.defnDecl { name := `fuzz, levelParams := [], type := nat, value, hints, safety })
  | 2 => return .decl (.opaqueDecl { name := `fuzz, levelParams := [], type := nat, value, isUnsafe := ← oneIn 2, all := [`fuzz] })
  | 3 => return thm (eqn value value) (mkApp2 (mkConst ``Eq.refl [1]) nat value)
  | 4 => return .decl (.axiomDecl { name := `fuzz, levelParams := [], type := t, isUnsafe := ← oneIn 2 })
  | 5 => return .decl (.defnDecl { name := `fuzz, levelParams := [], type := arrow t t, value := mkLambda `x .default t (.bvar 0), hints, safety })
  | _ => return .decl (.mutualDefnDecl [{ name := `fuzz, levelParams := [], type := nat, value := c2 ``second (mkConst `fuzz2) value, hints, safety }, { name := `fuzz2, levelParams := [], type := nat, value := mkConst `fuzz, hints, safety }])

/-- An inductive type of few parts, each often not what Lean's kernel takes. -/
def inductives : M Asked := do
  let (lu, lv) := (Level.param `u, Level.param `v)
  let one := Level.succ .zero
  let T := mkConst `T
  let decl (us : List Name) (np : Nat) (types : List (Name × Expr × List (Name × Expr))) (uns : Bool := false) : Asked :=
    .decl (.inductDecl us np (types.map fun (n, t, cs) => { name := n, type := t, ctors := cs.map fun (c, t) => { name := n ++ c, type := t } }) uns)
  match ← choose [0, 1, 2, 3, 3, 3, 4, 5, 5, 5, 6, 7, 8] with
  | 0 | 1 =>
    -- a function between parameters, in a universe that holds it or not
    let us := [`u, `v]
    let up := mkConst `T [lu, lv]
    let l ← choose [.imax lu lv, .max one lv, .max one lu, .max one (.imax lu lv), .max one (.max lu lv), .succ lu, .succ lv, .max (.succ lu) lv, .imax lv lu, one, .zero, .max one (.imax lv lu), .succ (.imax lu lv), .succ (.max lu lv)]
    let (α, β) := (Expr.bvar 1, Expr.bvar 0)
    let fun1 := arrow α (.bvar 1)
    let field ← choose [fun1, fun1, arrow β (.bvar 2), arrow fun1 (.bvar 1), α, β, mkApp (mkConst ``PL [.imax lu lv]) fun1, arrow (mkApp (mkConst ``PL [lu]) α) (.bvar 1), arrow β (c1 ``PN (lit 0))]
    let ctor := mkForall `α .implicit (mkSort lu) (mkForall `β .implicit (mkSort lv) (arrow field (mkApp2 up (.bvar 2) (.bvar 1))))
    return decl us 2 [(`T, mkForall `α .default (mkSort lu) (mkForall `β .default (mkSort lv) (mkSort l)), [(`mk, ctor)])]
  | 2 =>
    -- a name the kernel keeps for itself
    let c ← choose [`_nested, `_nested.T_1, `_nested.T, .str `_nested "x", .num `_nested 1, `T._nested, `_nestedT]
    let f := mkConst c
    match ← rnd 4 with
    | 0 => return decl [] 0 [(`T, mkSort 1, [(`mk, arrow f T)])]
    | 1 => return decl [] 0 [(c, mkSort 1, [(`mk, mkConst c)])]
    | 2 => return decl [] 0 [(`T, mkSort 1, [(`mk, arrow (mkApp (mkConst ``PL [1]) T) (arrow f T))])]
    | _ => return decl [] 0 [(`T, mkSort 1, [(`mk, T), (c, T)])]
  | 3 =>
    -- as many parameters as it says or not, with constructors or without any
    let depth ← choose [0, 1, 1, 2, 2]
    let mut t := mkSort (← choose [one, one, .zero])
    for _ in [0 : depth] do t := arrow nat t
    let np ← choose [depth, depth, depth, depth + 1, depth - 1, depth + 2, 0]
    let ctor := (List.range depth).foldl (fun e _ => arrow nat e) (mkAppN T ((List.range depth).reverse.map Expr.bvar).toArray)
    let first := (`T, t, if ← oneIn 4 then [(`mk, ctor)] else [])
    if ← oneIn 3 then return decl [] np [first]
    return decl [] np [first, (← choose [`T', `T', `T', `T], ← choose [t, t, arrow nat t, mkSort 1, arrow (mkConst ``Bool) t, mkSort 2], [])]
  | 4 =>
    -- an index that names the type itself
    let t := arrow (mkSort 1) (mkSort 2)
    let on (x : Expr) := mkApp T x
    let (n, b) := (nat, Expr.bvar 0)
    let inner ← choose [mkApp (mkConst ``opq [2]) (on n), mkApp (mkConst ``opq [3]) (mkConst `T), n, mkApp (mkConst ``PL [1]) n]
    let target ← choose [on inner, on inner, on n]
    let field ← choose [on inner, on n, arrow n (on inner), mkApp (mkConst ``PL [2]) (on inner), mkApp (mkConst ``PL [2]) (on n)]
    return decl [] (← choose [0, 0, 0, 1]) [(`T, t, [(`mk, if ← oneIn 2 then target else arrow field target)])] (← oneIn 6)
  | 5 =>
    -- containers of the type that are no types, or at another universe
    let own := mkApp T (.bvar 0)
    let container : M Expr := do
      let l ← choose [one, one, .zero, .zero, .succ one, lu]
      if ← oneIn 2 then return mkApp (mkConst (← choose [``PL, ``Fnc]) [l]) own
      let k ← choose [own, own, own, nat, T]
      choose [mkApp (mkConst ``PL [l]) k, mkApp2 (mkConst ``Vc [l]) k (← choose [lit 0, .bvar 0, mkConst ``Bool.true]), mkApp2 (mkConst ``Prm [l]) (← choose [lit 0, .bvar 0, mkConst ``Bool.true]) k, mkApp (mkConst ``PL [l, l]) k,
        mkApp (mkConst ``PL [1]) (mkApp (mkConst ``PL [l]) k), mkApp (mkConst ``Fnc [l]) k, mkApp2 (mkConst ``PL [l]) k k]
    let mut ctor := own
    for _ in [0 : ← choose [1, 1, 2, 3]] do ctor := arrow (← container) (ctor.liftLooseBVars 0 1)
    return decl (← choose [[], [], [`u]]) 1 [(`T, arrow nat (mkSort 1), [(`mk, mkForall `n .default nat ctor)])] (← oneIn 6)
  | 6 =>
    -- where the type may not occur
    let inside ← choose [T, T, mkApp (mkConst ``PL [1]) T, mkApp (mkConst ``Fnc [1]) T, mkApp (mkConst ``opq [1]) T]
    let f1 := arrow inside nat
    let c ← choose [f1, arrow f1 nat, arrow nat inside, arrow inside T, arrow (arrow nat inside) T, inside, mkApp (mkConst ``PL [1]) f1, mkApp (mkConst ``PL [1]) (arrow nat inside)]
    let more ← choose [[], [(`mk, T)], [(`c1, T)]]
    return decl [] 0 [(`T, mkSort (← choose [one, one, .zero, .succ one]), (`mk, arrow c T) :: more)] (← oneIn 5)
  | 7 =>
    -- a proposition, whose fields show in its type or not
    let t := arrow nat (arrow nat (mkSort .zero))
    let on (a b : Expr) := mkApp2 T a b
    let (x, y) := (Expr.bvar 1, Expr.bvar 0)
    let c ← choose [mkForall `x .default nat (mkForall `y .default nat (on x y)), mkForall `x .default nat (mkForall `y .default nat (on x x)), mkForall `x .default nat (mkForall `y .default nat (on y (c1 ``Nat.succ x))),
      mkForall `x .default nat (on y y), on (lit 0) (lit 1), mkForall `x .default (c1 ``PN (lit 0)) (on (lit 0) (lit 0)), mkForall `x .default nat (mkForall `y .default (c1 ``PN y) (on x x)), mkForall `x .default nat (mkForall `y .default (on y y) (on x (lit 0)))]
    let more ← choose [[], [], [], [(`c1, on (lit 0) (lit 0))]]
    return decl [] 0 [(`T, t, (`mk, c) :: more)]
  | _ =>
    -- a constructor with other parameters than its type
    let ps : M (List Expr) := do return [← choose [mkSort 1, mkSort 1, nat], ← choose [nat, nat, mkSort 1, mkSort .zero]]
    let own ← ps
    let other ← if ← oneIn 3 then pure own else ps
    let t := own.foldr arrow (mkSort (.succ one))
    let ctor := other.foldr arrow (← choose [mkApp2 T (.bvar 1) (.bvar 0), mkApp2 T (.bvar 1) (.bvar 0), mkSort 1, nat])
    return decl [] 2 [(`T, t, [(`mk, ctor)])]

/-- A lambda against a value that is none, and a type at a level that is not zero. -/
def expanded : M Asked := do
  let A ← choose [nat, mkConst ``Bool, mkConst ``S, c1 ``hT (lit 1), c1 ``hT (lit 0)]
  let f ← choose [mkConst ``rn, mkConst ``Nat.succ, mkConst ``rs, mkApp (mkConst ``apart) (lit 3), mkConst ``S.a, c1 ``hx (lit 0)]
  let body ← choose [mkApp f (.bvar 0), mkApp f (.bvar 0), mkApp f (lit 0), .bvar 0]
  let l := mkLambda `x .default A body
  if ← oneIn 2 then return .terms l f else return .terms f l

/-- The quotient package over an `Eq` that is Lean's, or almost, or none. -/
def quotients : M Asked := do
  let u := mkSort (.param `u)
  let prop := mkSort .zero
  let us ← choose [[`u], [`u], [`u], [`u], [`w], [`u, `v]]
  let u := if us == [`w] then mkSort (.param `w) else u
  let Eq' := mkConst ``Eq (us.map .param)
  let type := mkForall `α (← choose [.implicit, .default]) u (arrow (.bvar 0) (arrow (.bvar 1) prop))
  -- (The first of the others is Lean's type at a level written another way.)
  let type ← choose [type, type, type, type, mkForall `α .implicit (mkSort (.max u.sortLevel! .zero)) (arrow (.bvar 0) (arrow (.bvar 1) prop)), mkForall `α .implicit u (arrow (.bvar 0) (arrow (.bvar 1) (mkSort 1))), mkForall `α .implicit u (arrow (.bvar 0) (arrow (.bvar 0) prop)), mkForall `α .implicit (mkSort 1) (arrow (.bvar 0) (arrow (.bvar 1) prop))]
  let refl := mkForall `α .implicit u (arrow (.bvar 0) (mkApp3 Eq' (.bvar 1) (.bvar 0) (.bvar 0)))
  let ctor : M Expr := choose [refl, refl, refl, refl, mkForall `α .implicit u (arrow (.bvar 0) (arrow (.bvar 1) (mkApp3 Eq' (.bvar 2) (.bvar 1) (.bvar 0)))), mkForall `α .implicit u (arrow (.bvar 0) (arrow (mkApp3 Eq' (.bvar 1) (.bvar 0) (.bvar 0)) (mkApp3 Eq' (.bvar 2) (.bvar 1) (.bvar 1))))]
  let ctors : List Constructor ← match ← rnd 8 with
    | 0 => pure []
    | 1 => pure [{ name := ``Eq.refl, type := ← ctor }, { name := `Eq.again, type := ← ctor }]
    | _ => pure [{ name := ← choose [``Eq.refl, ``Eq.refl, `Eq.mk], type := ← ctor }]
  let eq ← match ← rnd 10 with
    | 0 => pure []
    | 1 => pure [Declaration.axiomDecl { name := ``Eq, levelParams := us, type, isUnsafe := false }]
    | _ => pure [Declaration.inductDecl us (← choose [2, 2, 1]) [{ name := ``Eq, type, ctors }] (← oneIn 12)]
  return .alone (eq ++ [.quotDecl] ++ (← choose [[], [], [.quotDecl]]))

/-- `Lean.reduceBool` and `Lean.reduceNat` of a constant, and of what is none. -/
def natives : M Asked := do
  let bool := mkConst ``Bool
  let ofBool := c1 `Lean.reduceBool (← choose [mkConst ``nativeTrue, mkConst ``nativeFalse, mkConst ``Bool.true, c2 ``and (mkConst ``nativeTrue) (mkConst ``nativeTrue)])
  let ofNat := c1 `Lean.reduceNat (← choose [mkConst ``nativeFive, mkConst ``nativeLarge, lit 5, c2 ``Nat.add (mkConst ``nativeFive) (lit 0)])
  let v ← choose [mkConst ``Bool.true, mkConst ``Bool.true, mkConst ``Bool.false, mkConst ``nativeTrue]
  let n ← choose [lit 5, lit 5, lit 6, lit (2 ^ 70), mkConst ``nativeFive]
  match ← rnd 3 with
  | 0 => return .terms ofNat (← if ← oneIn 2 then pure n else pure (c1 ``Nat.succ ofNat))
  | 1 => return .terms ofBool v
  | _ =>
    let refl (t x : Expr) := mkApp2 (mkConst ``Eq.refl [1]) t x
    let (t, x, y) ← if ← oneIn 2 then pure (bool, ofBool, v) else pure (nat, ofNat, n)
    return forEvery [(mkApp3 (mkConst ``Eq [1]) t x y, refl t (← choose [x, y]))]

def make : M (Nat × Asked) := do
  let k ← rnd 29
  let c ← match k with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 => history
    | 7 | 8 => heads
    | 9 => majors
    | 10 | 11 => fields
    | 12 | 13 => redexTypes
    | 14 => if ← oneIn 2 then largeNumbers else majors
    | 15 | 16 => restricted
    | 17 => expanded
    | 18 => quotients
    | 19 => natives
    | 20 => reducedProofs
    | 21 | 22 => orders
    | _ => inductives
  return (k, c)

/-- A hash of a term that tells apart binder names, binder infos and metadata. -/
partial def full (e : Expr) : UInt64 := match e with
  | .app f a => mixHash 3 (mixHash (full f) (full a))
  | .lam n t b i => mixHash 5 (mixHash (mixHash (hash n) (hash i)) (mixHash (full t) (full b)))
  | .forallE n t b i => mixHash 7 (mixHash (mixHash (hash n) (hash i)) (mixHash (full t) (full b)))
  | .letE n t v b d => mixHash 11 (mixHash (mixHash (hash n) (hash d)) (mixHash (full t) (mixHash (full v) (full b))))
  | .mdata m b => mixHash 13 (mixHash (hash (toString m)) (full b))
  | .proj n i b => mixHash 17 (mixHash (mixHash (hash n) (hash i)) (full b))
  | e => hash e

/-- What a record of the environment says. -/
def recordOf (c : ConstantInfo) : UInt64 :=
  let kind := match c with
    | .axiomInfo v => s!"axiom {v.isUnsafe}" | .thmInfo v => s!"thm {v.all}"
    | .defnInfo v => s!"def {match v.safety with | .safe => 0 | .unsafe => 1 | .partial => 2} {v.all}"
    | .opaqueInfo v => s!"opaque {v.isUnsafe} {v.all}"
    | .inductInfo v => s!"{(v.numParams, v.numIndices, v.all, v.ctors, v.numNested, v.isRec, v.isUnsafe, v.isReflexive)}"
    | .ctorInfo v => s!"{(v.induct, v.cidx, v.numParams, v.numFields, v.isUnsafe)}"
    | .recInfo v => s!"{(v.all, v.numParams, v.numIndices, v.numMotives, v.numMinors, v.k, v.isUnsafe)} {v.rules.map fun (r : RecursorRule) => (r.ctor, r.nfields, full r.rhs)}"
    | _ => "other"
  mixHash (hash (kind, c.name, c.levelParams)) (mixHash (full c.type) (((c.value? (allowOpaque := true)).map full).getD 0))

/-- What an exception holds: its kind, its local context (each local's name, and its binder, type and value)
and its terms. A local is its place in the context, a term its hash. -/
def holds (e : Kernel.Exception) : String :=
  let within (c : LocalContext) (es : List Expr) :=
    let ds := c.decls.toList.filterMap id
    let plain (e : Expr) := full (e.replace fun
      | .fvar id => (ds.findIdx? (·.fvarId == id)).map fun i => mkConst (.num `local i)
      | _ => none)
    let one (d : LocalDecl) := hash (d.binderInfo, plain d.type, (d.value? (allowNondep := true)).map plain)
    s!"{ds.map fun d => (d.userName, one d)} {es.map plain}"
  match e with
  | .unknownConstant _ n => s!"unknownConstant {n}"
  | .alreadyDeclared _ n => s!"alreadyDeclared {n}"
  | .declTypeMismatch _ _ t => s!"declTypeMismatch {full t}"
  | .declHasMVars _ n t => s!"declHasMVars {n} {full t}"
  | .declHasFVars _ n t => s!"declHasFVars {n} {full t}"
  | .funExpected _ c t => s!"funExpected {within c [t]}"
  | .typeExpected _ c t => s!"typeExpected {within c [t]}"
  | .letTypeMismatch _ c n s t => s!"letTypeMismatch {n} {within c [s, t]}"
  | .exprTypeMismatch _ c t s => s!"exprTypeMismatch {within c [t, s]}"
  | .appTypeMismatch _ c t f a => s!"appTypeMismatch {within c [t, f, a]}"
  | .invalidProj _ c t => s!"invalidProj {within c [t]}"
  | .thmTypeIsNotProp _ n t => s!"thmTypeIsNotProp {n} {full t}"
  | .other m => s!"other: {m}"
  | .deterministicTimeout => "deterministicTimeout"
  | .excessiveMemory => "excessiveMemory"
  | .deepRecursion => "deepRecursion"
  | .interrupted => "interrupted"

axiom trueAnd : True ∧ PN 0

run_meta do
  for (n, safety) in [(`aPartial, DefinitionSafety.partial), (`anUnsafe, .unsafe)] do
    let add (name : Name) (type value : Expr) := addDecl (.defnDecl { name, levelParams := [], type, value, hints := .opaque, safety })
    add n nat (lit 0)
    add (n.appendAfter "Type") (arrow nat (mkSort 1)) (mkLambda `n .default nat nat)
  let env ← getEnv
  let empty := (← mkEmptyEnvironment).toKernelEnv
  let num (n : String) (d : Nat) : IO Nat := return ((← IO.getEnv n).bind (·.toNat?)).getD d
  let first ← num "KERNEL_FUZZ_SEED" 1
  let count ← num "KERNEL_FUZZ_COUNT" 200
  let show? := (← IO.getEnv "KERNEL_FUZZ_SHOW").isSome
  for i in [first : first + count] do
    let (kind, asked) := (make.run { s := UInt64.ofNat (i * 2654435761 + 88172645463325252) }).1
    let t0 ← IO.monoMsNow
    match asked with
    | .decl d within =>
      -- (The kernel counts from what the thread has used.)
      let used ← IO.getNumHeartbeats
      match env.addDeclCore ((within.map (used + ·)).getD 200000000).toUSize 10000 d none with
      | .error x => IO.println s!"{i}: {match x with | .deterministicTimeout | .deepRecursion => "limit" | _ => s!"reject {holds x}"}"
      | .ok e =>
        let names := match d with
          | .inductDecl _ _ ts _ => ts.flatMap fun t => t.name :: (t.name ++ `rec) :: t.ctors.map (·.name)
          | .mutualDefnDecl ds => ds.map (·.name)
          | _ => [`fuzz]
        let extra := (List.range 6).map fun j => (`T.rec : Name).appendIndexAfter (j + 1)
        IO.println s!"{i}: accept {(names ++ extra).filterMap fun n => (e.find? n).map recordOf}"
    | .alone ds =>
      let mut e := empty
      let mut out := ""
      for d in ds do
        match e.addDeclCore 200000000 10000 d none with
        | .ok e' => e := e'; out := out ++ " ok"
        | .error x => out := out ++ s!" ({holds x})"
      let names := [``Eq, ``Eq.refl, `Eq.mk, `Eq.again, ``Eq.rec, ``Quot, ``Quot.mk, ``Quot.lift, ``Quot.ind]
      IO.println s!"{i}: accept{out} {names.filterMap fun n => (e.find? n).map recordOf}"
    | .terms a b =>
      let ans {α : Type} (f : α → String) (r : Except Kernel.Exception α) : String := match r with
        | .ok r => f r
        | .error x => s!"({holds x})"
      let lctx := LocalContext.empty
      let one (e : Expr) := s!"{ans (toString ∘ full) (Kernel.whnf env lctx e)} {ans (toString ∘ full) (Kernel.check env lctx e)}"
      IO.println s!"{i}: accept {one a} {one b} {ans toString (Kernel.isDefEq env lctx a b)} {ans toString (Kernel.isDefEq env lctx b a)}"
    let t1 ← IO.monoMsNow
    if t1 - t0 > 2000 then IO.eprintln s!"{i} took {t1 - t0} ms"
    if show? then
      IO.println s!"  kind {kind}"
      match asked with
      | .terms a b => IO.println s!"  {a}\n  {b}"
      | .alone ds => for d in ds do
          if let .inductDecl us np [t] _ := d then
            IO.println s!"  universes {us}, {np} parameters\n  {t.name} : {t.type}"
            for c in t.ctors do IO.println s!"    | {c.name} : {c.type}"
      | .decl (.inductDecl us np ts uns) _ =>
        IO.println s!"  universes {us}, {np} parameters, unsafe {uns}"
        for t in ts do
          IO.println s!"  {t.name} : {t.type}"
          for c in t.ctors do IO.println s!"    | {c.name} : {c.type}"
      | .decl (.thmDecl v) _ => IO.println s!"  theorem : {v.type}\n    := {v.value}"
      | .decl (.defnDecl v) _ => IO.println s!"  def : {v.type}\n    := {v.value}"
      | .decl (.opaqueDecl v) _ => IO.println s!"  opaque : {v.type}\n    := {v.value}"
      | .decl (.axiomDecl v) _ => IO.println s!"  axiom : {v.type}"
      | .decl .. => pure ()
