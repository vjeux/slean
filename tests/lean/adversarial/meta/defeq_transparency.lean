import Lean
/-!
Adversarial meta test (spec 040 FR92, spec 023 FR1): `Meta.isDefEq` at every transparency. Each
`#meta_defeq t₀, t₁, …` compares every ordered pair of its terms (all of one type, over the
section's variables) at each `TransparencyMode`, in a fresh metavariable context each time, and
prints a table per mode, a row per term: `1` definitionally equal, `.` not, `!` an exception. The
terms are those of adversarial/kernel/defeq_tables.lean, so where the elaborator and the kernel
disagree is on record too: the unifier unfolds less, in another order, and at lower modes not at
all.
-/
open Lean Meta Elab Command Term

elab "#meta_defeq " ts:term,+ : command => runTermElabM fun _ => do
  -- The first term's type is the expected type of the others.
  let mut es := #[]
  for t in ts.getElems do
    let ty? ← match es[0]? with | some e => some <$> inferType e | none => pure none
    let e ← withoutErrToSorry (elabTerm t ty?)
    synthesizeSyntheticMVarsNoPostponing
    es := es.push (← instantiateMVars e)
  let mut out := #[]
  let modes : List (String × TransparencyMode) :=
    [("none", .none), ("reducible", .reducible), ("instances", .instances), ("default", .default), ("all", .all)]
  let mut last := #[]
  for (name, mode) in modes do
    let mut rows := #[]
    for a in es do
      let mut row := ""
      for b in es do
        let r ← try withNewMCtxDepth (withTransparency mode (do return some (← isDefEq a b))) catch _ => pure none
        row := row.push (match r with | some true => '1' | some false => '.' | none => '!')
      rows := rows.push row
    if rows == last then out := out.push s!"{name}: as above" else out := out.push s!"{name}:\n{"\n".intercalate rows.toList}"
    last := rows
  logInfo ("\n".intercalate out.toList)

section Nats
variable (x y : Nat)
#meta_defeq x, x + 0, x + 1 - 1, Nat.pred (x + 1), (fun a => a) x, id x, (x, y).1, 0 + x, x * 1,
  Nat.rec (motive := fun _ => Nat) x (fun _ r => r) 50, let a := x; a, have a := x; a,
  if 3 < 5 then x else y, y, Nat.add x 0, x ^ 1, max x x, dite True (fun _ => x) (fun _ => y)
#meta_defeq Nat.succ x, x + 1, 1 + x, (x + 2).pred, x.succ + 0, Nat.succ (x + 0),
  (x + 1) + 0, y + 1, Nat.succ y
#meta_defeq x + 3, (x + 1) + 2, Nat.succ (Nat.succ (Nat.succ x)), x.succ.succ.succ, 3 + x,
  x + Nat.succ 2, (x + 5) - 2, x + (1 + 2), x + y
#meta_defeq 5, Nat.succ 4, 4 + 1, 10 / 2, Nat.succ (Nat.succ 3), 5 % 10, (5 : Fin 10).val,
  'a'.toNat - 92, [0, 1, 2, 3, 4].length, Nat.gcd 10 15, 2 ^ 2 + 1, Nat.log2 32,
  Nat.rec (motive := fun _ => Nat) 5 (fun _ r => r) 100, (5 : UInt8).toNat, (5 : UInt64).toNat,
  7 - 2, 5 &&& 7, 1 ||| 4, 6, Nat.zero, (2 ^ 64 + 5) - 2 ^ 64, (Nat.succ 4).succ.pred,
  "hello".length, 20 >>> 2, 5 <<< 0, 4 ^^^ 1
#meta_defeq (0 : Nat), Nat.zero, 3 - 5, 7 / 0, 0 % 5, Nat.sub 0 1, x - x, 0 * x, x * 0,
  Nat.log2 0, 5 % 5, Nat.gcd 0 0, x % 1
end Nats

section Pairs
variable (p : Nat × Nat) (a b : Nat)
#meta_defeq p, (p.1, p.2), Prod.mk p.fst p.snd, match p with | (a, b) => (a, b),
  Prod.rec (motive := fun _ => Nat × Nat) (fun a b => (a, b)) p, (p.2, p.1), p.swap.swap,
  (p.1, (p.1, p.2).2), (p.1 + 0, p.2)
#meta_defeq p.1, Prod.fst p, (p.1, 5).1, Prod.rec (motive := fun _ => Nat) (fun a _ => a) p,
  Prod.casesOn (motive := fun _ => Nat) p (fun a _ => a), p.2, (Prod.swap p).2
#meta_defeq (a, b), (Prod.casesOn (motive := fun _ => Nat × Nat) ((a, b), a).swap.swap (fun q _ => q)),
  ((a, b), 0).1, (a + 0, b)
end Pairs

section Units
variable (a b : Unit) (e₁ e₂ : PUnit.{4})
structure Empty0 where
structure Empty1 (n : Nat) where
variable (u₁ u₂ : Empty0) (v₁ v₂ : Empty1 3) (f₁ f₂ : Fin 1) (l₁ l₂ : ULift.{1} Unit)
#meta_defeq a, b, (), PUnit.unit, id a
#meta_defeq e₁, e₂, ⟨⟩
#meta_defeq u₁, u₂, ⟨⟩
#meta_defeq v₁, v₂, ⟨⟩
#meta_defeq f₁, f₂, 0
#meta_defeq l₁, l₂, ⟨()⟩
#meta_defeq (a, b), (b, a), ((), ())
#meta_defeq (fun (_ : Nat) => a), (fun _ => b)
end Units

section Proofs
variable (p q : Prop) (h₁ h₂ : p) (g₁ g₂ : p ∧ q) (x : Nat) (e₁ e₂ : x = x) (hx : x < 5) (hx' : x < 5)
#meta_defeq h₁, h₂, (fun h => h) h₁, g₁.1, (And.intro g₂.1 g₂.2).1, id h₂
#meta_defeq g₁, g₂, ⟨g₁.1, g₂.2⟩, And.intro h₁ g₁.2
#meta_defeq e₁, e₂, rfl, Eq.refl x, Eq.symm e₁, Eq.trans e₁ e₂
#meta_defeq (⟨x, hx⟩ : { n : Nat // n < 5 }), ⟨x, hx'⟩, ⟨x + 0, hx⟩, ⟨x, Nat.lt_of_lt_of_eq hx rfl⟩
#meta_defeq (⟨h₁⟩ : PLift p), ⟨h₂⟩
#meta_defeq (⟨x, hx⟩ : Fin 5), Fin.mk x hx', ⟨(⟨x, hx⟩ : Fin 5).val, hx'⟩
#meta_defeq (Classical.choice ⟨x⟩), (Classical.choice ⟨x + 0⟩), x
#meta_defeq (e₁ ▸ e₂ : x = x), e₂
end Proofs

section Functions
variable (f g : Nat → Nat) (k : Nat → Nat → Nat)
#meta_defeq f, fun x => f x, fun x => f (x + 0), fun x => f (0 + x), fun x => (fun y => f y) x,
  f ∘ id, id f, id ∘ f, fun x => f x + 0, g, Function.comp f (fun x => x), fun x => (f, g).1 x
#meta_defeq k, fun a b => k a b, fun a => k a, fun a => (fun _ => k a) 7, fun a b => k b a,
  flip (flip k), fun a b => Function.uncurry k (a, b), Function.curry (Function.uncurry k)
#meta_defeq Nat.add, fun a b => a + b, fun a b => b + a, @HAdd.hAdd Nat Nat Nat _, @Add.add Nat _
#meta_defeq (fun (_ : Nat) => 0), fun x => 0 * x, fun x => x - x, Function.const Nat 0
end Functions

section Types
#meta_defeq Nat → Nat, ∀ _ : Nat, Nat, (fun a => Nat → a) Nat, id (Nat → Nat), Nat → Fin 1
#meta_defeq Fin (2 + 3), Fin 5, { i : Nat // i < 5 }, Fin (10 / 2), id (Fin 5), Fin 6
#meta_defeq (fun (n : Nat) => Fin n), Fin, fun n => id (Fin n), fun n => Fin (n + 0)
#meta_defeq Type, Sort 1, Type 0, Prop, id Type
#meta_defeq (Nat × Nat), Prod Nat Nat, Nat × Fin 1, Sigma (fun _ : Nat => Nat)
end Types

section Literals
#meta_defeq "ab", String.ofList ['a', 'b'], "a" ++ "b", "a".push 'b', String.singleton 'a' ++ "b",
  "ba", "ab" ++ "", "" ++ "ab", String.ofList ['a', 'b'], "a\u0062"
#meta_defeq "", String.ofList [], "" ++ "", " "
#meta_defeq "é\n𝔸\x00", String.ofList ['é', '\n', '𝔸', '\x00'], "é\n𝔸", String.ofList ['é', '\n', '𝔸']
#meta_defeq 'a', Char.ofNat 97, Char.ofNat 0x61, '\x61', Char.ofNat 98, 'A'.toLower, Char.ofNat 0xD800,
  Char.ofNat 'a'.toNat
#meta_defeq (-5 : Int), Int.negSucc 4, -(5 : Int), (5 : Int) - 10, Int.neg 5, 2 - 7, -(Int.ofNat 5),
  Int.subNatNat 0 5, -4, Int.negSucc 5, (-5 : Int) * 1, Int.tdiv (-11) 2, Int.fdiv (-9) 2, Int.ediv (-9) 2
#meta_defeq (5 : BitVec 8), 5#8, BitVec.ofNat 8 261, (261 : BitVec 8), BitVec.ofFin 5, 6#8, 5#8 + 0#8,
  250#8 + 11#8, ~~~250#8, (5#16).truncate 8, (-251 : BitVec 8)
#meta_defeq (1 : Fin 3), 7, 4, Fin.last 2, 2, 5 + 2, 2 + 2, Fin.ofNat 3 10, (2 : Fin 3) * 2, 1 - 0
#meta_defeq (5 : UInt8), 261, UInt8.ofNat 5, 250 + 11, UInt8.ofBitVec 5, 5 % 0, 6
end Literals

section Decide
#meta_defeq decide (3 < 5), true, Nat.blt 3 5, 3 == 3, decide (3 = 3), !false, decide (5 < 3),
  (Nat.decLt 3 5).decide, "a" == "a", decide ("a" = "b"), (2 ^ 100).testBit 100, decide ('a' < 'b')
end Decide

section Quotients
variable (r : Nat → Nat → Prop) (f : Nat → Nat) (hf : ∀ a b, r a b → f a = f b) (x y : Nat)
  (q : Quot r) (k : Nat → Nat → Nat) (hk : ∀ a b, r a b → k a = k b)
#meta_defeq Quot.lift f hf (Quot.mk r x), f x, f (x + 0), Quot.lift f hf q, f y,
  Quot.lift f hf (id (Quot.mk r x)), (Quot.mk r x).lift f hf,
  Quot.lift k hk (Quot.mk r x) y
#meta_defeq Quot.mk r x, Quot.mk r (x + 0), Quot.mk r y, q
#meta_defeq (Quot.lift (r := r) k hk (Quot.mk r x)), k x, fun y => Quot.lift k hk (Quot.mk r x) y
#meta_defeq (Quotient.lift (s := ⟨Eq, ⟨Eq.refl, Eq.symm, Eq.trans⟩⟩) f (fun _ _ h => congrArg f h)
  (Quotient.mk _ x)), f x
end Quotients

section Unfolding
@[irreducible] def irr : Nat := 5
opaque op : Nat := 5
@[reducible] def red : Nat := 5
def viaIrr : Nat := irr
axiom ax5 : Nat
def poly (α : Type u) (a : α) : α := a
def wfHalf (n : Nat) : Nat := if h : n < 2 then 0 else 1 + wfHalf (n - 2)
def structHalf : Nat → Nat | 0 => 0 | 1 => 0 | n + 2 => 1 + structHalf n
#meta_defeq (5 : Nat), irr, red, viaIrr, op, ax5, poly Nat 5, poly Nat irr, wfHalf 10,
  structHalf 10, wfHalf 11, wfHalf (irr + irr)
end Unfolding

/-! Matches, conditionals and instances: what each mode lets the unifier unfold. -/

section Matches
variable (n m : Nat) (xs : List Nat) (o : Option Nat) (b : Bool)
def matchy (n : Nat) : Nat := match n with | 0 => 10 | k + 1 => k
@[reducible] def matchyR (n : Nat) : Nat := match n with | 0 => 10 | k + 1 => k
instance instAddPair : Add (Nat × Nat) := ⟨fun a b => (a.1 + b.1, a.2 + b.2)⟩
@[instance] abbrev instMulPair : Mul (Nat × Nat) := ⟨fun a b => (a.1 * b.1, a.2 * b.2)⟩
#meta_defeq (4 : Nat), matchy 5, matchyR 5, matchy (n + 5) - n, [1, 2, 3, 4].length, (if 2 < 3 then 4 else 5), (match (3 : Nat) with | 0 => 0 | k + 1 => k + 2),
  (some 4).getD 0, (cond true 4 5), (dite (2 < 3) (fun _ => 4) (fun _ => 5)), (4, 5).1, Nat.succ (matchy 4)
#meta_defeq matchy (n + 1), n, matchyR (n + 1), matchy n, matchyR n, (match n + 1 with | 0 => 10 | k + 1 => k), (n + 1) - 1, Nat.pred (n + 1)
#meta_defeq ((1, 2) + (3, 4) : Nat × Nat), (4, 6), ((1 + 3, 2 + 4) : Nat × Nat), (Prod.mk 4 6), ((2, 3) * (2, 2) : Nat × Nat)
#meta_defeq (n + 0 : Nat), n, 0 + n, n * 1, Nat.add n 0, HAdd.hAdd n 0, (n + 0) + 0, @HAdd.hAdd Nat Nat Nat ⟨Nat.add⟩ n 0, id n
#meta_defeq (o.map id), o, (match o with | some x => some x | none => none), o <|> none, (none <|> o)
#meta_defeq (xs ++ []), xs, ([] ++ xs), xs.append [], xs.map id, (List.cons n xs).tail, xs.reverse.reverse
#meta_defeq (!(!b)), b, (b && true), (true && b), (false || b), (b || false), not (not b), decide (b = true)
end Matches
