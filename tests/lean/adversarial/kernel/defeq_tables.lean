import Lean
/-!
Adversarial kernel test (spec 006 FR16, spec 014 FR1): definitional equality, rule by rule. Each
`#kernel_defeq t₀, t₁, …` compares every ordered pair of its terms (all of one type, over the
section's variables) twice: by the kernel's query (`Kernel.isDefEq` on the closed terms) and by
its declaration check (the theorem `∀ xs, tᵢ = tⱼ` proved by `fun xs => rfl`, sent to the kernel
with no elaborator in between). The table has a row per term: `1` where both accept, `.` where
both reject, `Q`/`C` where only the query/only the check accepts, `!` where a query throws.
-/
open Lean Meta Elab Command Term

def Adv.checkEq (xs : Array Expr) (a b : Expr) : TermElabM Bool := do
  let ty ← inferType a
  let lvl ← getLevel ty
  let type ← instantiateMVars (← mkForallFVars xs (mkApp3 (.const ``Eq [lvl]) ty a b))
  let value ← instantiateMVars (← mkLambdaFVars xs (mkApp2 (.const ``Eq.refl [lvl]) ty a))
  let ps := (collectLevelParams (collectLevelParams {} type) value).params.toList
  let d := Declaration.thmDecl { name := `Adv.checkEq.t, levelParams := ps, type, value }
  return ((← getEnv).addDeclCore 200000000 512 d none).toOption.isSome

elab "#kernel_defeq " ts:term,+ : command => runTermElabM fun xs => do
  -- The first term's type is the expected type of the others.
  let mut es := #[]
  for t in ts.getElems do
    let ty? ← match es[0]? with | some e => some <$> inferType e | none => pure none
    let e ← withoutErrToSorry (elabTerm t ty?)
    synthesizeSyntheticMVarsNoPostponing
    es := es.push (← instantiateMVars e)
  let env ← getEnv
  let ls ← liftMetaM (es.mapM fun e => do instantiateMVars (← mkLambdaFVars xs e))
  let mut rows := #[]
  for i in [0:es.size] do
    let mut row := ""
    for j in [0:es.size] do
      let q := Kernel.isDefEq env {} ls[i]! ls[j]!
      let c ← Adv.checkEq xs es[i]! es[j]!
      row := row.push <| match q, c with
        | .ok true, true => '1'
        | .ok false, false => '.'
        | .ok true, false => 'Q'
        | .ok false, true => 'C'
        | .error _, _ => '!'
    rows := rows.push row
  logInfo ("\n".intercalate rows.toList)

section Nats
variable (x y : Nat)
#kernel_defeq x, x + 0, x + 1 - 1, Nat.pred (x + 1), (fun a => a) x, id x, (x, y).1, 0 + x, x * 1,
  Nat.rec (motive := fun _ => Nat) x (fun _ r => r) 50, let a := x; a, have a := x; a,
  if 3 < 5 then x else y, y, Nat.add x 0, x ^ 1, max x x, dite True (fun _ => x) (fun _ => y)
#kernel_defeq Nat.succ x, x + 1, 1 + x, (x + 2).pred, x.succ + 0, Nat.succ (x + 0),
  (x + 1) + 0, y + 1, Nat.succ y
#kernel_defeq x + 3, (x + 1) + 2, Nat.succ (Nat.succ (Nat.succ x)), x.succ.succ.succ, 3 + x,
  x + Nat.succ 2, (x + 5) - 2, x + (1 + 2), x + y
#kernel_defeq 5, Nat.succ 4, 4 + 1, 10 / 2, Nat.succ (Nat.succ 3), 5 % 10, (5 : Fin 10).val,
  'a'.toNat - 92, [0, 1, 2, 3, 4].length, Nat.gcd 10 15, 2 ^ 2 + 1, Nat.log2 32,
  Nat.rec (motive := fun _ => Nat) 5 (fun _ r => r) 100, (5 : UInt8).toNat, (5 : UInt64).toNat,
  7 - 2, 5 &&& 7, 1 ||| 4, 6, Nat.zero, (2 ^ 64 + 5) - 2 ^ 64, (Nat.succ 4).succ.pred,
  "hello".length, 20 >>> 2, 5 <<< 0, 4 ^^^ 1
#kernel_defeq (0 : Nat), Nat.zero, 3 - 5, 7 / 0, 0 % 5, Nat.sub 0 1, x - x, 0 * x, x * 0,
  Nat.log2 0, 5 % 5, Nat.gcd 0 0, x % 1
end Nats

section Pairs
variable (p : Nat × Nat) (a b : Nat)
#kernel_defeq p, (p.1, p.2), Prod.mk p.fst p.snd, match p with | (a, b) => (a, b),
  Prod.rec (motive := fun _ => Nat × Nat) (fun a b => (a, b)) p, (p.2, p.1), p.swap.swap,
  (p.1, (p.1, p.2).2), (p.1 + 0, p.2)
#kernel_defeq p.1, Prod.fst p, (p.1, 5).1, Prod.rec (motive := fun _ => Nat) (fun a _ => a) p,
  Prod.casesOn (motive := fun _ => Nat) p (fun a _ => a), p.2, (Prod.swap p).2
#kernel_defeq (a, b), (Prod.casesOn (motive := fun _ => Nat × Nat) ((a, b), a).swap.swap (fun q _ => q)),
  ((a, b), 0).1, (a + 0, b)
end Pairs

section Units
variable (a b : Unit) (e₁ e₂ : PUnit.{4})
structure Empty0 where
structure Empty1 (n : Nat) where
variable (u₁ u₂ : Empty0) (v₁ v₂ : Empty1 3) (f₁ f₂ : Fin 1) (l₁ l₂ : ULift.{1} Unit)
#kernel_defeq a, b, (), PUnit.unit, id a
#kernel_defeq e₁, e₂, ⟨⟩
#kernel_defeq u₁, u₂, ⟨⟩
#kernel_defeq v₁, v₂, ⟨⟩
#kernel_defeq f₁, f₂, 0
#kernel_defeq l₁, l₂, ⟨()⟩
#kernel_defeq (a, b), (b, a), ((), ())
#kernel_defeq (fun (_ : Nat) => a), (fun _ => b)
end Units

section Proofs
variable (p q : Prop) (h₁ h₂ : p) (g₁ g₂ : p ∧ q) (x : Nat) (e₁ e₂ : x = x) (hx : x < 5) (hx' : x < 5)
#kernel_defeq h₁, h₂, (fun h => h) h₁, g₁.1, (And.intro g₂.1 g₂.2).1, id h₂
#kernel_defeq g₁, g₂, ⟨g₁.1, g₂.2⟩, And.intro h₁ g₁.2
#kernel_defeq e₁, e₂, rfl, Eq.refl x, Eq.symm e₁, Eq.trans e₁ e₂
#kernel_defeq (⟨x, hx⟩ : { n : Nat // n < 5 }), ⟨x, hx'⟩, ⟨x + 0, hx⟩, ⟨x, Nat.lt_of_lt_of_eq hx rfl⟩
#kernel_defeq (⟨h₁⟩ : PLift p), ⟨h₂⟩
#kernel_defeq (⟨x, hx⟩ : Fin 5), Fin.mk x hx', ⟨(⟨x, hx⟩ : Fin 5).val, hx'⟩
#kernel_defeq (Classical.choice ⟨x⟩), (Classical.choice ⟨x + 0⟩), x
#kernel_defeq (e₁ ▸ e₂ : x = x), e₂
end Proofs

section Functions
variable (f g : Nat → Nat) (k : Nat → Nat → Nat)
#kernel_defeq f, fun x => f x, fun x => f (x + 0), fun x => f (0 + x), fun x => (fun y => f y) x,
  f ∘ id, id f, id ∘ f, fun x => f x + 0, g, Function.comp f (fun x => x), fun x => (f, g).1 x
#kernel_defeq k, fun a b => k a b, fun a => k a, fun a => (fun _ => k a) 7, fun a b => k b a,
  flip (flip k), fun a b => Function.uncurry k (a, b), Function.curry (Function.uncurry k)
#kernel_defeq Nat.add, fun a b => a + b, fun a b => b + a, @HAdd.hAdd Nat Nat Nat _, @Add.add Nat _
#kernel_defeq (fun (_ : Nat) => 0), fun x => 0 * x, fun x => x - x, Function.const Nat 0
end Functions

section Types
#kernel_defeq Nat → Nat, ∀ _ : Nat, Nat, (fun a => Nat → a) Nat, id (Nat → Nat), Nat → Fin 1
#kernel_defeq Fin (2 + 3), Fin 5, { i : Nat // i < 5 }, Fin (10 / 2), id (Fin 5), Fin 6
#kernel_defeq (fun (n : Nat) => Fin n), Fin, fun n => id (Fin n), fun n => Fin (n + 0)
#kernel_defeq Type, Sort 1, Type 0, Prop, id Type
#kernel_defeq (Nat × Nat), Prod Nat Nat, Nat × Fin 1, Sigma (fun _ : Nat => Nat)
end Types

section Literals
#kernel_defeq "ab", String.ofList ['a', 'b'], "a" ++ "b", "a".push 'b', String.singleton 'a' ++ "b",
  "ba", "ab" ++ "", "" ++ "ab", String.ofList ['a', 'b'], "a\u0062"
#kernel_defeq "", String.ofList [], "" ++ "", " "
#kernel_defeq "é\n𝔸\x00", String.ofList ['é', '\n', '𝔸', '\x00'], "é\n𝔸", String.ofList ['é', '\n', '𝔸']
#kernel_defeq 'a', Char.ofNat 97, Char.ofNat 0x61, '\x61', Char.ofNat 98, 'A'.toLower, Char.ofNat 0xD800,
  Char.ofNat 'a'.toNat
#kernel_defeq (-5 : Int), Int.negSucc 4, -(5 : Int), (5 : Int) - 10, Int.neg 5, 2 - 7, -(Int.ofNat 5),
  Int.subNatNat 0 5, -4, Int.negSucc 5, (-5 : Int) * 1, Int.tdiv (-11) 2, Int.fdiv (-9) 2, Int.ediv (-9) 2
#kernel_defeq (5 : BitVec 8), 5#8, BitVec.ofNat 8 261, (261 : BitVec 8), BitVec.ofFin 5, 6#8, 5#8 + 0#8,
  250#8 + 11#8, ~~~250#8, (5#16).truncate 8, (-251 : BitVec 8)
#kernel_defeq (1 : Fin 3), 7, 4, Fin.last 2, 2, 5 + 2, 2 + 2, Fin.ofNat 3 10, (2 : Fin 3) * 2, 1 - 0
#kernel_defeq (5 : UInt8), 261, UInt8.ofNat 5, 250 + 11, UInt8.ofBitVec 5, 5 % 0, 6
end Literals

section Decide
#kernel_defeq decide (3 < 5), true, Nat.blt 3 5, 3 == 3, decide (3 = 3), !false, decide (5 < 3),
  (Nat.decLt 3 5).decide, "a" == "a", decide ("a" = "b"), (2 ^ 100).testBit 100, decide ('a' < 'b')
end Decide

section Quotients
variable (r : Nat → Nat → Prop) (f : Nat → Nat) (hf : ∀ a b, r a b → f a = f b) (x y : Nat)
  (q : Quot r) (k : Nat → Nat → Nat) (hk : ∀ a b, r a b → k a = k b)
#kernel_defeq Quot.lift f hf (Quot.mk r x), f x, f (x + 0), Quot.lift f hf q, f y,
  Quot.lift f hf (id (Quot.mk r x)), (Quot.mk r x).lift f hf,
  Quot.lift k hk (Quot.mk r x) y
#kernel_defeq Quot.mk r x, Quot.mk r (x + 0), Quot.mk r y, q
#kernel_defeq (Quot.lift (r := r) k hk (Quot.mk r x)), k x, fun y => Quot.lift k hk (Quot.mk r x) y
#kernel_defeq (Quotient.lift (s := ⟨Eq, ⟨Eq.refl, Eq.symm, Eq.trans⟩⟩) f (fun _ _ h => congrArg f h)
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
#kernel_defeq (5 : Nat), irr, red, viaIrr, op, ax5, poly Nat 5, poly Nat irr, wfHalf 10,
  structHalf 10, wfHalf 11, wfHalf (irr + irr)
end Unfolding
