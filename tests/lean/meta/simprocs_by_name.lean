import Lean
/-!
spec 027 FR27: each of Lean's built-in simprocs that slean's `simp` runs itself, called by its name on some 400 terms: written
as the term, with metadata around it, as the value of a metavariable, and with its parts so. Prints each step that isn't "go
on". And each called by compiled code, which gives it only the arguments that it uses.
-/
open Lean Meta Elab Term
open Simp (SimpM)

/-- A step of either kind. -/
class IsStep (α : Type) where
  step : α → Sum Simp.Step Simp.DStep
instance : IsStep Simp.Step := ⟨.inl⟩
instance : IsStep Simp.DStep := ⟨.inr⟩

/-- Each simproc's name, and a call of it. Lean's compiler knows which arguments a function uses, and leaves the others out where
it calls one (`_redArg`): `simp`'s methods, context and state for most of these. -/
macro "called% " names:ident,* : term => do
  let calls ← names.getElems.mapM fun n => `((``$n, fun e => return IsStep.step (← ($n:ident e))))
  `(#[$calls,*])

def called : Array (Name × (Expr → SimpM (Sum Simp.Step Simp.DStep))) := called% dreduceIte, dreduceDIte, reduceIte, reduceDIte, reduceCtorEq,
  Nat.reduceSucc, Nat.reduceLog2, Nat.reduceAdd, Nat.reduceMul, Nat.reduceSub, Nat.reduceDiv, Nat.reduceMod,
  Nat.reduceAnd, Nat.reduceOr, Nat.reduceXor, Nat.reduceGcd, Nat.reducePow, Nat.reduceBEq, Nat.reduceBNe,
  Nat.reduceLT, Nat.reduceGT, Nat.reduceEqDiff, Nat.reduceBeqDiff, Nat.reduceBneDiff, Nat.reduceLeDiff,
  Nat.reduceSubDiff, Nat.isValue, Nat.reduceDvd,
  Int.isPosValue, Int.reduceNeg, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceDiv, Int.reduceMod,
  Int.reducePow, Int.reduceLT, Int.reduceLE, Int.reduceGT, Int.reduceGE, Int.reduceEq, Int.reduceNe,
  Int.reduceBEq, Int.reduceBNe, Int.reduceDvd, Int.reduceNegSucc, Int.reduceOfNat, Int.reduceNatCast,
  Int.reduceNatCast', Int.reduceAbs, Int.reduceToNat,
  Fin.reduceFinMk, Fin.isValue, Fin.reduceSucc, Fin.reduceRev, Fin.reduceLast, Fin.reduceAdd, Fin.reduceMul,
  Fin.reduceSub, Fin.reduceDiv, Fin.reduceMod, Fin.reduceAnd, Fin.reduceOr, Fin.reduceXor, Fin.reducePow,
  Fin.reduceLT, Fin.reduceLE, Fin.reduceGT, Fin.reduceGE, Fin.reduceEq, Fin.reduceNe, Fin.reduceBEq,
  Fin.reduceBNe, Fin.reduceOfNat, Fin.reduceCastSucc, Fin.reduceCastAdd, Fin.reduceAddNat, Fin.reduceNatAdd,
  Fin.reduceCastLT, Fin.reduceCastLE, Fin.reduceSubNat, Fin.reducePred, List.reduceReplicate,
  Grind.unfoldReducibleSimproc, Grind.pushNot, Grind.simpEq, Grind.simpOr, Grind.simpDIte,
  Grind.reduceCtorEqCheap, Grind.simpForall, Grind.simpExists,
  Grind.Arith.normNatAddInst, Grind.Arith.normNatMulInst, Grind.Arith.normNatSubInst, Grind.Arith.normNatDivInst,
  Grind.Arith.normNatModInst, Grind.Arith.normNatPowInst, Grind.Arith.normIntNegInst, Grind.Arith.normIntAddInst,
  Grind.Arith.normIntMulInst, Grind.Arith.normIntSubInst, Grind.Arith.normIntDivInst, Grind.Arith.normIntModInst,
  Grind.Arith.normIntPowInst, Grind.Arith.normNatCastInst, Grind.Arith.normNatOfNatInst,
  Grind.Arith.normIntOfNatInst, Grind.Arith.normNatCastNum, Grind.Arith.normIntCastNum, Grind.Arith.expandPow01,
  Grind.Arith.expandDiv, Grind.Arith.normFieldInv

def terms : Array String := #[
  -- natural numbers
  "(2:Nat) + 3", "x + 3", "2 + x", "(2:Nat) * 3", "0 * x", "(7:Nat) - 3", "(3:Nat) - 7", "(7:Nat) / 2", "(7:Nat) / 0",
  "(7:Nat) % 2", "(7:Nat) % 0", "(7:Nat) &&& 3", "(7:Nat) ||| 8", "(7:Nat) ^^^ 2", "Nat.gcd 12 18", "Nat.gcd 0 0",
  "Nat.gcd x 0", "(2:Nat) ^ 10", "(2:Nat) ^ 0", "(0:Nat) ^ 0", "x ^ 2", "(2:Nat) ^ x", "Nat.succ 3", "Nat.succ x",
  "Nat.log2 1000", "Nat.log2 0", "Nat.log2 1", "Nat.log2 x", "18446744073709551615 + (1:Nat)",
  "340282366920938463463374607431768211456 * (18446744073709551616:Nat)", "18446744073709551616 - (1:Nat)",
  "340282366920938463463374607431768211456 / (18446744073709551617:Nat)",
  "340282366920938463463374607431768211456 % (18446744073709551617:Nat)", "Nat.gcd 340282366920938463463374607431768211456 6",
  "340282366920938463463374607431768211457 &&& (18446744073709551617:Nat)",
  "340282366920938463463374607431768211457 ||| (18446744073709551617:Nat)",
  "340282366920938463463374607431768211457 ^^^ (18446744073709551617:Nat)", "Nat.log2 340282366920938463463374607431768211456",
  "(2:Nat) < 3", "(3:Nat) < 3", "(2:Nat) > 3", "(4:Nat) > 3", "(2:Nat) ≤ 3", "(3:Nat) ≤ 2", "(3:Nat) ≥ 2", "x ≤ 3", "3 ≤ x",
  "x < 3", "(2:Nat) == 3", "(2:Nat) == 2", "(2:Nat) != 3", "(2:Nat) != 2", "x == 3", "x != 3", "(2:Nat) ≠ 3", "x ≠ 3",
  "x + 2 = 5", "x + 5 = 2", "x + 2 = y + 2", "x + 2 = y + 5", "x + 5 = y + 2", "5 = x + 2", "2 = x + 5", "x + 2 = 2",
  "x + 1 = x + 1", "x + 0 = y", "(2:Nat) = 2", "(2:Nat) = 3", "x + 1 = 0", "0 = x + 1", "Nat.succ x = 3", "2 + x = 5",
  "x = y", "x = 3", "3 = x", "x + 1 = y", "x = y + 1", "x + y + 2 = 4", "x + 2 + 3 = y + 1", "Nat.succ (x + 1) = y + 1",
  "x + 2 == 5", "x + 5 == 2", "x + 2 == y + 2", "x + 2 == y + 5", "x + 5 == y + 2", "5 == x + 2", "2 == x + 5", "x + 2 == 2",
  "x + 2 != 5", "x + 5 != 2", "x + 2 != y + 2", "x + 2 != y + 5", "x + 5 != y + 2", "5 != x + 2", "2 != x + 5", "x + 2 != 2",
  "x + 2 ≤ 5", "x + 5 ≤ 2", "x + 2 ≤ y + 2", "x + 2 ≤ y + 5", "x + 5 ≤ y + 2", "5 ≤ x + 2", "2 ≤ x + 5", "x ≤ x + 2",
  "x + 2 ≤ x", "x + 2 ≤ 2", "2 ≤ x + 2", "x ≤ y", "x + 1 ≤ y", "Nat.succ x ≤ 3", "x + 5 ≤ 5",
  "x + 5 - 2", "x + 2 - 5", "(x + 5) - (y + 2)", "(x + 2) - (y + 5)", "x + 2 - 2", "5 - (x + 2)", "2 - (x + 5)",
  "(x + 2) - (y + 2)", "x - 2", "2 - x", "x + 2 - x", "(x + 2 : Nat) - (2 + 3)",
  "(2:Nat) ∣ 6", "(2:Nat) ∣ 7", "(0:Nat) ∣ 0", "(0:Nat) ∣ 3", "x ∣ 3", "(3:Nat) ∣ x", "(3:Nat) ∣ 340282366920938463463374607431768211455",
  "(3 : Nat)", "x", "@OfNat.ofNat Nat 3 ⟨3⟩", "@OfNat.ofNat Nat 3 (instOfNatNat 3)", "@HAdd.hAdd Nat Nat Nat ⟨Nat.add⟩ 2 3",
  "@HAdd.hAdd Nat Nat Nat ⟨fun a b => a * b⟩ 2 3", "@LT.lt Nat ⟨fun a b => b < a⟩ 2 3", "@BEq.beq Nat ⟨fun _ _ => true⟩ 2 3",
  "@LE.le Nat ⟨fun a b => b ≤ a⟩ (x + 2) 5", "@HSub.hSub Nat Nat Nat ⟨fun a _ => a⟩ (x + 5) 2",
  "@Dvd.dvd Nat ⟨fun _ _ => True⟩ 2 7", "@HPow.hPow Nat Nat Nat ⟨fun a _ => a⟩ 2 3",
  -- integers
  "(2:Int) + 3", "(2:Int) + -3", "-(2:Int)", "-(-2:Int)", "-(0:Int)", "-(-0:Int)", "-i", "- -i", "(2:Int) * -3", "(2:Int) - 5",
  "(7:Int) / -2", "(-7:Int) / 2", "(7:Int) / 0", "(-7:Int) % 2", "(-7:Int) % -2", "(7:Int) % 0", "(7:Int) % -2", "(-2:Int) ^ 3",
  "(-2:Int) ^ 4", "(-2:Int) ^ 0", "(0:Int) ^ 0", "i ^ 2", "(2:Int) ^ x", "i + 3", "3 + i", "i * 3", "i - i",
  "(2:Int) < 3", "(-2:Int) < -3", "(2:Int) ≤ 2", "(-2:Int) ≤ -3", "(2:Int) > -3", "(-2:Int) ≥ 3", "(2:Int) = 2", "(2:Int) = -2",
  "(2:Int) ≠ 2", "(2:Int) ≠ -2", "(2:Int) == 2", "(2:Int) == -2", "(2:Int) != 2", "(2:Int) != -2", "i = 3", "i < 3", "i == 3",
  "(-0:Int) = 0", "(18446744073709551616:Int) + -18446744073709551617", "(-18446744073709551616:Int) * 18446744073709551616",
  "Int.natAbs (-5)", "Int.natAbs 5", "Int.natAbs i", "Int.toNat (-5)", "Int.toNat 5", "Int.toNat 0", "Int.toNat i",
  "Int.negSucc 3", "Int.negSucc x", "Int.ofNat 3", "Int.ofNat x", "Int.ofNat 0", "((3:Nat):Int)", "((x:Nat):Int)",
  "@Nat.cast Int instNatCastInt 3", "@NatCast.natCast Int instNatCastInt 3", "@NatCast.natCast Int ⟨fun _ => 0⟩ 3",
  "@IntCast.intCast Int ⟨id⟩ 3", "@Nat.cast Int instNatCastInt x", "(2:Int) ∣ -6", "(4:Int) ∣ 6", "(0:Int) ∣ 0", "(0:Int) ∣ 4", "(-3:Int) ∣ 9",
  "i ∣ 6", "(3 : Int)", "(-3 : Int)", "(0 : Int)", "i", "@OfNat.ofNat Int 3 ⟨3⟩", "@HAdd.hAdd Int Int Int ⟨Int.add⟩ 2 3",
  "@Neg.neg Int ⟨Int.neg⟩ 3", "@Neg.neg Int ⟨id⟩ 3", "Int.neg 3", "Int.add 2 3",
  -- `Fin`
  "(2 : Fin 5) + 4", "(2 : Fin 5) * 4", "(2 : Fin 5) - 4", "(4 : Fin 5) - 2", "(4 : Fin 5) / 2", "(4 : Fin 5) % 3", "(4 : Fin 5) / 0",
  "(4 : Fin 5) % 0", "(3 : Fin 5) &&& 6", "(3 : Fin 5) ||| 4", "(3 : Fin 5) ^^^ 4", "(3 : Fin 5) ^ 2", "(3 : Fin 5) ^ 0", "a + 2", "a ^ 2",
  "Fin.succ (2 : Fin 5)", "Fin.succ a", "Fin.rev (2 : Fin 5)", "Fin.rev a", "Fin.last 4", "Fin.last 0", "Fin.last x",
  "(2 : Fin 5) < 4", "(2 : Fin 5) ≤ 2", "(2 : Fin 5) > 4", "(2 : Fin 5) ≥ 4", "(2 : Fin 5) = 7", "(2 : Fin 5) = 4", "(2 : Fin 5) ≠ 7",
  "(2 : Fin 5) ≠ 4", "(2 : Fin 5) == 7", "(2 : Fin 5) != 7", "a = 2", "a < 2", "(7 : Fin 5)", "(4 : Fin 5)", "(0 : Fin 5)", "a",
  "Fin.ofNat 5 7", "Fin.ofNat 5 x", "Fin.castSucc (2 : Fin 5)", "Fin.castSucc a", "Fin.castAdd 3 (2 : Fin 5)", "Fin.castAdd x (2 : Fin 5)",
  "Fin.addNat (2 : Fin 5) 3", "Fin.addNat a 3", "Fin.addNat (2 : Fin 5) x", "Fin.natAdd 3 (2 : Fin 5)", "Fin.natAdd 3 a",
  "Fin.natAdd x (2 : Fin 5)", "Fin.castLT (2 : Fin 5) (by decide : 2 < 3)", "Fin.castLE (by decide : 5 ≤ 7) (2 : Fin 5)",
  "Fin.castLE (by decide : 5 ≤ 7) a", "Fin.subNat 2 (4 : Fin (5 + 2)) (by decide)", "Fin.pred (3 : Fin (4 + 1)) (by decide)",
  "Fin.pred (3 : Fin 5) (by decide)", "(⟨3, by decide⟩ : Fin 5)", "(⟨0, by decide⟩ : Fin 1)", "Fin.mk (n := 5) (2 + 1) (by decide)",
  "(2 : Fin (3 + 2)) + 4", "(2 : Fin (x + 3))", "(2 : Fin (x + 3)) + 1", "(1000 : Fin 18446744073709551617) - 1001",
  -- conditions
  "if 2 < 3 then x else y", "if 3 < 2 then x else y", "if p then x else y", "if x = x then x else y", "if True then x else y",
  "if False then x else y", "if ¬ False then x else y", "if h : 2 < 3 then Fin.castLT (2 : Fin 5) h else 0",
  "if h : 3 < 2 then x else y", "if h : p then x else y", "if h : True then x else y", "if h : False then x else y",
  "if h : p then q else ¬ q", "if h : p then q else q", "@ite Nat (x < y) (Nat.decLt x y) x y", "@ite Nat (2 < 3) (Classical.propDecidable _) x y",
  "@dite Nat (2 < 3) (Classical.propDecidable _) (fun _ => x) (fun _ => y)", "ite (c := 2 < 3) (α := Prop) p q",
  -- constructors
  "some x = none", "none = some x", "some x = some y", "[x] = []", "x :: [y] = [x]", "Nat.succ x = Nat.zero", "Nat.succ x = Nat.succ y",
  "true = false", "true = true", "false = b", "(Sum.inl x : Sum Nat Nat) = Sum.inr y", "(x, y) = (y, x)", "Nat.zero = 1", "(0 : Nat) = 1",
  "(Int.ofNat 3) = Int.negSucc 2", "(\"a\" : String) = \"b\"", "'a' = 'b'", "LE.le x y = LT.lt x y", "[x, y] = [x]", "HEq (some x) (none : Option Nat)",
  "(⟨3, by decide⟩ : Fin 5) = 4", "Option.some = fun (x : Nat) => none", "List.replicate 3 x", "List.replicate 0 x", "List.replicate x y",
  "List.replicate 2 (x + 1)", "List.replicate (1 + 1) x",
  -- propositions
  "¬ (p ∧ q)", "¬ (p ∨ q)", "¬ ¬ p", "¬ (x ≤ y)", "¬ (x < y)", "¬ (i ≤ 3)", "¬ (∀ x : Nat, x = 0)", "¬ (∃ x : Nat, x = 0)", "¬ (p → q)",
  "¬ (x = y)", "¬ (p = q)", "¬ (p ↔ q)", "¬ True", "¬ False", "¬ (b = true)", "¬ (b = false)", "¬ (∀ h : p, q)", "¬ (if p then q else r)",
  "¬ (if h : p then q else r)", "¬ (p ≠ q)", "¬ (x ≠ y)", "¬ (b = c)", "¬ (∀ x : Nat, p)", "¬ (∃ h : p, q)", "¬ p",
  "p = True", "True = p", "p = False", "False = p", "p = p", "p = q", "(x = y) = True", "(b = true) = False", "b = true", "b = false", "true = b",
  "x = x", "(p ∧ q) = (p ∧ q)", "p = ¬ p", "(¬ p) = p", "(¬ p) = ¬ q", "(p : Prop) = (q : Prop)", "(p ↔ q) = True",
  "p ∨ (q ∨ r)", "p ∨ True", "True ∨ p", "p ∨ False", "False ∨ p", "(p ∨ q) ∨ r", "p ∨ p", "p ∨ ¬ p", "¬ p ∨ p", "p ∨ q", "q ∨ p", "p ∨ (q ∨ p)",
  "p ∨ (p ∨ q)", "(q ∨ p) ∨ p", "p ∧ q", "p ∧ True", "p ↔ q", "p → q", "True → p", "False → p", "p → False", "p → True", "p → p", "x = y → p", "∀ x : Nat, True",
  "∀ x : Nat, p", "∀ h : True, q", "∀ h : p, q", "∀ x : Nat, (x = 0 ∨ p)", "∀ x : Nat, (p ∨ x = 0)", "∀ x : Nat, ((∀ y : Nat, y = x) ∨ p)",
  "∀ x : Nat, (p ∨ (∀ y : Nat, y = x))", "∀ x : Nat, ((x ≠ 0) ∨ p)", "∀ x : Nat, x = 0 ∧ p", "∀ x : Nat, x = x → (x = 0 ∧ p)", "∀ x y : Nat, x = y ∧ y = x",
  "∀ x : Nat, False", "∀ (h : False), p", "∀ h : (True), (h = h)", "∀ h : False, (h = h)", "∀ f : Fin 0, f = f", "∀ (h : p), (h = h)",
  "∃ x : Nat, p", "∃ x : Nat, (x = 0 ∧ p)", "∃ x : Nat, (p ∧ x = 0)", "∃ x : Nat, (x = 0 ∨ x = 1)", "∃ x : Nat, True", "∃ x : Nat, False", "∃ x : Nat, x = x",
  "∃ x : Fin 0, p", "∃ h : p, q", "∃ x : Nat, ∃ y : Nat, x = y", "∃ x : Nat, (x = 0 → p)", "∃ x : Nat, (∃ y : Nat, p)", "Exists (fun x : Nat => p)", "@Exists Nat (Eq 0)",
  "∃ x : Nat, (p → x = 0)", "@Exists Nat f",
  -- instances of the arithmetic
  "@HAdd.hAdd Nat Nat Nat (@instHAdd Nat ⟨Nat.add⟩) x y", "@HMul.hMul Nat Nat Nat ⟨Nat.mul⟩ x y", "@HMul.hMul Nat Nat Nat (@instHMul Nat ⟨Nat.mul⟩) x y",
  "@HSub.hSub Nat Nat Nat (@instHSub Nat ⟨Nat.sub⟩) x y", "@HDiv.hDiv Nat Nat Nat (@instHDiv Nat ⟨Nat.div⟩) x y", "@HMod.hMod Nat Nat Nat (@instHMod Nat ⟨Nat.mod⟩) x y",
  "@HMod.hMod Nat Nat Nat ⟨Nat.mod⟩ x y", "@HPow.hPow Nat Nat Nat (@instHPow Nat Nat ⟨Nat.pow⟩) x y", "@HPow.hPow Nat Nat Nat (@instHPow Nat Nat ⟨fun a b => a ^ b⟩) x y",
  "@Neg.neg Int ⟨Int.neg⟩ i", "@HAdd.hAdd Int Int Int (@instHAdd Int ⟨Int.add⟩) i j", "@HMul.hMul Int Int Int (@instHMul Int ⟨Int.mul⟩) i j",
  "@HSub.hSub Int Int Int (@instHSub Int ⟨Int.sub⟩) i j", "@HDiv.hDiv Int Int Int (@instHDiv Int ⟨Int.ediv⟩) i j", "@HMod.hMod Int Int Int (@instHMod Int ⟨Int.emod⟩) i j",
  "@HPow.hPow Int Nat Int (@instHPow Int Nat ⟨Int.pow⟩) i x", "@HAdd.hAdd Nat Nat Nat (@instHAdd Nat ⟨fun a _ => a⟩) x y", "@NatCast.natCast Int ⟨Int.ofNat⟩ x",
  "@HAdd.hAdd Nat Nat Nat instHAdd x y", "x + y", "x * y", "x - y", "x / y", "x % y", "x ^ y", "i + j", "i * j", "i - j", "i / j", "i % j", "i ^ x",
  "@HAdd.hAdd Nat Nat Nat (g1 ()) x y", "@Add.add Nat ⟨Nat.add⟩ x y", "@Neg.neg Int (g2 ()) i", "@NatCast.natCast Int (g3 ()) x", "@OfNat.ofNat Nat 3 (g4 ())", "@OfNat.ofNat Int 3 (g5 ())",
  "@OfNat.ofNat Int 3 (@instOfNat 3)", "@OfNat.ofNat Nat x (instOfNatNat x)",
  -- semirings and fields
  "x ^ 1", "x ^ 0", "i ^ 1", "i ^ 0", "x ^ (0 + 1)", "u ^ 1", "u ^ 0", "u / v", "u / 2", "x / 2", "i / 2", "u⁻¹", "(2 : Rat)⁻¹", "(1/2 : Rat)⁻¹", "(0 : Rat)⁻¹", "(-2 : Rat)⁻¹",
  "((2:Nat) : Rat)⁻¹", "((2:Rat) + 3)⁻¹", "((2:Rat) + u)⁻¹", "((2:Nat) : Rat)", "((2:Int) : Rat)", "((-2:Int) : Rat)", "((x:Nat) : Rat)", "((i:Int) : Rat)", "((0:Int) : Rat)",
  "@Nat.cast Rat inferInstance 2", "(2 : Rat) / 3", "(2 : Rat) ^ (-1 : Int)",
  -- abbreviations
  "myAdd x y", "myAdd (myAdd x y) y", "myId x", "fun z : Nat => myAdd z x", "myAdd", "@id Nat (myAdd x y)", "myPair.1", "myProp p", "∀ z : Nat, myProp (z = x)", "myNot p", "GT.gt x y", "GE.ge x y"]

abbrev myAdd (a b : Nat) : Nat := a + b
@[reducible] def myId (a : Nat) : Nat := a
abbrev myPair : Nat × Nat := (1, 2)
abbrev myProp (p : Prop) : Prop := p ∧ p
def myNot (p : Prop) : Prop := ¬ p

/-- A term's text and a number of it that no variable's or metavariable's name goes into. -/
def show' (e : Expr) : MetaM String := do
  let e ← instantiateMVars e
  let xs := ((← getLCtx).getFVars)
  return s!"{← ppExpr e} #{(e.abstract xs).hash}"

def showResult (k : String) (r : Simp.Result) : MetaM String := do
  let p ← match r.proof? with
    | none => pure ""
    | some p => do
      let ok ← try let t ← inferType p; pure (if ← isDefEq t (← mkEq (← mkFreshExprMVar none) r.expr) then "" else " (its type isn't an equation)")
        catch _ => pure " (no type)"
      pure s!" by {← show' p}{ok}"
  return s!"{k} {← show' r.expr}{p}{if r.cache then "" else " uncached"}"

def showStep : Simp.Step → MetaM String
  | .done r => showResult "done" r
  | .visit r => showResult "visit" r
  | .continue none => return ""
  | .continue (some r) => showResult "continue" r

def showDStep : Simp.DStep → MetaM String
  | .done e => return s!"done {← show' e}"
  | .visit e => return s!"visit {← show' e}"
  | .continue none => return ""
  | .continue (some e) => return s!"continue {← show' e}"

/-- `ask` by a call. -/
def askCalled (methods : Simp.Methods) (ctx : Simp.Context) (p : Expr → SimpM (Sum Simp.Step Simp.DStep)) (e : Expr) (inDSimp : Bool) :
    MetaM String := withoutModifyingState do
  try
    match (← Simp.SimpM.run ctx {} methods (if inDSimp then Simp.withInDSimp (p e) else p e)).1 with
    | .inl s => showStep s
    | .inr s => showDStep s
  catch ex => return s!"throws {← ex.toMessageData.toString}"

/-- The step at `e`, or the exception. -/
def ask (methods : Simp.Methods) (ctx : Simp.Context) (p : Sum Simp.Simproc Simp.DSimproc) (e : Expr) (inDSimp := false) : MetaM String := withoutModifyingState do
  try
    match p with
    | .inl p => showStep (← Simp.SimpM.run ctx {} methods (p e)).1
    | .inr p => showDStep (← Simp.SimpM.run ctx {} methods (if inDSimp then Simp.withInDSimp (p e) else p e)).1
  catch ex => return s!"throws {← ex.toMessageData.toString}"

/-- `e` as the value of a new metavariable. -/
def asMVar (e : Expr) : MetaM Expr := do
  let m ← mkFreshExprMVar (← try inferType e catch _ => pure (mkConst ``Nat))
  m.mvarId!.assign e
  return m

def variants (e : Expr) : MetaM (Array (String × Expr)) := do
  let md := fun e => mkMData (KVMap.empty.insert `note (.ofNat 1)) e
  let args := fun (f : Expr → MetaM Expr) => do return mkAppN e.getAppFn (← e.getAppArgs.mapM f)
  return #[("mdata", md e), ("mvar", ← asMVar e), ("mdata args", ← args (pure ∘ md)), ("mvar args", ← args asMVar),
    ("mdata fn", if e.isApp then mkApp (md e.appFn!) e.appArg! else e), ("beta", mkApp (.lam `z (mkConst ``Nat) e .default) (mkNatLit 0))]

/-- A step's kind and the numbers of its terms, or the exception. -/
def numbers (s : String) : String :=
  if s.startsWith "throws" then s else " ".intercalate ((s.splitOn " ").take 1 ++ (s.splitOn " ").filter (·.startsWith "#"))

def askAll : TermElabM Unit := do
  let env ← getEnv
  let ctx ← Simp.mkContext (simpTheorems := #[← getSimpTheorems]) (congrTheorems := ← getSimpCongrTheorems)
  let methods := Simp.mkDefaultMethodsCore #[← Simp.getSimprocs]
  let mut es := #[]
  for s in terms do
    let stx ← match Parser.runParserCategory env `term s with
      | .ok stx => pure stx
      | .error m => throwError "{s}: {m}"
    try
      let e ← withoutErrToSorry <| withSynthesize <| elabTerm stx none
      es := es.push (s, ← instantiateMVars e)
    catch ex => logInfo m!"{s}: {ex.toMessageData}"
  let raw := mkRawNatLit 3
  es := es ++ #[("3 raw", raw), ("3 raw + 3 raw", ← mkAdd raw raw), ("Nat.succ 3 raw", mkApp (mkConst ``Nat.succ) raw), ("Nat.zero", mkConst ``Nat.zero),
    ("3 raw = Nat.succ x", ← mkEq raw (← mkAppM ``Nat.succ #[(← getLocalDeclFromUserName `x).toExpr])), ("HAdd.hAdd 2 3 4", mkApp (← mkAdd (mkNatLit 2) (mkNatLit 3)) (mkNatLit 4)),
    ("a bound variable", mkApp2 (mkConst ``Nat.gcd) (.bvar 0) (mkNatLit 2)), ("Eq", mkConst ``Eq [.succ .zero])]
  let mut out := #[]
  let mut same := 0
  for (n, call) in called do
    let p ← match ← (Simp.getSimprocFromDecl n { env, opts := {} }).toBaseIO with
      | .ok p => pure p
      | .error e => throwError "{n}: {e.toString}"
    out := out.push s!"## {n}"
    for (s, e) in es do
      for d in (if p matches .inr _ then #[false, true] else #[false]) do
        let r ← ask methods ctx p e d
        unless r.isEmpty do out := out.push s!"{s}{if d then " (dsimp)" else ""}: {r}"
        for e' in #[e, ← asMVar e] do
          let (r', r) := (← askCalled methods ctx call e' d, ← ask methods ctx p e' d)
          if r' == r then same := same + 1 else out := out.push s!"  called: {r'}, and else {r}"
        for (k, e') in ← variants e do
          let r' ← ask methods ctx p e' d
          if r' != r && !(k == "beta" && r'.isEmpty) then out := out.push s!"  {k}: {if r'.isEmpty then "goes on" else numbers r'}"
  IO.println ("\n".intercalate out.toList)
  IO.println s!"called, {same} steps are the same"

example (x y : Nat) (i j : Int) (a : Fin 5) (p q r : Prop) (b c : Bool) (u v : Rat) (f : Nat → Prop) [Decidable p]
    (g1 : Unit → HAdd Nat Nat Nat) (g2 : Unit → Neg Int) (g3 : Unit → NatCast Int) (g4 : Unit → OfNat Nat 3) (g5 : Unit → OfNat Int 3) : True := by
  run_tac Tactic.withMainContext askAll
  trivial
