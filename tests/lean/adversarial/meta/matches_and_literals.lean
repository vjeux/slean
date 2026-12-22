import Lean
/-!
Adversarial meta test (spec 040 FR92, spec 023 FR1): what reduces, and how far. Every term below, of literals of
each type at their borders, matchers over them, recursors, projections, quotients, lambdas and `let`s,
goes through `whnfCore`, `whnfR`, `whnfI`, `whnfD`, `whnf` at every transparency and configuration that changes
it, `reduce`, `unfoldDefinition?`, `Nat` folding (`reduceNat?`, `reduceBinNatOp`'s callers), `evalNat`,
`isConstructorApp?` and `toCtorIfLit`-like conversions; then the kernel's own `whnf`. What is stuck is
printed as it is.
-/
open Lean Meta Elab Command Term

namespace W
def f : Nat → Nat | 0 => 1 | 1 => 2 | n + 2 => n
def g : Nat → Nat | 5 => 1 | 100 => 2 | n => n
def h : String → Nat | "a" => 1 | "" => 0 | s => s.length
def c : Char → Nat | 'a' => 1 | '\n' => 2 | _ => 3
def i : Int → Nat | 0 => 0 | 5 => 1 | -3 => 2 | .ofNat n => n + 10 | .negSucc n => n + 20
def u : UInt8 → Nat | 0 => 1 | 255 => 2 | _ => 3
def fin : Fin 5 → Nat | 0 => 1 | 4 => 2 | _ => 3
def bv : BitVec 4 → Nat | 0#4 => 1 | 0xf#4 => 2 | _ => 3
def l : List Nat → Nat | [] => 0 | [a] => a | a :: b :: _ => a + b
def two : Nat → Nat → Nat | 0, _ => 1 | _, 0 => 2 | n + 1, m + 1 => two n m
def structural : Nat → Nat | 0 => 0 | n + 1 => structural n + 2
def wf (n : Nat) : Nat := if n = 0 then 0 else wf (n - 1) + 2
termination_by n
def bin (n : Nat) : Nat := (Nat.toDigits 2 n).length
structure S where (x : Nat) (y : Nat)
def s : S := { x := 3, y := 4 }
@[irreducible] def irr (n : Nat) := n + 1
@[reducible] def red (n : Nat) := n + 1
instance inst : Add S := ⟨fun a b => ⟨a.x + b.x, a.y + b.y⟩⟩
opaque op : Nat
axiom ax : Nat
theorem thm : 3 = 3 := rfl
noncomputable def ch : Nat := Classical.choice ⟨3⟩
def vec : (n : Nat) → Type | 0 => Unit | n + 1 => Nat × vec n
def q : Quot (fun a b : Nat => a = b) := Quot.mk _ 3
end W
open W

set_option maxRecDepth 100000 in
def terms : TermElabM (Array (TSyntax `term)) := do return #[
  ← `(f 0), ← `(f 1), ← `(f 2), ← `(f 7), ← `(f 1000000000000), ← `(fun n => f n), ← `(fun n => f (n + 2)), ← `(fun n => f (n + 1)), ← `(f (0 + 2)), ← `(f (Nat.succ (Nat.succ 3))), ← `(f op),
  ← `(g 5), ← `(g 100), ← `(g 6), ← `(g 1000), ← `(fun n => g n), ← `(fun n => g (n + 6)), ← `(h "a"), ← `(h ""), ← `(h "abc"), ← `(h ("" ++ "a")), ← `(c 'a'), ← `(c '\n'), ← `(c 'z'), ← `(c (Char.ofNat 97)),
  ← `(i 0), ← `(i 5), ← `(i (-3)), ← `(i 7), ← `(i (-7)), ← `(i (.negSucc 2)), ← `(i (2 - 5)), ← `(u 0), ← `(u 255), ← `(u 256), ← `(u 7), ← `(fin 0), ← `(fin 4), ← `(fin 9), ← `(fin 2), ← `(bv 0), ← `(bv 15), ← `(bv 16), ← `(bv 5),
  ← `(l []), ← `(l [1]), ← `(l [1, 2, 3]), ← `(two 3 5), ← `(two 5 3), ← `(fun n => two (n + 1) 1), ← `(structural 3), ← `(fun n => structural (n + 1)), ← `(fun n => structural n), ← `(structural (1 + 1)), ← `(wf 0), ← `(wf 3), ← `(fun n => wf n), ← `(bin 5),
  ← `(s.x), ← `(s.1 + s.2), ← `((s + s).x), ← `(({ s with x := 9 } : S).y), ← `(fun t : S => t.x), ← `((⟨3, 4⟩ : S).x), ← `(irr 1), ← `(red 1), ← `(op), ← `(ax), ← `(ch), ← `(vec 2), ← `(vec 0), ← `(Quot.lift (fun n : Nat => n + 1) (fun _ _ h => h ▸ rfl) q), ← `(q),
  ← `(1 + 1), ← `(2 * 3 + 4), ← `(5 - 7), ← `(7 / 0), ← `(7 % 0), ← `(2 ^ 10), ← `(2 ^ 100), ← `(Nat.gcd 12 18), ← `(10 ∣ 5), ← `(Nat.succ 4), ← `(Nat.pred 0), ← `(Nat.ble 3 4), ← `(Nat.beq 3 4), ← `(3 < 4), ← `(3 ≤ 4), ← `(decide (3 < 4)), ← `(Nat.lt 3 4), ← `(3 == 4),
  ← `(fun n : Nat => n + 0), ← `(fun n : Nat => 0 + n), ← `(fun n : Nat => n + 1 + 1), ← `(fun n : Nat => Nat.succ n), ← `(18446744073709551615 + 1), ← `(18446744073709551616 - 1), ← `(Nat.land 12 10), ← `(Nat.shiftLeft 1 70), ← `(Nat.log2 1000),
  ← `(Nat.rec (motive := fun _ => Nat) 0 (fun n r => n + r) 4), ← `(Nat.casesOn (motive := fun _ => Nat) 5 0 (fun n => n)), ← `(Bool.rec (motive := fun _ => Nat) 1 2 true), ← `(Eq.rec (motive := fun _ _ => Nat) 5 thm), ← `(Eq.mpr (rfl : Nat = Nat) 3), ← `(cast (rfl : Nat = Nat) 3),
  ← `(if 1 = 1 then 2 else 3), ← `(if 1 = 2 then 2 else 3), ← `(if op = 1 then 2 else 3), ← `(if true then 2 else 3), ← `(bif false then 2 else 3), ← `(dite (1 = 1) (fun _ => 2) (fun _ => 3)), ← `(let x := 5; x + 1), ← `(have x := 5; x + 1), ← `((fun x y => x + y) 1 2), ← `((fun x => x) (fun y : Nat => y) 3),
  ← `(id 3), ← `(id id 3), ← `(Function.comp Nat.succ Nat.succ 1), ← `(@OfNat.ofNat Nat 3 _), ← `((3 : Int)), ← `((-3 : Int)), ← `((3 : Fin 2)), ← `((300 : UInt8)), ← `('a'), ← `("ab"), ← `("ab".length), ← `("ab" ++ "c"), ← `('a'.toNat), ← `('a' = 'b'), ← `("a" == "b"),
  ← `((1, 2).1), ← `((1, 2).2 + 1), ← `(fun p : Nat × Nat => (p.1, p.2)), ← `([1, 2].length), ← `([1, 2] ++ [3]), ← `([1, 2].map Nat.succ), ← `(#[1, 2].size), ← `(#[1, 2][0]), ← `((some 3).get!), ← `((some 3).isSome), ← `(Option.map Nat.succ (some 1)), ← `(True ∧ False), ← `(¬ True), ← `(1 ≠ 2), ← `(∀ n : Nat, n = n), ← `(∃ n : Nat, n = 1),
  ← `((inferInstance : Add Nat)), ← `(instAddNat), ← `(Nat.add), ← `(@HAdd.hAdd Nat Nat Nat _ 1 2), ← `(Nat), ← `(Type), ← `(S), ← `(Acc.rec (motive := fun _ _ => Nat) (fun _ _ _ => 1) (Nat.lt_wfRel.wf.apply 0)), ← `(PUnit.unit), ← `((rfl : 1 = 1)), ← `(UInt8.ofNat 300), ← `((200 : UInt8) + 100), ← `((3 : Fin 5) + 4), ← `(5#4 + 12#4), ← `((1.5 : Float))]

def show' (e : Expr) : MetaM String := do
  let s := toString (← ppExpr (← instantiateMVars e))
  let s := (s.replace "\n" " ").replace "  " " "
  return if s.length > 140 then (s.take 140).toString ++ s!"… ({e.approxDepth} deep)" else s
def attempt (k : MetaM Expr) : MetaM String := do try show' (← k) catch _ => return "refused"

run_cmd liftTermElabM do
  for t in ← terms do
    let e ← elabTerm t none
    synthesizeSyntheticMVarsNoPostponing
    let e ← instantiateMVars e
    -- Under its binders, if it is a function's body that is asked for.
    let line ← lambdaTelescope e fun xs b => do
      let e := if xs.isEmpty then e else b
      let core ← attempt (whnfCore e)
      let mut out := #[s!"core {core}"]
      let mut last := core
      for (name, m) in [("none", TransparencyMode.none), ("reducible", .reducible), ("instances", .instances), ("default", .default), ("all", .all)] do
        let r ← attempt (withTransparency m (whnf e))
        if r != last then out := out.push s!"{name} {r}"
        last := r
      for (name, cfg) in [("no proj", (fun c => { c with proj := .no } : Meta.Config → Meta.Config)), ("no matches", ({ · with iota := false })), ("no beta", ({ · with beta := false })), ("no zeta", ({ · with zeta := false }))] do
        let r ← attempt (withConfig cfg (whnf e))
        if r != last then out := out.push s!"{name}: {r}"
      let full ← attempt (withTransparency .instances (reduce e))
      out := out.push s!"reduced {full}"
      let once ← try (do match ← unfoldDefinition? e with | some e => show' e | none => return "—") catch _ => pure "refused"
      out := out.push s!"once {once}"
      let nat ← try (do match ← reduceNat? e with | some e => show' e | none => return "—") catch _ => pure "refused"
      if nat != "—" then out := out.push s!"reduceNat? {nat}"
      let ev ← try (do match ← (evalNat e).run with | some n => return s!"{n}" | none => return "—") catch _ => pure "refused"
      if ev != "—" then out := out.push s!"evalNat {ev}"
      let ctor ← try (do match ← constructorApp'? e with | some (c, as) => return s!"{c.name} {as.size}" | none => return "—") catch _ => pure "refused"
      if ctor != "—" then out := out.push s!"constructor {ctor}"
      if xs.isEmpty && !e.hasMVar then
        let k ← try show' (← ofExceptKernelException (Kernel.whnf (← getEnv) {} e)) catch _ => pure "refused"
        out := out.push s!"kernel {k}"
      return "; ".intercalate out.toList
    logInfo m!"{t}: {line}"
