import Lean
/-!
Adversarial kernel test (spec 006 FR16, spec 014 FR1): quotients. `Quot.lift` and `Quot.ind` compute
on `Quot.mk` for every shape of underlying type: indexed families, structures (with projections
taken after the lift), empty and subsingleton types, functions, propositions, a type living in
`Prop`, quotients of quotients, and `Setoid` quotients through their instances. A lift is stuck on
a variable, extra arguments go through the lift, and `Quot.mk`s of related elements are equal only
by `Quot.sound` (an axiom), never by reduction. The raw declarations check the same facts without
the elaborator; `#print axioms` shows which theorems use `Quot.sound`.
-/

section Lifts
variable {α : Type u} {β : Type v} (r : α → α → Prop) (f : α → β) (h : ∀ a b, r a b → f a = f b)
theorem lift_mk (a : α) : Quot.lift f h (Quot.mk r a) = f a := rfl
theorem lift_mk' (a : α) : (Quot.mk r a).lift f h = f a := rfl
theorem lift_id (a : α) : Quot.lift f h (id (Quot.mk r a)) = f a := rfl
theorem lift_congr (q : Quot r) (g : β → γ) :
    g (Quot.lift f h q) = Quot.lift (g ∘ f) (fun a b hab => congrArg g (h a b hab)) q := by
  induction q using Quot.ind with | mk a => rfl

/-- error: Type mismatch -/
#guard_msgs (substring := true) in
theorem lift_stuck (q : Quot r) (a : α) : Quot.lift f h q = f a := rfl

/-- error: Type mismatch -/
#guard_msgs (substring := true) in
theorem mk_not_rfl (a b : α) (hab : r a b) : Quot.mk r a = Quot.mk r b := rfl

theorem mk_sound (a b : α) (hab : r a b) : Quot.mk r a = Quot.mk r b := Quot.sound hab
theorem lift_sound (a b : α) (hab : r a b) : Quot.lift f h (Quot.mk r a) = f b := h a b hab
end Lifts

/-! Structures, projections and extra arguments through a lift. -/

structure Pair (α : Type u) where
  fst : α
  snd : Nat

def pairQ (p : Pair Nat) : Quot (fun a b : Pair Nat => a.fst = b.fst) := Quot.mk _ p
def fstQ (q : Quot (fun a b : Pair Nat => a.fst = b.fst)) : Nat :=
  Quot.lift (fun p : Pair Nat => p.fst) (fun _ _ h => h) q
theorem fstQ_mk : fstQ (pairQ ⟨3, 4⟩) = 3 := rfl
theorem fstQ_mk' (a b c : Nat) : fstQ (pairQ ⟨a, b⟩) = fstQ (pairQ ⟨a, c⟩) := rfl
theorem pairQ_ne : pairQ ⟨3, 4⟩ = pairQ ⟨3, 5⟩ := Quot.sound rfl

def addQ : Quot (fun a b : Nat => a % 2 = b % 2) → Nat → Nat :=
  Quot.lift (fun a n => (a + n) % 2) (fun a b (h : a % 2 = b % 2) => funext fun n => by
    show (a + n) % 2 = (b + n) % 2; omega)
theorem addQ_mk : addQ (Quot.mk _ 7) 4 = 1 := rfl
theorem addQ_proj : (addQ (Quot.mk _ 7) 4, 0).1 = 1 := rfl

/-! Quotients of an indexed family, an empty type, `Unit`, a `Prop`, a function type, and a
quotient. -/

inductive Vec (α : Type u) : Nat → Type u where
  | nil : Vec α 0
  | cons : α → Vec α n → Vec α (n + 1)
def Vec.len : Vec α n → Nat | _ => n
def vecQ (v : Vec Nat n) : Nat := (Quot.mk (fun _ _ => True) v).lift (fun _ => n) (fun _ _ _ => rfl)
theorem vecQ_mk : vecQ (.cons 1 (.cons 2 .nil)) = 2 := rfl

theorem quot_empty (q : Quot (fun _ _ : Empty => True)) : False := Quot.ind (β := fun _ => False) (fun a => a.elim) q
theorem quot_unit (q : Quot (fun _ _ : Unit => False)) : q = Quot.mk _ () := by
  induction q using Quot.ind; rfl
theorem quot_prop (p : Prop) (h h' : p) (r : p → p → Prop) : Quot.mk r h = Quot.mk r h' := rfl
theorem quot_fun (f : Nat → Nat) :
    (Quot.mk (fun _ _ => True) f).lift (fun _ => 1) (fun _ _ _ => rfl) = 1 := rfl
def nested (q : Quot (fun _ _ : Quot (fun a b : Nat => a = b) => True)) : Nat :=
  q.lift (fun q' => q'.lift (fun _ => 5) (fun _ _ _ => rfl)) (fun a b _ => by
    induction a using Quot.ind; induction b using Quot.ind; rfl)
theorem nested_mk : nested (Quot.mk _ (Quot.mk _ 3)) = 5 := rfl

/-! `Setoid` quotients and dependent elimination. -/

instance parity : Setoid Nat := ⟨fun a b => a % 2 = b % 2, fun _ => rfl, fun h => h.symm, fun h h' => h.trans h'⟩
def Mod2 := Quotient parity
def Mod2.toBool (q : Mod2) : Bool := Quotient.lift (s := parity) (fun n => n % 2 == 1)
  (fun a b (h : a % 2 = b % 2) => by simp [h]) q
theorem toBool_three : Mod2.toBool (Quotient.mk _ 3) = true := rfl
theorem toBool_two : Mod2.toBool (Quotient.mk _ 2) = false := rfl
theorem mod2_eq : (Quotient.mk parity 2) = Quotient.mk parity 4 := Quotient.sound rfl
def Mod2.rep (q : Mod2) : { n : Nat // n < 2 } :=
  Quotient.lift (s := parity) (fun n => ⟨n % 2, Nat.mod_lt _ (by decide)⟩) (fun _ _ h => Subtype.ext h) q
theorem rep_five : (Mod2.rep (Quotient.mk _ 5)).val = 1 := rfl
def Mod2.isOne (q : Mod2) : Decidable (q = Quotient.mk _ 1) :=
  Quotient.recOnSubsingleton (motive := fun q => Decidable (q = Quotient.mk _ 1)) q fun n =>
    if h : n % 2 = 1 then isTrue (Quotient.sound h) else isFalse fun h' => h (Quotient.exact h')
theorem isOne_three : (Mod2.isOne (Quotient.mk _ 3)).decide = true := rfl
theorem isOne_four : (Mod2.isOne (Quotient.mk _ 4)).decide = false := rfl

/-! The raw kernel: the quotient package again, lifts on `Quot.mk`, and wrong instances of them. -/

open Lean Meta in
/--
info: quotient package again: accepted
---
info: lift on mk: accepted
---
info: mk of related elements by rfl: rejected
---
info: Quot.sound: accepted
---
info: lift of a function that respects nothing: rejected
---
info: Quot.lift with one level: rejected
-/
#guard_msgs in
#eval show MetaM Unit from do
  let env ← getEnv
  let report (label : String) (d : Declaration) : MetaM Unit := do
    logInfo m!"{label}: {match env.addDeclCore 200000000 512 d none with | .ok _ => "accepted" | .error _ => "rejected"}"
  report "quotient package again" .quotDecl
  let nat := Expr.const ``Nat []
  let r := Expr.lam `a nat (.lam `b nat (.const ``True []) .default) .default
  let mk (n : Nat) := mkApp3 (.const ``Quot.mk [1]) nat r (.lit (.natVal n))
  let quot := mkApp2 (.const ``Quot [1]) nat r
  let eq (ty a b : Expr) := mkApp3 (.const ``Eq [1]) ty a b
  let refl (ty a : Expr) := mkApp2 (.const ``Eq.refl [1]) ty a
  let const5 := Expr.lam `x nat (.lit (.natVal 5)) .default
  let resp := Expr.lam `a nat (.lam `b nat (.lam `h (mkApp2 r (.bvar 1) (.bvar 0))
    (refl nat (.lit (.natVal 5))) .default) .default) .default
  let lift := mkAppN (.const ``Quot.lift [1, 1]) #[nat, r, nat, const5, resp, mk 3]
  let thm (n : Name) (t v : Expr) : Declaration := .thmDecl { name := n, levelParams := [], type := t, value := v }
  report "lift on mk" (thm `t1 (eq nat lift (.lit (.natVal 5))) (refl nat (.lit (.natVal 5))))
  report "mk of related elements by rfl" (thm `t2 (eq quot (mk 3) (mk 4)) (refl quot (mk 3)))
  let sound := mkAppN (.const ``Quot.sound [1]) #[nat, r, .lit (.natVal 3), .lit (.natVal 4), .const ``True.intro []]
  report "Quot.sound" (thm `t3 (eq quot (mk 3) (mk 4)) sound)
  let ident := Expr.lam `x nat (.bvar 0) .default
  let resp' := Expr.lam `a nat (.lam `b nat (.lam `h (mkApp2 r (.bvar 1) (.bvar 0))
    (refl nat (.bvar 2)) .default) .default) .default
  report "lift of a function that respects nothing"
    (thm `t4 (eq nat (mkAppN (.const ``Quot.lift [1, 1]) #[nat, r, nat, ident, resp', mk 3]) (.lit (.natVal 3)))
      (refl nat (.lit (.natVal 3))))
  report "Quot.lift with one level"
    (thm `t5 (eq nat (mkAppN (.const ``Quot.lift [1]) #[nat, r, nat, const5, resp, mk 3]) (.lit (.natVal 5)))
      (refl nat (.lit (.natVal 5))))

#print axioms lift_mk
#print axioms lift_sound
#print axioms mk_sound
#print axioms fstQ_mk'
#print axioms pairQ_ne
#print axioms quot_unit
#print axioms mod2_eq
#print axioms rep_five
#print axioms isOne_three
