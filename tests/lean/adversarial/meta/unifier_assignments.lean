import Lean
/-!
Adversarial meta test (spec 040 FR92, spec 023 FR1): `isDefEq` with metavariables. Each
`#unify a =?= b` elaborates both sides with `?m`s as fresh natural metavariables (shared by name),
asks the unifier at `reducible` and `default` transparency, with and without the approximations,
and prints the answer, what each metavariable and universe metavariable was assigned, and what stays
postponed. The equations are the patterns a unifier decides by rule: Miller patterns and those that
are not, dependent types, eta for functions and structures, offsets, literals, stuck recursors and
projections, proof irrelevance, unit types, occurs checks, delayed assignments and depth.
-/
open Lean Meta Elab Command Term

/-- `e` with its assigned metavariables replaced, and the others by the name the test gave them (`?a`
is the constant `«?a»`), or `_` for the unifier's own, whose numbers are no part of an answer. -/
def tidy (names : Array (Name × MVarId)) (e : Expr) : MetaM Expr := do
  let e ← instantiateMVars e
  return e.replace fun
    | .mvar m => some (.const (match names.find? (·.2 == m) with | some (n, _) => .mkSimple s!"?{n}" | none => `_) [])
    | .sort l => some (.sort (l.replace fun | .mvar _ => some (.param `_u) | _ => none))
    | .const c us => some (.const c (us.map (·.replace fun | .mvar _ => some (.param `_u) | _ => none)))
    | _ => none

elab "#unify " a:term " =?= " b:term : command => runTermElabM fun _ => do
  -- (for the names drawn before this is compiled: which of two equal programs stock Lean v4.33.1 makes of it
  -- follows from those, spec 001 DEC-9)
  let _drawn : Nat := 0
  let mut lines := #[m!"{a} =?= {b}"]
  for (what, cfg, mode) in [("reducible", (id : Meta.Config → Meta.Config), TransparencyMode.reducible), ("default", id, .default),
      ("approximating", (fun c => { c with foApprox := true, ctxApprox := true, quasiPatternApprox := true, constApprox := true }), .default)] do
    let s ← saveState
    let line ← withoutErrToSorry do
      let ea ← elabTerm a none
      let eb ← elabTerm b (← inferType ea)
      synthesizeSyntheticMVars (postpone := .yes)
      let (ea, eb) := (← instantiateMVars ea, ← instantiateMVars eb)
      let named := (← getMCtx).userNames.toList.toArray.qsort (fun x y => x.1.toString < y.1.toString)
      -- `?a` as written is opaque to the unifier; the test asks about ordinary metavariables.
      for (_, m) in named do m.setKind .natural
      let r ← withConfig cfg <| withTransparency mode <| try return m!"{← isDefEqGuarded ea eb}" catch _ => return m!"exception"
      let mut out := #[]
      for (n, m) in named do
        let v ← tidy named (.mvar m)
        out := out.push (if v.constName?.any (·.toString.contains '?') && !(← m.isAssigned) then m!"?{n} open" else m!"?{n} := {v}")
      return m!"{r}; {MessageData.joinSep out.toList ", "}; left {← tidy named ea}; right {← tidy named eb}"
    lines := lines.push m!"  {what}: {line}"
    s.restore
  logInfo (.joinSep lines.toList "\n")

section
variable (n k : Nat) (f g : Nat → Nat) (h : Nat → Nat → Nat) (xs : List Nat) (p : Nat × Nat) (P Q : Nat → Prop) (α β : Type)
structure Single (α : Type) where val : α
structure Empty' where
class Marked (α : Type) where mark : Nat
instance : Marked Nat := ⟨3⟩
def dbl (n : Nat) := n + n
@[reducible] def rdbl (n : Nat) := n + n
@[irreducible] def idbl (n : Nat) := n + n

/-! Direct assignments, both ways, and occurs checks. -/
#unify (?a : Nat) =?= n
#unify n =?= (?a : Nat)
#unify (?a : Nat) =?= (?b : Nat)
#unify (?a : Nat) =?= ?a + 1
#unify (?a : Nat) =?= (fun _ => ?a) 1
#unify (?a : Nat) =?= f ?a

/-! Applications: injectivity of constructors, not of functions. -/
#unify f ?a =?= f n
#unify f ?a =?= g n
#unify Nat.succ ?a =?= Nat.succ n
#unify [?a, 2] =?= [1, ?b]
#unify (?a :: xs) =?= (n :: ?b)
#unify dbl ?a =?= dbl n
#unify dbl ?a =?= n + n
#unify rdbl ?a =?= n + n
#unify idbl ?a =?= n + n
#unify idbl ?a =?= idbl n

/-! Patterns: arguments that are distinct bound variables, and those that are not. -/
#unify (fun x : Nat => (?m : Nat → Nat) x) =?= (fun x => x + 1)
#unify (fun x y : Nat => (?m : Nat → Nat → Nat) y x) =?= (fun x y => h x y)
#unify (fun x : Nat => (?m : Nat → Nat → Nat) x x) =?= (fun x => h x x)
#unify (fun x y : Nat => (?m : Nat → Nat) x) =?= (fun x y => h x y)
#unify (?m : Nat → Nat) 3 =?= 3 + n
#unify (?m : Nat → Nat) n =?= n + n
#unify (?m : Nat → Nat) ?a =?= f n
#unify (fun x : Nat => (?m : Nat → Nat)) =?= (fun x => f)
#unify (fun x : Nat => ?a) =?= (fun x : Nat => x)
#unify (∀ x, (?m : Nat → Prop) x) =?= (∀ x, P x ∧ Q x)

/-! Offsets, literals and big numbers. -/
#unify ?a + 1 =?= 5
#unify ?a + 1 =?= 0
#unify ?a + 3 =?= n + 5
#unify ?a + 5 =?= n + 3
#unify Nat.succ ?a =?= 18446744073709551616
#unify 2 + ?a =?= 5
#unify ?a + ?b =?= 5
#unify ?a * 2 =?= 6
#unify (OfNat.ofNat ?a : Nat) =?= 7
#unify [1, 2, 3].length =?= ?a + 2

/-! Eta: functions, structures, unit types and proofs. -/
#unify (?m : Nat → Nat) =?= (fun x => f x)
#unify (fun x => f x) =?= (?m : Nat → Nat)
#unify (?a, ?b) =?= p
#unify p =?= (?a, p.2)
#unify (?a : Nat × Nat).1 =?= n
#unify Single.mk ?a =?= (Single.mk n)
#unify (?a : Single Nat).val =?= n
#unify (?a : Unit) =?= ()
#unify (?a : Empty') =?= Empty'.mk
#unify (?h : n = n) =?= rfl

/-! Stuck terms and matches. -/
#unify (match ?a with | 0 => 1 | k + 1 => k) =?= 4
#unify (if ?a = 0 then 1 else 2) =?= 1
#unify (?x : Option Nat).getD 3 =?= 3
#unify (some ?a).getD 3 =?= n
#unify Marked.mark ?t =?= 3
#unify Marked.mark Nat =?= ?a

/-! Types and universes. -/
#unify (?t : Type) =?= Nat
#unify List ?t =?= List (α × β)
#unify (?t → ?t) =?= (Nat → Nat)
#unify (?t → ?u) =?= (∀ x : Nat, Fin x)
#unify (∀ x : ?t, Fin 3) =?= (Nat → Fin 3)
#unify (?t × Nat : Type) =?= (Nat × ?u)
end
