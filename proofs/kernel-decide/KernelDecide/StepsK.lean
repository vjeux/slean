import KernelDecide.Steps
import KernelDecide.Checks
/-!
# The steps of `K`'s kind, as a function

What `Red.ruleK` allows. Its condition is that two types are equal by any steps, and that can't be listed. What's listed: the types that a proof's declared type comes to by the kernel's own
order of steps (`"K"`, which is all that the machine takes), and by up to two more steps anywhere in them (`"K by steps"`).
-/
namespace Rules
variable {O : Type} (w : Option Cond) (E : World O)

def Tm.bare : Tm → Tm
  | .data _ x => x.bare
  | t => t

/-- The type by what's declared (`Ty`). -/
def tyOf : Tm → Option Tm
  | .const c ls => match E.type c ls with
    | some t => if t.isBelow 0 then some t else none
    | none => none
  | .app f a => match tyOf f with
    | some t => match t.bare with
      | .pi _ b => if a.isBelow 0 then some (b.inst (Tm.cons a .bvar) 0) else none
      | _ => none
    | none => none
  | .data _ x => tyOf x
  | _ => none

theorem Ty.bare {E : World O} {e : Tm} : ∀ {t : Tm}, Ty E e t → Ty E e t.bare := by
  intro t
  induction t with
  | data m x ih => exact fun h => ih (.data h)
  | _ => exact id

theorem tyOf_ok {E : World O} : ∀ {e t : Tm}, tyOf E e = some t → Ty E e t := by
  intro e
  induction e with
  | const c ls =>
    intro t h; simp only [tyOf] at h
    split at h
    · split at h
      · rename_i h1 h2; cases h; exact .const h1 (Tm.isBelow_ok h2)
      · cases h
    · cases h
  | app f a ih _ =>
    intro t h; simp only [tyOf] at h
    split at h
    · rename_i t' h1
      split at h
      · rename_i t1 b h2
        split at h
        · rename_i h3; cases h; exact .app (h2 ▸ (ih h1).bare) (Tm.isBelow_ok h3)
        · cases h
      · cases h
    · cases h
  | data m x ih => intro t h; exact .mdata (ih h)
  | _ => intro t h; cases h

/-- The next step in the kernel's own order: at the head, or where the head waits for its last argument or for a structure. -/
def next : Tm → Option Tm
  | .app f a => match (steps none E (.app f a)).head? with
    | some (_, u) => some u
    | none => match f.spine [] with
      | (.const c _, as) => match E.recursor c with
        | some r => if as.length = r.major then (next a).map (.app f ·) else (next f).map (.app · a)
        | none => (next f).map (.app · a)
      | _ => (next f).map (.app · a)
  | .proj s i x => match (steps none E (.proj s i x)).head? with
    | some (_, u) => some u
    | none => (next x).map (.proj s i ·)
  | t => ((steps none E t).head?).map (·.2)

/-- The terms that `t` comes to in that order until one begins with an inductive type (one with a first constructor), or no more. -/
def reaches : Nat → Tm → List Tm
  | 0, t => [t]
  | n + 1, t => match t.spine [] with
    | (.const c _, _) => if (E.firstCtor c).isSome then [t] else match next E t with
      | some u => t :: reaches n u
      | none => [t]
    | _ => match next E t with
      | some u => t :: reaches n u
      | none => [t]

/-- Two arguments that are one, or two proofs by their declarations. -/
def alike1 (a b : Tm) : Bool := a == b || match a.spine [], b.spine [] with
  | (.const c _, _), (.const c' _, _) =>
    let still (c : Nat) := (E.recursor c).isNone && !E.quot c && c != E.bool true
    ((still c && still c') || w == some .still) && match tyOf E a, tyOf E b with
      | some t, some u => ((match tyOf E t with
          | some (.sort l) => E.isZero l
          | _ => false) || w == some .proposition) && ((reaches E 12 t).any (· == u) || w == some .oneProp)
      | _, _ => false
  | _, _ => false

/-- What the recursor `c` gives for a proof of the type `t`. `ctorsOf`: all constructors of a type, for the test without the condition that it's the first one. -/
def byType (ctorsOf : Nat → List Nat) (r : Recursor) (c ls : Nat) (as : List Tm) (t : Tm) : List Tm := match t.spine [] with
  | (.const i us, its) => if (i = r.of ∨ w = some .itsType) ∧ r.params ≤ its.length then
      (if w = some .firstOfType then ctorsOf i else (E.firstCtor i).toList).flatMap fun d =>
      if (E.ctor d).isSome ∨ w = some .kConstructor then match tyOf E ((Tm.const d us).apps (its.take r.params)) with
          | some u => match u.spine [] with
            | (.const i' us', own) =>
              let sort := its == own || w == some .sort || match tyOf E t with
                | some (.sort _) => true
                | _ => false
              if (i' = i ∧ us' = us ∧ its.length = own.length ∧ sort = true ∧ (its.zip own).all fun (a, b) => alike1 w E a b) ∨ w = some .oneType then
                (r.rulesFor w d).filterMap fun (j, nf) => match E.side c j ls with
                  | some side => if nf = 0 ∨ w = some .kFields then some (side.apps (as.take r.first)) else none
                  | none => none
              else []
            | _ => []
          | none => []
        else []
    else []
  | _ => []

/-- `more`: the steps anywhere in a term. -/
def kSteps (ctorsOf : Nat → List Nat) (more : Tm → List Tm) (g p : Tm) : List (String × Tm) := match g.spine [] with
  | (.const c ls, as) => match E.recursor c with
    | some r => if (r.k = true ∨ w = some .isK) ∧ (as.length = r.major ∨ w = some .kArguments) then match tyOf E p with
        | some t =>
          let own := reaches E 40 t
          let first := own.flatMap fun t => (byType w E ctorsOf r c ls as t).map ("K", ·)
          if !first.isEmpty then first else
          let l := (own.getLast?).toList
          let m1 := (l.flatMap more).take 24
          let m2 := (m1.flatMap more).take 60
          ((m1 ++ m2).flatMap fun t => (byType w E ctorsOf r c ls as t).map ("Ksteps", ·)).take 1
        | none => []
      else []
    | none => []
  | _ => []

#print axioms tyOf_ok
end Rules
