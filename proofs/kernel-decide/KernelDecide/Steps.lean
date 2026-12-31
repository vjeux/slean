import KernelDecide.Terms
/-!
# The steps, as a function

What `Red` allows at the head of a term, all of it, as a list (`mem_steps`): so that a program can ask Lean's own kernel about each step, for terms and environments made at random
(`tests/decide-runs/Rules.lean`). Whoever changes a rule has to change the list, and is asked about it.

One condition of a rule can be left out: then the program has to find a step that Lean's kernel doesn't take. That's how it's known that it would.
-/
namespace Rules
variable {O : Type}

/-- The conditions of the rules. -/
inductive Cond where
  /-- A step is one of a closed term's, to a closed term. -/
  | closed | closedAfter
  /-- A projection takes a field of its own structure's constructor, and none of a quotient's. -/
  | itsStructure | noQuotient
  /-- What a recursor finds a rule for is a constructor. -/
  | aConstructor
  /-- It isn't `Nat.succ`: what's behind that is computed first, and then it's a number. -/
  | computed
  /-- It isn't of `K`'s kind. -/
  | notK
  /-- It has all its arguments. -/
  | arguments
  /-- The first rule of that name. -/
  | firstRule
  /-- The constructor has as many arguments as the rule says that it has fields, at least. -/
  | fields
  /-- A number has a rule for `Nat.zero` without fields, for `Nat.succ` with one. -/
  | numbersFields
  /-- Of a quotient's constructor all the arguments are there. -/
  | quotientsArguments
  /-- `Nat`'s operations and constructors have no levels. -/
  | noLevels
  /-- For `K`: the recursor is of that kind; it has all its arguments; the proof's type is the recursor's; its first constructor is taken, which is a constructor; the first rule of that
  name, which has no fields. -/
  | isK | kArguments | itsType | firstOfType | kConstructor | kFirstRule | kFields
  /-- The proof's type and the constructor's are one: two arguments that aren't are proofs of a proposition, and of the same one, and no rule looks at their constants; and then the type is of
  a sort by its declaration. -/
  | oneType | proposition | oneProp | still | sort
  /-- `K` by values: only where the kernel has checked all that the question rests on; and what the recursor's own type says of its proof is what the constructor's type says. -/
  | grounded | byValues
  deriving DecidableEq, Repr

def Cond.all : List Cond := [.closed, .closedAfter, .itsStructure, .noQuotient, .quotientsArguments, .aConstructor, .computed, .notK, .arguments, .firstRule, .fields, .numbersFields, .noLevels,
  .isK, .kArguments, .itsType, .firstOfType, .kConstructor, .kFirstRule, .kFields, .oneType, .proposition, .oneProp, .still, .sort, .grounded, .byValues]

theorem spine_apps {f : Tm} : ∀ (as bs : List Tm), (f.apps as).spine bs = f.spine (as ++ bs) := by
  intro as
  induction as generalizing f with
  | nil => intro bs; rfl
  | cons a as ih => intro bs; exact ih (f := .app f a) bs

theorem spine_const {c ls : Nat} (as : List Tm) : ((Tm.const c ls).apps as).spine [] = (.const c ls, as) := by
  rw [spine_apps, List.append_nil]; rfl

theorem spine_is {t f : Tm} {as : List Tm} (h : t.spine [] = (f, as)) : t = f.apps as := by
  have := Tm.spine_eq (t := t) (as := []); rw [h] at this; exact this.symm

/-- The rules of a recursor's that are for `d`: by their places, each with its number of fields. The first one alone. -/
def Recursor.rulesFor (r : Recursor) (w : Option Cond) (d : Nat) : List (Nat × Nat) :=
  if w = some .firstRule ∨ w = some .kFirstRule then (List.range r.rules.length).filterMap fun j => match r.rules[j]? with
    | some (d', nf) => if d' = d then some (j, nf) else none
    | none => none
  else match r.rules.findIdx? (·.1 = d) with
    | some j => match r.rules[j]? with
      | some (_, nf) => [(j, nf)]
      | none => []
    | none => []

theorem rulesFor_iff {r : Recursor} {d j nf : Nat} : (j, nf) ∈ r.rulesFor none d ↔ r.rules.findIdx? (·.1 = d) = some j ∧ r.rules[j]? = some (d, nf) := by
  have named : ∀ {i}, r.rules.findIdx? (·.1 = d) = some i → ∀ {x}, r.rules[i]? = some x → x.1 = d := by
    intro i h x hx
    obtain ⟨l, p, _⟩ := List.findIdx?_eq_some_iff_getElem.1 h
    have : r.rules[i] = x := by rw [List.getElem?_eq_getElem l] at hx; exact Option.some.inj hx
    rw [← this]; exact of_decide_eq_true p
  unfold Recursor.rulesFor
  rw [ite_eq_right (by simp)]
  constructor
  · intro h
    split at h
    · rename_i i hi
      split at h
      · rename_i d' n hn
        have := named hi hn; simp only at this; subst this
        simp only [List.mem_singleton, Prod.mk.injEq] at h; obtain ⟨rfl, rfl⟩ := h
        exact ⟨hi, hn⟩
      · simp at h
    · simp at h
  · intro ⟨h, h'⟩
    rw [h]; simp only [h']; exact List.mem_singleton.2 rfl

variable (w : Option Cond) (E : World O)

/-- Whether as many arguments are there as there have to be for a rule with `nf` fields. -/
def enough (d nf n : Nat) : Bool := nf ≤ n && match E.ctor d with
  | some (s, np, _) => s != E.quotient || n == np + nf
  | none => true

/-- By a recursor's rule for a constructor, or for a number. -/
def recSteps (g p : Tm) : List (String × Tm) := match g.spine [] with
  | (.const c ls, as) => match E.recursor c with
    | some r =>
      if (r.k = false ∨ w = some .notK) ∧ (as.length = r.major ∨ w = some .arguments) then
        match p with
        | .num 0 => match E.zero with
          | some d => (r.rulesFor w d).filterMap fun (j, nf) => match E.side c j ls with
            | some side => if nf = 0 ∨ w = some .numbersFields then some ("ruleZero", side.apps (as.take r.first)) else none
            | none => none
          | none => []
        | .num (m + 1) => match E.succ with
          | some d => (r.rulesFor w d).filterMap fun (j, nf) => match E.side c j ls with
            | some side => if nf = 1 ∨ w = some .numbersFields then some ("ruleSucc", side.apps (as.take r.first ++ [.num m])) else none
            | none => none
          | none => []
        | _ => match p.spine [] with
          | (.const d ls', bs) =>
            if ((E.ctor d).isSome ∨ w = some .aConstructor) ∧ (¬(E.succ = some d ∧ ls' = E.noLevels) ∨ w = some .computed) then
              (r.rulesFor w d).filterMap fun (j, nf) => match E.side c j ls with
                | some side => if enough E d nf bs.length = true ∨ w = some .fields ∨ w = some .quotientsArguments ∧ nf ≤ bs.length then some ("rule", side.apps (as.take r.first ++ bs.drop (bs.length - nf))) else none
                | none => none
            else []
          | _ => []
      else []
    | none => []
  | _ => []

/-- `Nat`'s own functions on numbers. -/
def numberSteps (t : Tm) : List (String × Tm) := match t with
  | .app (.app (.const c ls) (.num a)) (.num b) => if ls = E.noLevels ∨ w = some .noLevels then match E.op c with
      | some o => match E.gives o a b with
        | some (.inl n) => [("op", .num n)]
        | some (.inr x) => [("opBit", .const (E.bool x) E.noLevels)]
        | none => []
      | none => []
    else []
  | .app (.const c ls) (.num n) => if (ls = E.noLevels ∨ w = some .noLevels) ∧ E.succ = some c then [("succ", .num (n + 1))] else []
  | .const c ls => if (ls = E.noLevels ∨ w = some .noLevels) ∧ E.zero = some c then [("zero", .num 0)] else []
  | _ => []

/-- All steps at the head of a term, each with its rule's name. -/
def steps (t : Tm) : List (String × Tm) := numberSteps w E t ++ match t with
  | .app (.lam ty b) a => ("beta", b.inst (Tm.cons a .bvar) 0) :: recSteps w E (.lam ty b) a
  | .app g p => recSteps w E g p
  | .letE _ v b => [("zeta", b.inst (Tm.cons v .bvar) 0)]
  | .data _ x => [("data", x)]
  | .const c ls => match E.value c ls with
    | some v => [("delta", v)]
    | none => []
  | .proj s i x => match x.spine [] with
    | (.const c _, as) => match E.ctor c with
      | some (s', np, _) => if (s' = s ∨ w = some .itsStructure) ∧ (s ≠ E.quotient ∨ w = some .noQuotient) then match as[np + i]? with
          | some a => [("field", a)]
          | none => []
        else []
      | none => []
    | _ => []
  | .str s => match E.text s with
    | some t => [("text", t)]
    | none => []
  | _ => []

/-- A step that isn't one of `K`'s kind is in the list. -/
theorem steps_all {R : Tm → Tm → Prop} {a b : Tm} (h : Red E R a b) (nk : ∀ c ls as p r, a = .app ((Tm.const c ls).apps as) p → E.recursor c = some r → r.k = false) : ∃ s, (s, b) ∈ steps none E a := by
  cases h with
  | @beta t b a _ => exact ⟨"beta", by simp [steps]⟩
  | zeta _ => exact ⟨"zeta", by simp [steps]⟩
  | data => exact ⟨"data", by simp [steps]⟩
  | delta h => exact ⟨"delta", by simp [steps, h]⟩
  | field h nq at_ => exact ⟨"field", by simp [steps, spine_const, h, at_, nq]⟩
  | @rule c ls r j d ls' ty np n' nf side as ps fs h k n is_ whole ns first it s l =>
    refine ⟨"rule", List.mem_append_right _ ?_⟩
    have go : ("rule", side.apps (as.take r.first ++ fs)) ∈ recSteps none E ((Tm.const c ls).apps as) ((Tm.const d ls').apps (ps ++ fs)) := by
      unfold recSteps
      rw [spine_const]
      simp only [h]
      rw [ite_eq_left ⟨.inl k, .inl n⟩]
      have shape : ∀ {m}, (Tm.const d ls').apps (ps ++ fs) ≠ .num m := by
        intro m e
        have := congrArg (fun t => (t.spine []).1) e
        simp [spine_const, Tm.spine] at this
      split
      · rename_i e; exact absurd e shape
      · rename_i e; exact absurd e shape
      · rw [spine_const]
        simp only
        rw [ite_eq_left ⟨.inl (by rw [is_]; rfl), .inl ns⟩]
        refine List.mem_filterMap.2 ⟨(j, nf), rulesFor_iff.2 ⟨first, it⟩, ?_⟩
        simp only [s]
        rw [ite_eq_left (.inl (by
          simp only [enough, is_, List.length_append, l, Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true, bne_iff_ne, ne_eq, beq_iff_eq]
          refine ⟨by omega, ?_⟩
          by_cases q : ty = E.quotient
          · exact .inr (by rw [whole q])
          · exact .inl q))]
        have : (ps ++ fs).drop ((ps ++ fs).length - nf) = fs := by
          rw [List.length_append, l, Nat.add_sub_cancel, List.drop_left']; rfl
        rw [this]
    generalize hg : (Tm.const c ls).apps as = g at go ⊢
    cases g with
    | lam t b => exact List.mem_cons_of_mem _ go
    | _ => exact go
  | op h g => exact ⟨"op", by simp [steps, numberSteps, h, g]⟩
  | opBit h g => exact ⟨"opBit", by simp [steps, numberSteps, h, g]⟩
  | zero h => exact ⟨"zero", by simp [steps, numberSteps, h]⟩
  | succ h => exact ⟨"succ", by simp [steps, numberSteps, h]⟩
  | @ruleZero c ls r j d side as h k n z first it s =>
    refine ⟨"ruleZero", List.mem_append_right _ ?_⟩
    have go : ("ruleZero", side.apps (as.take r.first)) ∈ recSteps none E ((Tm.const c ls).apps as) (.num 0) := by
      unfold recSteps
      rw [spine_const]
      simp only [h]
      rw [ite_eq_left ⟨.inl k, .inl n⟩]
      simp only [z]
      refine List.mem_filterMap.2 ⟨(j, 0), rulesFor_iff.2 ⟨first, it⟩, ?_⟩
      simp [s]
    generalize hg : (Tm.const c ls).apps as = g at go ⊢
    cases g with
    | lam t b => exact List.mem_cons_of_mem _ go
    | _ => exact go
  | @ruleSucc c ls r j d side m as h k n z first it s =>
    refine ⟨"ruleSucc", List.mem_append_right _ ?_⟩
    have go : ("ruleSucc", side.apps (as.take r.first ++ [.num m])) ∈ recSteps none E ((Tm.const c ls).apps as) (.num (m + 1)) := by
      unfold recSteps
      rw [spine_const]
      simp only [h]
      rw [ite_eq_left ⟨.inl k, .inl n⟩]
      simp only [z]
      refine List.mem_filterMap.2 ⟨(j, 1), rulesFor_iff.2 ⟨first, it⟩, ?_⟩
      simp [s]
    generalize hg : (Tm.const c ls).apps as = g at go ⊢
    cases g with
    | lam t b => exact List.mem_cons_of_mem _ go
    | _ => exact go
  | text h => exact ⟨"text", by simp [steps, h]⟩
  | @ruleK c ls r j d us side p t as ps rest own h k => have := nk c ls as p r rfl h; rw [this] at k; cases k
  | @ruleKv c ls r j d us side p b as ps rest own _ h k => have := nk c ls as p r rfl h; rw [this] at k; cases k

#print axioms steps_all

end Rules
