import KernelDecide.Slots
/-!
# What the maker decides by

Nothing here has to be right: it says which rule the checker tries, and each rule is asked for all that it needs. It's written as `make.rs` and `kind.rs` have it, so that the checker comes
to the same code.

| here | in the code | as read |
|---|---|---|
| `Book.arity` | `engines/slean-kernel/src/rules/make.rs` `Machine::arity` | `8db852cc` |
| `Table.underFuns` | `engines/slean-kernel/src/rules/make.rs` `Machine::under_funs` | `0fcddd22` |
| `Book.isProp` | `engines/slean-kernel/src/rules/make.rs` `Machine::is_prop` | `8fdf7ce2` |
| `Book.isNoStructure` | `engines/slean-kernel/src/rules/make.rs` `Machine::is_no_structure` | `dccd143b` |
| `Book.idle` | `engines/slean-kernel/src/rules/make.rs` `Machine::idle` | `06abffb7` |
| `Book.isNumbers` | `engines/slean-kernel/src/rules/make.rs` `Machine::is_a_numbers` | `766c101e` |
| `Book.isAProposition` | `engines/slean-kernel/src/rules/kind.rs` `Machine::says_prop` | `ce0eb9a4` |
| `Book.isProved` | `engines/slean-kernel/src/rules/kind.rs` `Machine::is_proved` | `2a16883c` |
| `Book.hasAProof` | `engines/slean-kernel/src/rules/kind.rs` `Machine::has_a_proof` | `251e372b` |
| `Book.oneHasAProof` | `engines/slean-kernel/src/rules/kind.rs` `Machine::one_has_a_proof` | `7cda6a08` |
| `Book.needsAProof` | `engines/slean-kernel/src/rules/kind.rs` `Machine::needs_a_proof` | `009d25b7` |
| `Table.under1` | `engines/slean-kernel/src/rules/kind.rs` `Machine::under` | `21083730` |
-/
namespace Rules
variable {O : Type}

def Book.isNumbers (B : Book O) (c ls : Nat) : Bool := (B.E.zero = some c || B.E.succ = some c) && ls = B.E.noLevels
theorem Book.numbers_ok {B : Book O} {c ls : Nat} (h : (!B.isNumbers c ls) = true) : ¬B.E.Succ c ls := by
  intro ⟨h1, h2⟩
  simp [Book.isNumbers, h1, h2] at h

def Book.hasOp (B : Book O) (c : Nat) : Bool := (B.E.op c).isSome

/-- How many `fun`s a term begins with, and what's under them (`under_funs`). -/
def Table.underFuns (t : Table) : Nat → Nat → Nat × Nat
  | n + 1, e => match t.view e with
    | .lam _ b => let (k, b) := t.underFuns n b; (k + 1, b)
    | .data _ b => t.underFuns n b
    | _ => (0, e)
  | 0, e => (0, e)

theorem Table.under_ok (t : Table) : ∀ (n e : Nat), Under (t.underFuns n e).1 (t.tm e) (t.tm (t.underFuns n e).2)
  | 0, _ => .none
  | n + 1, e => by
    simp only [Table.underFuns]
    split
    · rename_i h; rw [view_tm h]; exact .lam (t.under_ok n _)
    · rename_i h; rw [view_tm h]; exact .data (t.under_ok n _)
    · exact .none

/-- What's under a type's binders, and how many there are; with metadata looked through or not. -/
def Table.underPis (t : Table) (data : Bool) : Nat → Nat → Nat × Nat
  | n + 1, e => match t.view e with
    | .pi _ b => let (k, b) := t.underPis data n b; (k + 1, b)
    | .data _ b => if data then t.underPis data n b else (0, e)
    | _ => (0, e)
  | 0, e => (0, e)

/-- What the first binder of `e` stands before (`under`). -/
def Table.under1 (t : Table) : Nat → Nat → Option Nat
  | n + 1, e => match t.view e with
    | .pi _ b => some b
    | .data _ b => t.under1 n b
    | _ => none
  | 0, _ => none

def Book.isLevel0 (B : Book O) (e : Nat) : Bool := match B.t.view e with
  | .sort l => B.is0 l
  | _ => false

/-- Whether the inductive type `c` is a proposition whatever its levels are (`is_prop`). -/
def Book.isProp (B : Book O) (c : Nat) : Bool := match B.info c with
  | some i => B.isLevel0 (B.t.underPis false (i.type + 1) i.type).2
  | none => false

/-- Whether the kernel answers wherever somebody takes a field of this type (`is_no_structure`). -/
def Book.isNoStructure (B : Book O) (c : Nat) : Bool := c = B.E.quotient || B.isProp c

/-- Whether `c` with so many arguments is a proposition by its declared type (`is_a_proposition`). -/
def Book.isAProposition (B : Book O) (c args : Nat) : Bool := match B.info c with
  | none => false
  | some i =>
    let rec go : Nat → Nat → Bool
      | 0, e => B.isLevel0 e
      | n + 1, e => match B.t.under1 (e + 1) e with
        | some b => go n b
        | none => false
    go args i.type

/-- Whether the type `e`, with whatever it takes, is a proposition by its name (`is_proved`). -/
def Book.isProved (B : Book O) (e : Nat) : Bool :=
  let b := (B.t.underPis true (e + 1) e).2
  match B.t.view (B.t.spine (b + 1) b []).1 with
  | .const c _ => B.isAProposition c (B.t.spine (b + 1) b []).2.length
  | _ => false

inductive Idle_ where
  | type
  | proof
  deriving DecidableEq, Repr

/-- Whether `e` is a type or a proof by its head (`idle`). -/
def Book.idle (B : Book O) (e : Nat) : Option Idle_ := match B.t.view (B.t.spine (e + 1) e []).1 with
  | .sort _ | .pi .. => some .type
  | .const c _ => match B.info c with
    | some { kind := .induct _, .. } | some { kind := .quot, .. } => some .type
    | some { kind := .thm, .. } => some .proof
    | some { kind := .axiom_, type } => if B.isProved type then some .proof else none
    | some { kind := .ctor i .., .. } => if B.isProp i then some .proof else none
    | _ => none
  | _ => none

/-- How many arguments `c` needs to do something (`arity`). -/
def Book.arity (B : Book O) (c : Nat) : Option Nat := if B.hasOp c then some 2 else match B.info c with
  | some { kind := .defn v _, .. } => some (B.t.underFuns (v + 1) v).1
  | some { kind := .recursor r _, .. } => some (r.major + 1)
  | some { kind := .ctor _ _ p f, .. } => some (p + f)
  | _ => none

/-- Metadata around a term. -/
def Table.bare (t : Table) : Nat → Nat → Nat
  | n + 1, e => match t.view e with
    | .data _ b => t.bare n b
    | _ => e
  | 0, e => e

/-- Whether `e` is a proof, or a `fun` that takes one (`has_a_proof`). -/
def Book.hasAProof (B : Book O) (e : Nat) : Bool :=
  let e := B.t.bare (e + 1) e
  match B.t.view e with
  | .lam t _ => B.isProved t
  | _ => B.idle e = some .proof

/-- Whether one of these slots is that (`one_has_a_proof`). -/
def Book.oneHasAProof (B : Book O) (S : Knows_) (args : List Nat) : Bool := args.any fun s => match S.vals[s]? with
  | some (.term e _) => B.hasAProof e
  | _ => false

/-- Whether an application needs a proof in sight (`needs_a_proof`). -/
def Book.needsAProof (B : Book O) (named : List Nat) (S : Knows_) : Eye → Bool
  | .slot _ => false
  | .term e env => match B.t.view (B.t.spine (e + 1) e []).1 with
    | .const c _ => match B.info c with
      | some { kind := .recursor r _, .. } => r.k
      | some { kind := .defn _ false, .. } => (B.t.spine (e + 1) e []).2.any fun a => match B.t.view a with
        | .bvar i => match slotOf named env i with
          | some s => B.oneHasAProof S [s]
          | none => false
        | _ => B.hasAProof a
      | _ => false
    | _ => false

/-- What the maker leaves out where it asks whether a term is a constructor: numbers', and proofs. -/
def Book.skip (B : Book O) (c ls : Nat) : Bool := B.isNumbers c ls || match B.info c with
  | some { kind := .ctor i .., .. } => B.isProp i
  | _ => false

theorem Book.skip_ok {B : Book O} {c ls : Nat} (h : B.skip c ls = false) : ¬B.E.Succ c ls := by
  intro ⟨h1, h2⟩
  simp [Book.skip, Book.isNumbers, h1, h2] at h

/-- The variables that a term names, from inside out (`World::variables`). -/
def Table.variables (t : Table) (e : Nat) : List Nat := if t.mask e = 0 then [] else (List.range ((t.mask e).log2 + 1)).filter fun i => (t.mask e).testBit i

theorem Table.variables_ok {t : Table} (g : t.good = true) (e : Nat) : (t.tm e).NamesOf (t.variables e) 0 := by
  refine Tm.names_of_loose fun v hv => .inr ?_
  have b := Table.loose g e v hv
  have ne : t.mask e ≠ 0 := by intro h; rw [h] at b; simp at b
  have lt : v < (t.mask e).log2 + 1 := Nat.lt_succ_of_le ((Nat.le_log2 ne).2 (Nat.ge_two_pow_of_testBit b))
  simp only [Table.variables, ne, ite_false, List.mem_filter, List.mem_range, Nat.sub_zero]
  exact ⟨lt, b⟩

/-- The slots of these variables (`Under::of_vars`). -/
def slotsAt (named env : List Nat) : List Nat → Option (List Nat)
  | [] => some []
  | i :: is => match slotOf named env i, slotsAt named env is with
    | some s, some ss => some (s :: ss)
    | _, _ => none

theorem slotsAt_ok {named env : List Nat} : ∀ {is ss : List Nat}, slotsAt named env is = some ss → All (fun i s => slotOf named env i = some s) is ss
  | [], ss, h => by cases h; exact .nil
  | i :: is, ss, h => by
    simp only [slotsAt] at h
    split at h
    · rename_i s ss' h1 h2; cases h; exact .cons h1 (slotsAt_ok h2)
    · cases h

end Rules
