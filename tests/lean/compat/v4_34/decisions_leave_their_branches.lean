/-!
spec 023 FR127 (v4.33, v4.34): up to v4.34 `pullInstances` takes a decision, an instance of `Decidable`, out of the branch that uses it, like
any other instance (Lean/Compiler/LCNF/PullLetDecls.lean); from v4.35 on it stays where it is. slean asks of each other instance whether it
may be computed before its test, and asked it of decisions as well, so that these stayed in their branches in each derived `DecidableEq`: right
code, but not Lean's. Here are the kinds of functions that give one: a local function, one that calls itself, on a part of its argument or with
its arguments the other way round, one of a `mutual` block, and one that's an argument. Byte-identical against stock v4.33.1 and v4.34.1, and against stock v4.35.0
and v4.36.0.
-/

set_option trace.Compiler.pullInstances true

inductive Kind where
  | one
  | two (n : Nat)
  deriving DecidableEq

def eqLists {α : Type} [DecidableEq α] : (a b : List α) → Decidable (a = b)
  | [], [] => isTrue rfl
  | _ :: _, [] => isFalse (by intro h; cases h)
  | [], _ :: _ => isFalse (by intro h; cases h)
  | a :: as, b :: bs =>
    match decEq a b with
    | isTrue hab =>
      match eqLists as bs with
      | isTrue h => isTrue (by rw [hab, h])
      | isFalse h => isFalse (by intro k; exact h (List.cons.inj k).2)
    | isFalse hab => isFalse (by intro k; exact hab (List.cons.inj k).1)

/-- Whether `a` and `b` have the same parity. -/
def Same (a b : Nat) : Prop := a % 2 = b % 2

def same : (a b : List Nat) → Decidable (Same a.length b.length)
  | [], [] => isTrue rfl
  | _ :: as, [] =>
    match same [] as with
    | isTrue h => isFalse (by simp only [Same, List.length_cons, List.length_nil] at *; omega)
    | isFalse h => isTrue (by simp only [Same, List.length_cons, List.length_nil] at *; omega)
  | [], _ :: bs =>
    match same bs [] with
    | isTrue h => isFalse (by simp only [Same, List.length_cons, List.length_nil] at *; omega)
    | isFalse h => isTrue (by simp only [Same, List.length_cons, List.length_nil] at *; omega)
  | _ :: as, _ :: bs =>
    match same as bs with
    | isTrue h => isTrue (by simp only [Same, List.length_cons] at *; omega)
    | isFalse h => isFalse (by simp only [Same, List.length_cons] at *; omega)
termination_by a b => a.length + b.length

mutual
def even : (n : Nat) → Decidable (n % 2 = 0)
  | 0 => isTrue rfl
  | n + 1 =>
    match odd n with
    | isTrue h => isTrue (by omega)
    | isFalse h => isFalse (by omega)
def odd : (n : Nat) → Decidable (n % 2 = 1)
  | 0 => isFalse (by omega)
  | n + 1 =>
    match even n with
    | isTrue h => isTrue (by omega)
    | isFalse h => isFalse (by omega)
end

def first {p : Nat → Prop} (d : (n : Nat) → Decidable (p n)) : (l : List Nat) → Decidable (∃ n, l.head? = some n ∧ p n)
  | [] => isFalse (by intro ⟨_, h, _⟩; cases h)
  | n :: _ =>
    match d n with
    | isTrue h => isTrue ⟨n, rfl, h⟩
    | isFalse h => isFalse (by intro ⟨m, k, h'⟩; cases k; exact h h')

#eval (decide (Kind.two 1 = Kind.two 1), decide (Kind.two 1 = Kind.two 2), decide (Kind.one = Kind.two 2))
#eval (@decide _ (eqLists [1, 2] [1, 2]), @decide _ (same [1, 2] [1]), @decide _ (same [1, 2] [1, 5, 6, 7]))
#eval (@decide _ (even 7), @decide _ (odd 7), @decide _ (first even [7]), @decide _ (first even [8, 1]))
