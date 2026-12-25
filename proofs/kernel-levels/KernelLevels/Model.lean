/-!
The kernel's universe levels, step by step as `engines/slean-kernel/src/level.rs` takes them. Each function has the name of the code's
that it stands for. A level is a tree here, and an id of the store there, which has each level once: that two ids are the same says that
the two trees are. A name is a number here, its place in the order of names that the code has from Lean's kernel (`name_cmp_core`).
-/

namespace KernelLevels

inductive Level where
  | zero
  | succ (l : Level)
  | max (a b : Level)
  | imax (a b : Level)
  | param (n : Nat)
  | mvar (n : Nat)
  deriving DecidableEq, Repr, Inhabited

/-- What the parameters and the metavariables stand for. -/
structure Values where
  param : Nat → Nat
  mvar : Nat → Nat

/-- The universe that a level is. -/
def Level.eval (ρ : Values) : Level → Nat
  | .zero => 0
  | .succ l => l.eval ρ + 1
  | .max a b => Max.max (a.eval ρ) (b.eval ρ)
  | .imax a b => if b.eval ρ = 0 then 0 else Max.max (a.eval ρ) (b.eval ρ)
  | .param n => ρ.param n
  | .mvar n => ρ.mvar n

/-- `to_offset`: the level below the successors, and how many there are (`k` before this one). -/
def toOffset : Level → (k : Nat := 0) → Level × Nat
  | .succ p, k => toOffset p (k + 1)
  | l, k => (l, k)

/-- `is_explicit` -/
def isExplicit (l : Level) : Bool := (toOffset l).1 == .zero

/-- `explicit_depth` -/
def explicitDepth (l : Level) : Nat := (toOffset l).2

/-- `is_not_zero` -/
def isNotZero : Level → Bool
  | .zero | .param _ | .mvar _ => false
  | .succ _ => true
  | .max a b => isNotZero a || isNotZero b
  | .imax _ b => isNotZero b

/-- `normalizes_to_zero` -/
def normalizesToZero : Level → Bool
  | .zero => true
  | .param _ | .mvar _ | .succ _ => false
  | .max a b => normalizesToZero a && normalizesToZero b
  | .imax _ b => normalizesToZero b

/-- `mk_succ_n` -/
def succN (l : Level) : Nat → Level
  | 0 => l
  | k + 1 => succN (.succ l) k

/-- Whether `l` is a `max` of which `x` is a side. -/
def hasSide (l x : Level) : Bool := match l with
  | .max a b => a == x || b == x
  | _ => false

/-- `mk_max_simp` -/
def mkMaxSimp (l1 l2 : Level) : Level :=
  if isExplicit l1 && isExplicit l2 then if explicitDepth l1 ≥ explicitDepth l2 then l1 else l2
  else if l1 == l2 then l1
  else if l1 == .zero then l2
  else if l2 == .zero then l1
  else if hasSide l2 l1 then l2
  else if hasSide l1 l2 then l1
  else
    let p1 := toOffset l1
    let p2 := toOffset l2
    if p1.1 == p2.1 then if p1.2 > p2.2 then l1 else l2
    else .max l1 l2

/-- `mk_imax_simp` -/
def mkIMaxSimp (l1 l2 : Level) : Level :=
  if isNotZero l2 then mkMaxSimp l1 l2
  else if l2 == .zero then l2
  else if l1 == .zero || l1 == .succ .zero then l2
  else if l1 == l2 then l1
  else .imax l1 l2

/-- The number of a node's kind (`LevelKind`). -/
def kind : Level → Nat
  | .zero => 1
  | .succ _ => 2
  | .max .. => 3
  | .imax .. => 4
  | .param _ => 5
  | .mvar _ => 6

theorem sizeOf_toOffset (l : Level) (k : Nat) : sizeOf (toOffset l k).1 ≤ sizeOf l := by
  induction l generalizing k with
  | succ p ih => simp only [toOffset, Level.succ.sizeOf_spec]; have := ih (k + 1); omega
  | _ => simp [toOffset]

/-- `is_norm_lt` -/
def isNormLt (a b : Level) : Bool :=
  if a == b then false
  else if (toOffset a).1 != (toOffset b).1 then
    if kind (toOffset a).1 != kind (toOffset b).1 then kind (toOffset a).1 < kind (toOffset b).1
    else match _h : (toOffset a).1, (toOffset b).1 with
      | .param x, .param y | .mvar x, .mvar y => x < y
      | .max a1 b1, .max a2 b2 | .imax a1 b1, .imax a2 b2 => if a1 != a2 then isNormLt a1 a2 else isNormLt b1 b2
      | _, _ => false
  else (toOffset a).2 < (toOffset b).2
termination_by sizeOf a
decreasing_by all_goals have := sizeOf_toOffset a 0; simp only [_h, Level.max.sizeOf_spec, Level.imax.sizeOf_spec] at this; omega

/-- `push_max_args`: what it adds. -/
def maxArgs : Level → List Level
  | .max a b => maxArgs a ++ maxArgs b
  | l => [l]

/-- `mk_max_list` (which is never asked for an empty one) -/
def mkMaxList : List Level → Level
  | [] => .zero
  | [x] => x
  | x :: xs => mkMaxSimp x (mkMaxList xs)

/-- `args.sort_by(…)`: `sorted_unique` says that there's only one way to put them in order. -/
def sorted (args : List Level) : List Level := args.mergeSort fun x y => !isNormLt y x

/-- `normalize`'s first loops: `x`, explicit, is the argument at `i`, and the list what comes after it. What's left are the arguments from
the `i` that the loops end at. -/
def fromExplicit (x : Level) : List Level → List Level
  | [] => [x]
  | y :: ys =>
    if isExplicit y then fromExplicit y ys
    else if (y :: ys).any fun a => (toOffset a).2 ≥ (toOffset x).2 then y :: ys
    else x :: y :: ys

/-- The arguments from `i` on, where the loop over them begins. -/
def fromFirst : List Level → List Level
  | [] => []
  | x :: xs => if isExplicit x then fromExplicit x xs else x :: xs

/-- `normalize`'s last loop: `x` is the argument that `rargs` ends with, and the list what comes after it. What's added from `x` on. -/
def mergedFrom (x : Level) : List Level → List Level
  | [] => [x]
  | y :: ys =>
    if (toOffset x).1 == (toOffset y).1 then
      if (toOffset x).2 < (toOffset y).2 then mergedFrom y ys else mergedFrom x ys
    else x :: mergedFrom y ys

def merged : List Level → List Level
  | [] => []
  | x :: xs => mergedFrom x xs

theorem sizeOf_maxArgs {l x : Level} (h : x ∈ maxArgs l) : sizeOf x ≤ sizeOf l := by
  induction l with
  | max a b iha ihb =>
    simp only [maxArgs, List.mem_append] at h
    simp only [Level.max.sizeOf_spec]
    rcases h with h | h
    · have := iha h; omega
    · have := ihb h; omega
  | _ => simp_all [maxArgs]

theorem sizeOf_maxArgs_max {a b x : Level} (h : x ∈ maxArgs (.max a b)) : sizeOf x < sizeOf (Level.max a b) := by
  simp only [maxArgs, List.mem_append] at h
  simp only [Level.max.sizeOf_spec]
  rcases h with h | h <;> have := sizeOf_maxArgs h <;> omega

/-- `normalize` -/
def normalize (l : Level) : Level :=
  match _h : (toOffset l).1 with
  | .succ _ | .zero | .param _ | .mvar _ => l
  | .imax a b => succN (mkIMaxSimp (normalize a) (normalize b)) (toOffset l).2
  | .max a b =>
    let args := (maxArgs (.max a b)).attach.flatMap fun x => maxArgs (normalize x.1)
    mkMaxList ((merged (fromFirst (sorted args))).map (succN · (toOffset l).2))
termination_by sizeOf l
decreasing_by
  · have := sizeOf_toOffset l 0; simp only [_h, Level.imax.sizeOf_spec] at this; omega
  · have := sizeOf_toOffset l 0; simp only [_h, Level.imax.sizeOf_spec] at this; omega
  · have := sizeOf_toOffset l 0; have := sizeOf_maxArgs_max x.2; simp only [_h] at *; omega

/-- `level_equiv` -/
def levelEquiv (a b : Level) : Bool := a == b || normalize a == normalize b

/-- A level's flag: it has a parameter. -/
def hasParam : Level → Bool
  | .zero | .mvar _ => false
  | .param _ => true
  | .succ a => hasParam a
  | .max a b | .imax a b => hasParam a || hasParam b

/-- `undef_param` -/
def undefParam (ps : List Nat) (l : Level) : Option Nat :=
  if !hasParam l then none
  else match l with
    | .param p => if ps.contains p then none else some p
    | .succ a => undefParam ps a
    | .max a b | .imax a b => (undefParam ps a).orElse fun _ => undefParam ps b
    | .zero | .mvar _ => none

/-- `mk_level_max_prime`'s `subsumes` -/
def subsumes (u v : Level) : Bool := (isExplicit v && (toOffset u).2 ≥ (toOffset v).2) || hasSide u v

/-- `mk_level_max_prime` -/
def mkLevelMax' (u v : Level) : Level :=
  if u == v then u
  else if u == .zero then v
  else if v == .zero || subsumes u v then u
  else if subsumes v u then v
  else if (toOffset u).1 == (toOffset v).1 then if (toOffset u).2 ≥ (toOffset v).2 then u else v
  else .max u v

/-- `mk_level_imax_prime` -/
def mkLevelIMax' (u v : Level) : Level :=
  if isNotZero v then mkLevelMax' u v
  else if v == .zero || u == .zero then v
  else if u == v then u
  else .imax u v

/-- `names_one_of` -/
def namesOneOf (ps : List Nat) (l : Level) : Bool :=
  hasParam l && match l with
    | .param p => ps.contains p
    | .succ a => namesOneOf ps a
    | .max a b | .imax a b => namesOneOf ps a || namesOneOf ps b
    | .zero | .mvar _ => false

/-- `instantiate_level` -/
def instantiateLevel (ps : List Nat) (ls : List Level) (ofMeta : Bool) (l : Level) : Level :=
  if !hasParam l then l
  else match l with
    | .param p => match ps.findIdx? (· == p) with
      | some i => ls[i]?.getD l
      | none => l
    | .succ a =>
      let a2 := instantiateLevel ps ls ofMeta a
      if a2 == a then l else .succ a2
    | .max a b =>
      let a2 := instantiateLevel ps ls ofMeta a
      let b2 := instantiateLevel ps ls ofMeta b
      if ofMeta then mkLevelMax' a2 b2
      else if a2 == a && b2 == b && !namesOneOf ps l then l
      else mkMaxSimp a2 b2
    | .imax a b =>
      let a2 := instantiateLevel ps ls ofMeta a
      let b2 := instantiateLevel ps ls ofMeta b
      if ofMeta then mkLevelIMax' a2 b2
      else if a2 == a && b2 == b && !namesOneOf ps l then l
      else mkIMaxSimp a2 b2
    | .zero | .mvar _ => l

end KernelLevels
