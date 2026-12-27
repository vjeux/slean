import Lean
/-!
spec 027 FR74: the type of a matcher's value is worked out once for all levels that are new metavariables, but where the inference has to reduce
something. `Meta` has what a closed term reduces to, and a function's arguments, by the levels in them, so at other new ones it takes the names
again. These matchers, which no `match` makes, have such a value: `sel`'s type is no `∀` until `Sel.{?u} .zero` is reduced (a closed term); `cast_`'s
isn't until the type of its proof is compared with that of `rfl`, which asks for the arguments of `Eq.{?u + 1}`. What's printed is how many names a
question takes, for each number of levels that were known before it.
-/
open Lean Meta
universe w

inductive Which where | zero | other

/-- Names are taken when it's unfolded: two alternatives. -/
@[reducible] def Sel (a : Which) : Type (w + 1) :=
  match a with
  | .zero => (P : Type w) → (Unit → P) → ULift.{w + 1} P
  | .other => PUnit

@[reducible] def Cast (x : Nat) (h : ULift.up.{w} (x + 0) = ULift.up x) : Type (w + 1) :=
  Eq.rec (motive := fun _ _ => Type (w + 1)) ((P : Type w) → (Unit → P) → ULift.{w + 1} P) h

axiom sel : Sel.{w} .zero
axiom same (x : Nat) : ULift.up.{w} (x + 0) = ULift.up x
axiom cast_ (x : Nat) (h : ULift.up.{w} (x + 0) = ULift.up x) : Cast.{w} x h

/-- As Lean makes them: `casesOn` first, and its type is a `∀`. -/
noncomputable def match_1 (motive : Nat → Type w) (x : Nat) (h_1 : Unit → motive 0) (h_2 : (n : Nat) → motive n) : motive x :=
  Nat.casesOn (motive := motive) x (h_1 ()) (fun n => ((sel.{w} : (P : Type w) → (Unit → P) → ULift.{w + 1} P) (motive (n + 1)) fun _ => h_2 (n + 1)).down)
noncomputable def match_2 (motive : Nat → Type w) (x : Nat) (_h_1 : Unit → motive 0) (h_2 : (n : Nat) → motive n) : motive x :=
  ((sel.{w} : (P : Type w) → (Unit → P) → ULift.{w + 1} P) (motive x) fun _ => h_2 x).down
noncomputable def match_3 (motive : Nat → Type w) (x : Nat) (_h_1 : Unit → motive 0) (h_2 : (n : Nat) → motive n) : ULift.{w + 1} (motive x) :=
  (sel.{w} : (P : Type w) → (Unit → P) → ULift.{w + 1} P) (motive x) fun _ => h_2 x
noncomputable def match_4 (motive : Nat → Type w) (x : Nat) (_h_1 : Unit → motive 0) (h_2 : (n : Nat) → motive n) : ULift.{w + 1} (motive x) :=
  (cast_.{w} x (same x) : (P : Type w) → (Unit → P) → ULift.{w + 1} P) (motive x) fun _ => h_2 x

run_elab
  for n in [``match_1, ``match_2, ``match_3, ``match_4] do
    let alts : Array Match.AltParamInfo := #[{ numFields := 0, numOverlaps := 0, hasUnitThunk := true }, { numFields := 1, numOverlaps := 0, hasUnitThunk := false }]
    Match.addMatcherInfo n { numParams := 0, numDiscrs := 1, altInfos := alts, uElimPos? := some 0, discrInfos := #[{}], overlaps := {} }

def names (x : MetaM α) : MetaM (α × Nat) := do
  let g ← getNGen
  let r ← x
  return (r, (← getNGen).idx - g.idx)

def at_ (n : Name) (us : List Level) (x : Expr) : Expr :=
  let motive := mkLambda `n .default (mkConst ``Nat) (mkConst ``Nat)
  mkAppN (mkConst n us) #[motive, x, mkLambda `u .default (mkConst ``Unit) (mkNatLit 7), mkLambda `n .default (mkConst ``Nat) (mkNatLit 8)]

def said (r : ReduceMatcherResult) : String :=
  match r with
  | .reduced _ => "reduced" | .stuck _ => "stuck" | .notMatcher => "no matcher" | .partialApp => "partial"

/-- What the inferences for the levels numbered `known` leave in `Meta`'s caches is there before the question. -/
def ask (n : Name) (known : List Nat) (order : List (Nat × Nat)) : MetaM MessageData := do
  let us ← (List.range 4).mapM fun _ => mkFreshLevelMVars 1
  for i in known do
    discard <| withInferTypeConfig <| whnf (mkApp (mkConst ``Sel us[i]!) (mkConst ``Which.zero))
    discard <| withInferTypeConfig <| getFunInfoNArgs (mkConst ``Eq (us[i]!.map .succ)) 3
  let es := us.map fun us => at_ n us (mkNatLit 3)
  let list (l : List Expr) : MetaM Expr := mkListLit (mkConst ``Nat) l
  let (r, k) ← names (isDefEq (← list (order.map fun p => es[p.1]!)) (← list (order.map fun p => es[p.2]!)))
  let mut m := m!"known {known}, {order}: {r}, {k} names; then"
  for e in es do
    let (r, k) ← names (reduceMatcher? e)
    let (_, k') ← names (whnf e)
    m := m ++ m!" {said r} {k}/{k'}"
  return m

run_elab
  for n in [``match_1, ``match_2, ``match_3, ``match_4] do
    for known in [[], [0], [1], [0, 1], [2], [0, 1, 2, 3]] do
      let mut m := m!"{n}"
      for order in [[(0, 1)], [(0, 1), (1, 2)], [(0, 1), (2, 3)], [(3, 2), (1, 0), (0, 2)], [(1, 1), (0, 1), (2, 1), (3, 1)]] do
        m := m ++ m!"\n  {← ask n known order}"
      logInfo m
