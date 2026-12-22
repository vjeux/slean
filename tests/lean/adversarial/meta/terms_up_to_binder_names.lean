import Lean
/-!
Adversarial meta test (spec 040 FR92, spec 014 FR46): Lean's `isDefEq`, type class resolution and `simp`
keep what they found by the term, and find it again for one that differs only in the names and kinds of its
binders (`Expr.eqv`); then the answer has the binders of the first. Each line asks them of random terms, of
copies under other binder names, and of near copies with one real difference (another variable, literal,
metadata or kind of `let`), several times in one session, and prints the answers with their binders and how
often a `simproc` was called: once for each term not met before.
-/
open Lean Meta

axiom on : (Nat → Nat) → Nat → Nat
axiom all : (Nat → Prop) → Prop
axiom two : Nat → Nat → Nat
axiom on_id (a : Nat) : on (fun x => x) a = a
axiom two_same (a : Nat) : two a a = a
axiom all_true : all (fun _ => True) = True
/-- Its statement holds metadata, which its users meet as a loaded constant's. -/
axiom two_marked (a : Nat) : two (no_index (Nat.succ a)) 3 = Nat.succ a

/-- A class whose instances follow a proposition's structure. -/
class K (p : Prop) where
  size : Nat
instance {a b : Nat} : K (a = b) := ⟨1⟩
instance {p q : Prop} [K p] [K q] : K (p ∧ q) := ⟨K.size p + K.size q⟩
instance {p : Nat → Prop} [∀ n, K (p n)] : K (all p) := ⟨K.size (p 0) + 1⟩
instance {p : Nat → Prop} [∀ n, K (p n)] : K (∀ n, p n) := ⟨K.size (p 0) + 2⟩

structure Gen where
  s : UInt64
abbrev M := StateM Gen
def below (n : Nat) : M Nat := do
  let s : UInt64 := (← get).s
  let s := s ^^^ (s >>> 12)
  let s := s ^^^ (s <<< 25)
  let s := s ^^^ (s >>> 27)
  set ({ s } : Gen)
  return ((s * 0x2545F4914F6CDD1D) >>> 7).toNat % n
def pick {α} [Inhabited α] (l : List α) : M α := return l[(← below l.length)]!

def nat := mkConst ``Nat
def aName : M Name := pick [`x, `y, `z, `x.y, .anonymous, .num `x 1]
def aKind : M BinderInfo := pick [.default, .default, .implicit, .strictImplicit, .instImplicit]
def aMap : M MData := pick [
  .empty, KVMap.empty.insert `noindex (.ofBool true), KVMap.empty.insert `noindex (.ofBool false),
  KVMap.empty.insert `k (.ofNat 3), KVMap.empty.insert `k (.ofNat 4), KVMap.empty.insert `k (.ofString "3"),
  (KVMap.empty.insert `k (.ofNat 3)).insert `l (.ofName `a), KVMap.empty.insert `k (.ofName `a)]

mutual
/-- A number under `n` binders of type `Nat`. -/
partial def num (n d : Nat) : M Expr := do
  if d == 0 || (← below 5) == 0 then
    if n > 0 && (← below 3) != 0 then return .bvar (← below n)
    return ← pick [mkRawNatLit 0, mkRawNatLit 1, mkRawNatLit 2, mkConst ``Nat.zero]
  match ← below 9 with
  | 0 | 1 => return mkApp2 (mkConst ``two) (← num n (d - 1)) (← num n (d - 1))
  | 2 | 3 => return mkApp2 (mkConst ``on) (.lam (← aName) nat (← num (n + 1) (d - 1)) (← aKind)) (← num n (d - 1))
  | 4 => return mkApp (mkConst ``Nat.succ) (← num n (d - 1))
  | 5 => return .app (.lam (← aName) nat (← num (n + 1) (d - 1)) (← aKind)) (← num n (d - 1))
  | 6 => return .letE (← aName) nat (← num n (d - 1)) (← num (n + 1) (d - 1)) ((← below 2) == 0)
  | 7 => return .proj ``Prod (← below 2) (mkApp4 (mkConst ``Prod.mk [0, 0]) nat nat (← num n (d - 1)) (← num n (d - 1)))
  | _ => return .mdata (← aMap) (← num n (d - 1))
/-- A proposition under `n` binders. -/
partial def prop (n d : Nat) : M Expr := do
  if d == 0 then return ← pick [mkConst ``True, mkApp3 (mkConst ``Eq [1]) nat (← num n 1) (← num n 1)]
  match ← below 7 with
  | 0 | 1 => return mkApp2 (mkConst ``And) (← prop n (d - 1)) (← prop n (d - 1))
  | 2 | 3 => return mkApp (mkConst ``all) (.lam (← aName) nat (← prop (n + 1) (d - 1)) (← aKind))
  | 4 => return .forallE (← aName) nat (← prop (n + 1) (d - 1)) (← aKind)
  | 5 => return .mdata (← aMap) (← prop n (d - 1))
  | _ => return mkApp3 (mkConst ``Eq [1]) nat (← num n (d - 1)) (← num n (d - 1))
end

/-- `e` with other names and kinds for its binders. -/
partial def rename : Expr → M Expr
  | .lam _ t b _ => return .lam (← aName) (← rename t) (← rename b) (← aKind)
  | .forallE _ t b _ => return .forallE (← aName) (← rename t) (← rename b) (← aKind)
  | .letE _ t v b k => return .letE (← aName) (← rename t) (← rename v) (← rename b) k
  | .app f a => return .app (← rename f) (← rename a)
  | .mdata m b => return .mdata m (← rename b)
  | .proj s i b => return .proj s i (← rename b)
  | e => return e

/-- `e` with one part changed, at a place met with odds of one in `n`. -/
partial def change (n : Nat) (e : Expr) : StateT Bool M Expr := go 0 e
where
  go (k : Nat) (e : Expr) : StateT Bool M Expr := do
    if ← get then return e
    let here := (← below n) == 0
    match e with
    | .bvar i => if here && k > 1 then set true; return .bvar ((i + 1) % k) else return e
    | .lit (.natVal i) => if here then set true; return mkRawNatLit (i + 1) else return e
    | .lam x t b c => return .lam x (← go k t) (← go (k + 1) b) c
    | .forallE x t b c => return .forallE x (← go k t) (← go (k + 1) b) c
    | .letE x t v b nd =>
      if here then set true; return .letE x t v b !nd else return .letE x (← go k t) (← go k v) (← go (k + 1) b) nd
    | .app f a => return .app (← go k f) (← go k a)
    | .mdata m b => if here then set true; return .mdata (← aMap) b else return .mdata m (← go k b)
    | .proj s i b => if here then set true; return .proj s (1 - i) b else return .proj s i (← go k b)
    | e => return e

/-- `e` with its binders, metadata and kinds of `let`. -/
partial def raw : Expr → String
  | .bvar i => s!"#{i}"
  | .fvar _ => "fvar"
  | .mvar _ => "?"
  | .sort _ => "Sort"
  | .const c _ => c.getString!
  | .lit (.natVal n) => s!"{n}"
  | .lit (.strVal n) => s!"{n}"
  | .app f a => s!"({raw f} {raw a})"
  | .lam x t b c => s!"(λ {x} {kind c}{raw t}, {raw b})"
  | .forallE x t b c => s!"(∀ {x} {kind c}{raw t}, {raw b})"
  | .letE x _ v b k => s!"({if k then "have" else "let"} {x} := {raw v}; {raw b})"
  | .mdata m b => s!"[{m} {raw b}]"
  | .proj _ i b => s!"{raw b}.{i}"
where kind : BinderInfo → String
  | .default => "" | .implicit => "{}" | .strictImplicit => "⦃⦄" | .instImplicit => "[]"

/-- A number for a long text, and the text when it is short. -/
def short (s : String) : String := if s.length ≤ 60 then s else s!"{s.length}/{s.hash}"

def ask (terms : Array Expr) : MetaM String := do
  let mut out : Array String := #[]
  -- `isDefEq`, each pair both ways, in one session.
  let mut answers := ""
  for t in terms do
    for u in terms do
      let r ← try (if ← isDefEq t u then pure "=" else pure "≠") catch _ => pure "!"
      answers := answers ++ r
  out := out.push answers
  -- Instances for them.
  for t in terms do
    let r ← try
        match ← synthInstance? (mkApp (mkConst ``K) t) with
        | some i => do pure (short (raw (← instantiateMVars i)))
        | none => pure "none"
      catch _ => pure "error"
    out := out.push r
  -- `simp` of all of them at once, so that they share a cache, with the calls of a `simproc`.
  let calls ← IO.mkRef (#[] : Array String)
  let count : Simp.Simproc := fun e => do
    if e.isAppOfArity ``on 2 || e.isAppOfArity ``all 1 || e.isAppOfArity ``two 2 then calls.modify (·.push (raw e))
    return .continue
  let mut thms : SimpTheorems := {}
  for c in [``on_id, ``two_same, ``all_true, ``two_marked] do thms ← thms.addConst c
  for memoize in [true, false] do
    let ctx ← Simp.mkContext { memoize, zeta := false, failIfUnchanged := false } (simpTheorems := #[thms]) (congrTheorems := ← getSimpCongrTheorems)
    let methods : Simp.Methods := { pre := fun e => do discard <| count e; Simp.preDefault #[] e, post := Simp.postDefault #[] }
    let goal := terms.foldr (init := mkConst ``True) fun t e => mkApp2 (mkConst ``And) t e
    let r ← try
        let (r, _) ← Simp.main goal ctx {} methods
        pure (short (raw (← instantiateMVars r.expr)))
      catch _ => pure "error"
    let cs ← calls.modifyGet fun cs => (cs, #[])
    out := out.push s!"{r} after {cs.size} calls, {(cs.foldl (init := "") (· ++ ·)).hash}"
  return ", ".intercalate out.toList

def sample (seed : Nat) : Array Expr := Id.run <| StateT.run' (s := { s := (seed.toUInt64 * 0x9E3779B97F4A7C15) ||| 1 }) do
  let t ← prop 0 (2 + seed % 3)
  let (u, _) ← (change (3 + seed % 5) (← rename t)).run false
  return #[t, ← rename t, u, ← rename u, ← rename t]

run_meta do
  for seed in [1:401] do
    IO.println s!"{seed}: {← ask (sample seed)}"
