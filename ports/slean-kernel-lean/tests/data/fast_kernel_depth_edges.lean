import Lean
open Lean

/-! Where Lean's kernel raises `deep recursion` while it reduces, compares and infers: past `maxRecDepth × 16` calls inside one another. For each way
to get them there, the largest size that it accepts at two limits. -/

def nat := mkConst ``Nat
def zero := mkConst ``Nat.zero
def natLit (n : Nat) := mkRawNatLit n
def succ (e : Expr) := mkApp (mkConst ``Nat.succ) e
def one1 := succ zero

def iter (n : Nat) (f : Nat → Expr → Expr) (e : Expr) : Expr := Id.run do
  let mut e := e
  for i in [0:n] do e := f i e
  return e

def arrow (a b : Expr) := Expr.forallE `x a b .default
def lam (n : Name) (t b : Expr) := Expr.lam n t b .default
def pi (n : Name) (t b : Expr) := Expr.forallE n t b .default
def eqNat (a b : Expr) := mkApp3 (mkConst ``Eq [1]) nat a b
def reflNat (a : Expr) := mkApp2 (mkConst ``Eq.refl [1]) nat a
/-- `Nat.rec (motive := fun _ => Nat) z s n` -/
def recNat (z s n : Expr) := mkApp4 (mkConst ``Nat.rec [1]) (lam `x nat nat) z s n
def idNat (n : Nat) : Nat := n
def viaId (e : Expr) := mkApp (mkConst ``idNat) e

axiom F : Nat → Nat
axiom G : Nat → Nat → Nat
axiom P : Nat → Prop
axiom Q : (Nat → Nat) → Nat
axiom T0 : Type
axiom H : Type → Type
structure Box where
  fst : Nat

/-- Whether the kernel accepts it. -/
def ok (maxRecDepth : Nat) (d : Declaration) : CoreM (Option Bool) := do
  match (← getEnv).addDeclCore 0 maxRecDepth.toUSize d none with
  | .ok _ => return some true
  | .error .deepRecursion => return some false
  | .error _ => return none

def largest (maxRecDepth : Nat) (d : Nat → Declaration) : CoreM String := do
  match ← ok maxRecDepth (d 1) with
  | none => return "another error"
  | some false => return "not even 1"
  | some true =>
    let mut (lo, hi) := (1, 2)
    repeat
      match ← ok maxRecDepth (d hi) with
      | some true => (lo, hi) := (hi, hi * 2)
      | some false => break
      | none => return s!"another error at {hi}"
    while lo + 1 < hi do
      let mid := (lo + hi) / 2
      match ← ok maxRecDepth (d mid) with
      | some true => lo := mid
      | some false => hi := mid
      | none => return s!"another error at {mid}"
    return s!"{lo}"

def edge (label : String) (d : Nat → Declaration) : CoreM Unit := do
  IO.println s!"{label}: {← largest 8 d} at 8, {← largest 128 d} at 128"

def thm (type value : Expr) : Declaration := .thmDecl { name := `X, levelParams := [], type, value }
def defn (type value : Expr) : Declaration :=
  .defnDecl { name := `X, levelParams := [], type, value, hints := .abbrev, safety := .safe }
/-- `a = b` by `rfl` -/
def same (a b : Expr) : Declaration := thm (eqNat a b) (reflNat a)

run_meta do
  let F := mkConst ``F; let G := mkConst ``G
  -- reduction
  edge "a recursor's steps, one after another" fun n => same (recNat zero (lam `n nat (lam `ih nat (.bvar 0))) (natLit n)) zero
  edge "a recursor's steps under a constructor" fun n => same (recNat zero (lam `n nat (lam `ih nat (succ (.bvar 0)))) (natLit n)) (natLit n)
  edge "a recursor's major premise inside another's" fun n =>
    same (iter n (fun _ e => recNat zero (lam `n nat (lam `ih nat (succ (.bvar 1)))) e) one1) one1
  edge "beta steps, one after another" fun n => same (iter n (fun _ e => mkApp (lam `x nat (.bvar 0)) e) one1) one1
  edge "a function applied to many arguments" fun n =>
    same (mkAppN (iter n (fun _ e => lam `x nat e) one1) (Array.replicate n zero)) one1
  -- `(fun g => (fun f => f 0 0) (fun x => g)) (fun y => …)`: the function that the first step puts in is a part of the second one's
  edge "a function's body that stands for a function" fun n =>
    same (iter n (fun _ e => mkApp (lam `g (arrow nat nat)
      (mkApp (lam `f (arrow nat (arrow nat nat)) (mkApp2 (.bvar 0) zero zero)) (lam `x nat (.bvar 1)))) (lam `y nat e)) one1) one1
  edge "`let`s that name the one before" fun n =>
    same (iter n (fun i e => .letE `x nat (if i + 1 = n then one1 else .bvar 0) e false) (.bvar 0)) one1
  edge "a function's heads inside one another" fun n =>
    same (iter n (fun _ e => mkApp (mkApp (lam `f (arrow nat nat) (.bvar 0)) (lam `x nat e)) zero) one1) one1
  edge "projections inside one another" fun n =>
    same (iter n (fun _ e => .proj ``Box 0 (mkApp (mkConst ``Box.mk) e)) one1) one1
  edge "metadata around metadata" fun n => same (iter n (fun _ e => .mdata {} e) one1) one1
  edge "unfoldings, one after another" fun n => same (iter n (fun _ e => viaId e) one1) one1
  -- comparison
  edge "arguments inside one another" fun n => same (iter n (fun _ e => mkApp F e) (viaId one1)) (iter n (fun _ e => mkApp F e) one1)
  edge "first arguments inside one another" fun n =>
    same (iter n (fun _ e => mkApp2 G e zero) (viaId one1)) (iter n (fun _ e => mkApp2 G e zero) one1)
  edge "successors and a literal" fun n => same (iter n (fun _ e => succ e) zero) (natLit n)
  edge "functions inside one another" fun n =>
    let of e := iter n (fun _ e => mkApp (mkConst ``Q) (lam `x nat e)) e
    same (of (viaId one1)) (of one1)
  edge "a function's expansion inside another's" fun n =>
    let of f e := iter n (fun _ e => mkApp (mkConst ``Q) (f e)) e
    same (of (fun e => lam `x nat (mkApp (mkApp G e) (.bvar 0))) one1) (of (fun e => mkApp G e) one1)
  edge "domains inside one another" fun n =>
    let of e := iter n (fun _ e => arrow e nat) e
    let (a, b) := (of (mkApp (lam `x (.sort 1) (.bvar 0)) nat), of nat)
    thm (mkApp3 (mkConst ``Eq [2]) (.sort 1) a b) (mkApp2 (mkConst ``Eq.refl [2]) (.sort 1) a)
  edge "a structure and its fields" fun n =>
    let box := mkConst ``Box
    let of := iter n (fun _ e => mkApp (mkConst ``Box.mk) (.proj ``Box 0 e)) (.bvar 0)
    defn (pi `s box (mkApp3 (mkConst ``Eq [1]) box of (.bvar 0))) (lam `s box (mkApp2 (mkConst ``Eq.refl [1]) box (.bvar 0)))
  -- inference
  edge "types of functions inside one another" fun n => defn nat (iter n (fun _ e => mkApp (lam `x nat (.bvar 0)) e) zero)
  edge "an application's arguments" fun n =>
    defn nat (mkAppN (iter n (fun _ e => lam `x nat e) one1) (Array.replicate n zero))
  edge "the first of many arguments" fun n =>
    defn nat (mkAppN (iter 40 (fun _ e => lam `x nat e) one1) (#[iter n (fun _ e => succ e) zero] ++ Array.replicate 39 zero))
  edge "the last of many arguments" fun n =>
    defn nat (mkAppN (iter 40 (fun _ e => lam `x nat e) one1) (Array.replicate 39 zero ++ #[iter n (fun _ e => succ e) zero]))
  edge "`let`s whose type is computed" fun n =>
    defn nat (iter n (fun _ e => .letE `x (mkApp (lam `x (.sort 1) (.bvar 0)) nat) e (.bvar 0) false) zero)
  edge "two proofs, compared by their types" fun n =>
    let t := mkApp (mkConst ``P) (iter n (fun _ e => mkApp F e) zero)
    let u := mkApp (mkConst ``P) (iter n (fun _ e => mkApp F e) (viaId zero))
    defn (pi `a t (pi `b u (mkApp3 (mkConst ``Eq [0]) t (.bvar 1) (.bvar 0))))
      (lam `a t (lam `b u (mkApp2 (mkConst ``Eq.refl [0]) t (.bvar 1))))
  edge "types inside one another" fun n =>
    let of e := iter n (fun _ e => mkApp (mkConst ``H) e) e
    defn (arrow (of (mkConst ``T0)) (of (mkApp (lam `x (.sort 1) (.bvar 0)) (mkConst ``T0)))) (lam `x (of (mkConst ``T0)) (.bvar 0))
  edge "propositions and their proofs" fun n => Id.run do
    let mut (p, h) := (mkConst ``True, mkConst ``True.intro)
    for _ in [0:n] do
      (p, h) := (mkApp2 (mkConst ``And) p (mkConst ``True), mkApp4 (mkConst ``And.intro) p (mkConst ``True) h (mkConst ``True.intro))
    return thm p h
  edge "projections of a variable" fun n =>
    let of := iter n (fun _ e => mkApp (mkConst ``Box.mk) (.proj ``Box 0 e)) (.bvar 0)
    defn (pi `s (mkConst ``Box) nat) (lam `s (mkConst ``Box) (.proj ``Box 0 of))
  edge "recursors on a variable" fun n =>
    let of e := iter n (fun _ e => recNat zero (lam `n nat (lam `ih nat (.bvar 0))) e) e
    defn (pi `s nat (eqNat (of (.bvar 0)) (of (.bvar 0)))) (lam `s nat (reflNat (of (viaId (.bvar 0)))))

/-- The kernel's answer on `def X : Nat → Nat := fun n => value`, which can name itself. -/
def itself (safety : DefinitionSafety) (value : Expr) : CoreM String := do
  let d : DefinitionVal := { name := `X, levelParams := [], type := arrow nat nat, value := lam `n nat value, hints := .opaque, safety }
  match (← getEnv).addDeclCore 0 512 (.mutualDefnDecl [d]) none with
  | .ok _ => return "accept"
  | .error .deepRecursion => return "deep recursion"
  | .error _ => return "another error"

run_meta do
  let x e := mkApp (mkConst `X) e
  for (word, safety) in [("partial", .partial), ("unsafe", .unsafe)] do
    -- `X 0` and `X 1` are compared by what's under their successors, without end
    let endless := mkApp (lam `h (eqNat (x zero) (x one1)) (succ (x (.bvar 1)))) (reflNat (x zero))
    IO.println s!"a {word} definition that unfolds itself without end: {← itself safety endless}"
    -- each part twice in the next: 2^100 of them, if what's found about one isn't kept
    IO.println s!"a {word} definition with shared parts: {← itself safety (iter 100 (fun _ e => mkApp2 (mkConst ``Nat.add) e e) (x (.bvar 0)))}"
