import Lean
/-!
Two terms with one value, and Lean's kernel ends with an error where it compares them. It goes by the terms: on its way it infers types of their parts, and it compares arguments that nobody needs
for the value. Each constant here is right as it's declared, and none has a universe level. (One that's ill typed at one level: a_constant_at_one_universe.lean.)

- `D p` is a function type where the proof `p` is the constructor, and comes to nothing on any other proof. The kernel finds `D p1` equal to it, for two proofs of one proposition are equal. So
  `a : D p1` is right, and `a 0`, which stands there once `f2 a` is unfolded, has no type that the kernel finds. (`PUnit`'s proof stays one up to v4.36.0 alone: from v4.37.0 on it's taken for the
  constructor.)
- `beside n x` is `x`. The kernel refuses `2 ^ 2 ^ 40`, which is too long, as soon as it compares it with another number.

Asked is `K`, which compares the two terms, and a recursor on `a 0`, which infers that one's type from v4.37.0 on. Each at once, and behind a long computation: there slean's kernel runs the
question as a program (spec 014 FR111). From `b398eb6ce6` on (Dec 31, 2026, never in a release) that one said yes to `K` by the two values alone.
-/
open Lean

set_option bootstrap.inductiveCheckResultingUniverse false in
inductive At.{u} : Bool → Sort u where | mk : At true
axiom p1 : PUnit.{0}
axiom p2 : At.{0} true
noncomputable def D1 (p : PUnit.{0}) : Type := PUnit.rec.{2,0} (motive := fun _ => Type) (Nat → Nat) p
noncomputable def D2 (p : At.{0} true) : Type := At.rec.{2,0} (motive := fun _ _ => Type) (Nat → Nat) p
noncomputable def f1 (g : D1 PUnit.unit) : Nat × Nat := (g (0 : Nat), 1)
noncomputable def f2 (g : D2 At.mk) : Nat × Nat := (g (0 : Nat), 1)
noncomputable def b1 : D1 PUnit.unit := fun (n : Nat) => Nat.add n 3
noncomputable def b2 : D2 At.mk := fun (n : Nat) => Nat.add n 3
noncomputable def isMore (n : Nat) : Bool := Nat.rec (motive := fun _ => Bool) false (fun _ _ => true) n
noncomputable def more1 (g : D1 PUnit.unit) : Bool := isMore (g (0 : Nat))
noncomputable def more2 (g : D2 At.mk) : Bool := isMore (g (0 : Nat))
def beside (_ n : Nat) : Nat := n
def long : Bool := Nat.ble (List.foldl (fun a b => (a * 7 + b) % 101) 0 (List.range 3000)) 200

run_meta do
  let c (n : Name) (us : List Level := []) := mkConst n us
  let add (what : String) (d : Declaration) : MetaM Unit := do
    match (← getEnv).addDeclCore 0 1000 d none with
    | .ok env => setEnv env; IO.println s!"{what}: accepted"
    | .error e => IO.println s!"{what}: refused: {(← (e.toMessageData {}).toString).replace "\n" " "}"
  let (bool, nat) := (c ``Bool, c ``Nat)
  let (eq, pairs) := (c ``Eq [1], mkApp2 (c ``Prod [0, 0]) nat nat)
  let ask (what : String) (b : Expr) : MetaM Unit := do
    let behind := mkApp4 (c ``Bool.rec [1]) (.lam `b bool bool .default) (c ``false) b (c ``long)
    for (how, b) in [("at once", b), ("behind a long computation", behind)] do
      add s!"{what}, {how}" (.thmDecl { name := .mkSimple s!"{what} {how}", levelParams := [], type := mkApp3 eq bool b (c ``true), value := mkApp2 (c ``Eq.refl [1]) bool (c ``true) })
  -- whether `x = y` is taken for `x = x`, by an axiom that says it
  let byK (what : String) (t x y : Expr) : MetaM Unit := do
    let h := .mkSimple s!"{what} are equal"
    add h.toString (.axiomDecl { name := h, levelParams := [], type := mkApp3 eq t x y, isUnsafe := false })
    let motive := Expr.lam `b t (.lam `h (mkApp3 eq t x (.bvar 0)) bool .default) .default
    ask s!"K, {what}" (mkApp6 (c ``Eq.rec [1, 1]) t x motive (c ``true) y (c h))
  let pair := mkApp4 (c ``Prod.mk [0, 0]) nat nat (mkRawNatLit 3) (mkNatLit 1)
  for (what, a, t, p, v, f, more) in [("a proof of PUnit", `a1, ``D1, ``p1, ``b1, ``f1, ``more1), ("a proof of At", `a2, ``D2, ``p2, ``b2, ``f2, ``more2)] do
    add a.toString (.defnDecl { name := a, levelParams := [], type := .app (c t) (c p), value := c v, hints := .regular 9, safety := .safe })
    byK what pairs pair (.app (c f) (c a))
    ask s!"a recursor, {what}" (.app (c more) (c a))
  let far (k : Nat) := mkApp2 (c ``Nat.pow) (mkRawNatLit 2) (mkApp2 (c ``Nat.pow) (mkRawNatLit 2) (mkRawNatLit k))
  for (what, m, n) in [("two long numbers", far 40, far 41), ("a long number twice", far 40, far 40), ("two short numbers", far 4, far 5)] do
    byK what nat (mkApp2 (c ``beside) m (mkApp2 (c ``Nat.add) (mkRawNatLit 1) (mkRawNatLit 2))) (mkApp2 (c ``beside) n (mkRawNatLit 3))
