import Lean
/-! spec 001 FR5: wherever Lean puts values into a term it makes the term anew, part by part, and each part is a heartbeat. In a
proof with large terms that's a third of all, so a limit stops it there. These questions are about terms of 40 parts, each asked
40 times for another variable, for which nobody has the answer yet. slean's heartbeats are no more than stock Lean's, as a proof
that Lean accepts mustn't run out of them here, and no less than half: three theorems of two projects are only proved because a
search for an instance ends at its limit and Lean tries another way then. (Until Dec 27, 2026 a type that applies a `fun` took a
quarter. Before 4.37 it's three quarters at least; since then `Meta` keeps some of its last unfoldings (`Cache.unfold`), and slean,
which doesn't know which, counts none of these terms.) -/
open Lean Meta Elab

structure S where
  (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 : Nat)
  (c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 : Nat)
def g (x y : Nat) : Nat := x + y

def beats (x : MetaM Unit) : MetaM Nat := do
  let h0 ← IO.getNumHeartbeats
  x
  return (← IO.getNumHeartbeats) - h0

run_meta do
  let nat := mkConst ``Nat
  -- `⟨g x 0, g x 1, …⟩` of a loose variable `x`, and `⟨f 0, f 1, …⟩` of `f`
  let body := mkAppN (mkConst ``S.mk) ((Array.range 40).map fun i => mkApp2 (mkConst ``g) (.bvar 0) (mkRawNatLit i))
  let applied := mkAppN (mkConst ``S.mk) ((Array.range 40).map fun i => mkApp (.bvar 0) (mkRawNatLit i))
  let val := Expr.lam `x nat body .default
  addAndCompile (.defnDecl (← mkDefinitionValInferringUnsafe `s [] (← mkArrow nat (mkConst ``S)) val (.regular 1)))
  let eq (a b : Expr) := mkApp3 (mkConst ``Eq [1]) (mkConst ``S) a b
  let ax (name : Name) (ty : Expr) := addDecl <| .axiomDecl { name, levelParams := [], type := ty, isUnsafe := false }
  ax `ax (.forallE `x nat (eq body body) .default)
  ax `ax2 (.forallE `f (← mkArrow nat nat) (eq applied applied) .default)
  withLocalDeclD `z nat fun z => withLocalDeclsD (Array.replicate 40 (`x, fun _ => pure nat)) fun xs => do
    -- With the least and the largest count of stock Lean 4.33.1 to 4.37.1, which differ by less than a hundredth from run to run.
    let ask (what : String) (least most : Nat) (f : Expr → MetaM Unit) : MetaM Unit := do
      let n ← beats (xs.forM f)
      let says := if n * 2 < least then s!"{n}, too few" else if n * 100 > most * 101 then s!"{n}, too many" else "right"
      IO.println s!"{what}: {says}"
    ask "a field of a definition's value" 21126 22142 fun x => discard <| whnf (mkProj ``S 0 (mkApp (mkConst `s) x))
    ask "a field of a `fun`'s" 5981 6264 fun x => discard <| whnfCore (mkProj ``S 0 (mkApp val x))
    ask "a field of a `let`'s" 5938 6221 fun x => discard <| whnfCore (mkProj ``S 0 (.letE `x nat x body false))
    -- (The answer has the terms, which count once: as they're made, not as the answer becomes Lean's objects, too.)
    ask "a `let`" 5410 5611 fun x => discard <| whnf (.letE `x nat x body false)
    ask "a type" 5479 5872 fun x => discard <| inferType (mkApp (mkConst `ax) x)
    ask "a type that applies a `fun`" 22278 22531 fun x =>
      discard <| inferType (mkApp (mkConst `ax2) (.lam `y nat (mkApp2 (mkConst ``g) (.bvar 0) x) .default))
    let (least, most) := if Lean.version.minor < 37 then (13407, 14094) else (8529, 8554)
    ask "a comparison" least most fun x =>
      discard <| isDefEq (mkProj ``S 0 (mkApp (mkConst `s) x)) (mkApp2 (mkConst ``g) x (mkRawNatLit 0))
    -- `g x (g x (… e))`: whether a metavariable can have this value. In a smaller context another one is made for `e`.
    let tower (x e : Expr) := Nat.repeat (fun e => mkApp2 (mkConst ``g) x e) 40 e
    ask "a value" 12615 13243 fun x => do discard <| isDefEq (← mkFreshExprMVar nat) (tower x x)
    ask "a value with a metavariable" 18118 18760 fun x => do
      discard <| isDefEq (← mkFreshExprMVar nat) (tower x (← mkFreshExprMVar nat))
    ask "a value for a smaller context" 34608 35397 fun x => do
      let m ← withReader (fun c => { c with lctx := c.lctx.erase z.fvarId! }) <| mkFreshExprMVar nat
      discard <| isDefEq m (tower x (← mkFreshExprMVar nat))
    -- The case of `h : a = a`, whose type is asked for each time and worked out once.
    let case (x : Expr) := do
      let side := (mkApp val x).headBeta
      let motive := .lam `b (mkConst ``S) (.lam `h (mkApp3 (mkConst ``Eq [1]) (mkConst ``S) side (.bvar 0)) nat .default) .default
      return mkAppN (mkConst ``Eq.rec [1, 1]) #[mkConst ``S, side, motive, x, side, mkApp (mkConst `ax) x]
    for x in xs do discard <| whnf (← case x)
    ask "a case, again" 9773 10974 fun x => do discard <| whnf (← case x)
