import Lean
/-!
spec 027 FR62: `isConstructorApp?` says whether a major premise is a constructor application already: a `Nat`, `Int` or `Fin`
literal is one, and an application of a constructor to fewer arguments than it takes isn't. slean looked at the head alone,
so it took `(3 : Fin 5)` for a structure without its constructor and went on with `⟨3.1, 3.2⟩` where Lean stops:
`with_reducible rfl` and `dsimp only` closed goals that stock Lean leaves. The question instantiates the term it asks about,
which saves the values in it (FR25).
-/
open Lean Meta

def viaMatch (x : Fin 5) : Nat := match x with | ⟨i, _⟩ => i
@[reducible] def redMatch (x : Fin 5) : Nat := match x with | ⟨i, _⟩ => i
@[reducible] def redCases (x : Fin 5) : Nat := Fin.casesOn x fun i _ => i
@[reducible] noncomputable def redRec (x : Fin 5) : Nat := Fin.rec (motive := fun _ => Nat) (fun i _ => i) x
@[reducible] def redInt (x : Int) : Nat := match x with | .ofNat n => n | .negSucc n => n + 7
@[reducible] def redNat (x : Nat) : Nat := match x with | 0 => 1 | n + 1 => n
structure P where
  a : Nat
  b : Nat
@[reducible] noncomputable def recP (x : P) : Nat := P.rec (motive := fun _ => Nat) (fun a _ => a) x
def someP : P := ⟨1, 2⟩
def mkP (n : Nat) : P := ⟨n, n⟩

run_meta do
  let terms : List Term := [← `(redMatch 3), ← `(redCases 3), ← `(redRec 3), ← `(viaMatch 3), ← `(redInt 3), ← `(redInt (-3)), ← `(redInt (-0)),
    ← `(redNat 3), ← `(redNat 0), ← `(redMatch 7), ← `(redRec (3 : Fin 5)), ← `((3 : Fin 5).1), ← `(redMatch ⟨3, by decide⟩),
    ← `(redRec ⟨3, by decide⟩), ← `(recP ⟨1, 2⟩), ← `(recP someP), ← `(redRec (Fin.last 4)), ← `(redRec (OfNat.ofNat 3)),
    ← `(redRec (2 + 1)), ← `(redRec (Fin.ofNat 5 3))]
  let terms ← terms.mapM fun (s : Term) => Elab.Term.TermElabM.run' do
      let e ← Elab.Term.elabTerm s none
      Elab.Term.synthesizeSyntheticMVarsNoPostponing
      instantiateMVars e
  for e in terms do
    for tr in [TransparencyMode.reducible, .instances, .default] do
      let (w, c, u) := (← withTransparency tr (whnf e), ← withTransparency tr (whnfCore e), ← withTransparency tr (unfoldDefinition? e))
      logInfo m!"{repr tr} {e}: {w} | {c} | {u}"

/-! What the question saves of `?x := ?y`, `?y := 3` in the major premise. -/
run_meta do
  let nat := mkConst ``Nat
  let fin5 := mkApp (mkConst ``Fin) (mkNatLit 5)
  let majors : List (String × (Expr → Expr)) := [
    ("a constructor", fun x => mkApp (mkConst ``redRec) (mkApp3 (mkConst ``Fin.mk) (mkNatLit 5) x (mkApp2 (mkConst ``sorryAx [0]) (mkSort 0) (mkConst ``true)))),
    ("fewer arguments", fun x => mkApp (mkConst ``redRec) (mkApp2 (mkConst ``Fin.mk) (mkNatLit 5) x)),
    ("another structure", fun x => mkApp (mkConst ``recP) (mkApp2 (mkConst ``P.mk) x (mkNatAdd x x))),
    ("a definition", fun x => mkApp (mkConst ``recP) (mkApp (mkConst ``mkP) x)),
    ("a variable applied", fun x => mkApp (mkConst ``recP) (mkApp (.bvar 0) x)),
    ("a projection", fun x => .proj ``P 0 (mkApp (.bvar 0) x))]
  withLocalDeclD `f (← mkArrow nat (mkConst ``P)) fun f => do
    for (what, major) in majors do
      for tr in [TransparencyMode.reducible, .default] do
        let x ← mkFreshExprMVar nat
        let y ← mkFreshExprMVar nat
        x.mvarId!.assign y
        y.mvarId!.assign (mkRawNatLit 3)
        let r ← try pure m!"{← instantiateMVars (← withTransparency tr (whnf ((major x).instantiate1 f)))}" catch _ => pure m!"throws"
        -- (before the message is made)
        let x' ← mkFreshExprMVar nat
        x'.mvarId!.assign y
        discard <| try withTransparency tr (whnf ((major x').instantiate1 f)) catch _ => pure f
        let saved := (← getExprMVarAssignment? x'.mvarId!) == some (mkRawNatLit 3)
        logInfo m!"{what}, {repr tr}: {r}; saved {saved}"
  let n ← mkNumeral fin5 3
  logInfo m!"{← withReducible (whnf (mkApp (mkConst ``redRec) n))}"

example : redMatch 3 = 3 := by simp only [redMatch]
example : redMatch 3 = 3 := by with_reducible rfl
example : redCases 3 = 3 := by with_reducible rfl
example : redRec 3 = 3 := by with_reducible rfl
example : redRec 3 = (3 : Fin 5).val := by with_reducible rfl
example (x : Fin 5) : redRec x = x.val := by with_reducible rfl
example (x : Fin 5) : redRec x = x.val := by dsimp only [redRec]
example : redRec 3 = (3 : Fin 5).val := by dsimp only [redRec]
example : recP someP = someP.a := by with_reducible rfl
example : recP someP = someP.a := by dsimp only [recP]
