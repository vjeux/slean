import Lean
/-!
Adversarial kernel test (spec 014 FR20, FR78): inductive types, constructors, structures, binders and universe
parameters whose names have a number from 2^64 on, and differ only there. A kernel that cut such a number would give
one type the recursor of another, or let one universe parameter stand for another.
-/
open Lean Meta

def two64 : Nat := 2 ^ 64
def nat : Expr := .const ``Nat []

/-! Inductive types whose names differ from 2^64 on, with constructors that do too. -/
def T (n : Nat) : Name := .num `T n

run_meta do
  for n in [two64 - 1, two64, two64 + 1] do
    let t : Expr := .const (T n) []
    addDecl <| .inductDecl [] 0
      [{ name := T n, type := .sort 1,
         ctors := [{ name := .num (T n) two64, type := t },
                   { name := .num (T n) (two64 + 1), type := .forallE (.num `x two64) nat t .default }] }] false
    mkCasesOn (T n); mkRecOn (T n); mkCtorIdx (T n); mkNoConfusion (T n)

run_meta do
  for n in [two64 - 1, two64, two64 + 1] do
    let some (.recInfo r) := (← getEnv).find? (T n ++ `rec) | logInfo m!"no recursor of {n}"
    logInfo m!"{r.name} {r.type} {r.rules.map fun r => (r.ctor, r.nfields)} {r.levelParams}"
    let some (.ctorInfo c) := (← getEnv).find? (.num (T n) (two64 + 1)) | logInfo m!"no constructor of {n}"
    logInfo m!"{c.name} {c.type} {c.induct} {c.cidx}"
    logInfo m!"{(← getEnv).contains (T n ++ `casesOn)} {(← getEnv).contains (T n ++ `noConfusion)}"

/-! A structure of such a name, its projections, eta. -/
run_meta do
  let s : Name := .num `S two64
  let e : Expr := .const s []
  addDecl <| .inductDecl [] 0
    [{ name := s, type := .sort 1,
       ctors := [{ name := s ++ `mk, type := .forallE (.num `a two64) nat (.forallE (.num `a (two64 + 1)) nat e .default) .default }] }] false
  let mk (a b : Expr) := mkApp2 (.const (s ++ `mk) []) a b
  let l (n : Nat) := mkRawNatLit n
  logInfo m!"{← whnf (.proj s 0 (mk (l 3) (l 4)))} {← whnf (.proj s 1 (mk (l 3) (l 4)))}"
  logInfo m!"{← isDefEq (.proj s 0 (mk (l 3) (l 4))) (l 3)} {← isDefEq (.proj s 1 (mk (l 3) (l 4))) (l 3)}"
  withLocalDeclD `x e fun x => do
    logInfo m!"{← isDefEq (mk (.proj s 0 x) (.proj s 1 x)) x} {← isDefEq (mk (.proj s 1 x) (.proj s 0 x)) x}"
  addDecl <| .thmDecl
    { name := `etaS, levelParams := [],
      type := .forallE `x e (mkApp3 (.const ``Eq [1]) e (mk (.proj s 0 (.bvar 0)) (.proj s 1 (.bvar 0))) (.bvar 0)) .default,
      value := .lam `x e (mkApp2 (.const ``Eq.refl [1]) e (.bvar 0)) .default }
  let bad : Declaration := .thmDecl
    { name := `etaBad, levelParams := [],
      type := .forallE `x e (mkApp3 (.const ``Eq [1]) e (mk (.proj s 1 (.bvar 0)) (.proj s 0 (.bvar 0))) (.bvar 0)) .default,
      value := .lam `x e (mkApp2 (.const ``Eq.refl [1]) e (.bvar 0)) .default }
  match (← getEnv).addDeclCore 200000000 512 bad none with
  | .ok _ => logInfo "accepted"
  | .error e => logInfo (e.toMessageData {})
  -- a projection of another structure
  let other : Declaration := .thmDecl
    { name := `other, levelParams := [],
      type := mkApp3 (.const ``Eq [1]) nat (.proj (.num `S (two64 + 1)) 0 (mk (l 3) (l 4))) (l 3),
      value := mkApp2 (.const ``Eq.refl [1]) nat (l 3) }
  match (← getEnv).addDeclCore 200000000 512 other none with
  | .ok _ => logInfo "accepted"
  | .error e => logInfo (e.toMessageData {})

/-! Universe parameters: twice the same, and two past 2^64. -/
run_meta do
  let u (n : Nat) : Name := .num `u n
  let d (ps : List Name) (l : Level) : Declaration :=
    .axiomDecl { name := `ax, levelParams := ps, type := .sort l, isUnsafe := false }
  for (what, ps, l) in
      [("two", [u two64, u (two64 + 1)], Level.max (.param (u two64)) (.param (u (two64 + 1)))),
       ("the same twice", [u two64, u two64], .param (u two64)),
       ("one that isn't there", [u two64], .param (u (two64 + 1))),
       ("cut", [u (two64 - 1)], .param (u two64)),
       ("wrapped", [u 0], .param (u two64))] do
    match (← getEnv).addDeclCore 200000000 512 (d ps l) none with
    | .ok _ => logInfo m!"{what}: accepted"
    | .error e => logInfo m!"{what}: {e.toMessageData {}}"

/-! The order of universes in `max`, and of names that hash alike. -/
run_meta do
  let u (n : Nat) : Level := .param (.num `u n)
  let ns := [two64 * two64, 17, two64 + 1, 0, two64, two64 - 1, two64 * two64 + 1]
  let all := ns.foldl (fun l n => Level.max l (u n)) (u 5)
  logInfo m!"{all.normalize}"
  logInfo m!"{← isLevelDefEq all (ns.reverse.foldl (fun l n => Level.max (u n) l) (u 5))}"
  let decl (a b : Level) : Declaration :=
    .thmDecl { name := `lv, levelParams := (5 :: ns).map fun n => .num `u n,
               type := mkApp3 (.const ``Eq [.succ (.succ a)]) (.sort (.succ a)) (.sort a) (.sort b),
               value := mkApp2 (.const ``Eq.refl [.succ (.succ a)]) (.sort (.succ a)) (.sort a) }
  for b in [ns.reverse.foldl (fun l n => Level.max (u n) l) (u 5), ns.reverse.tail.foldl (fun l n => Level.max (u n) l) (u 5)] do
    match (← getEnv).addDeclCore 200000000 512 (decl all b) none with
    | .ok _ => logInfo "accepted"
    | .error e => logInfo (e.toMessageData {})
