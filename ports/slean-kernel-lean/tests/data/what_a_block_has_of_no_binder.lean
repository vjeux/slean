import Lean
open Lean
/-! An `unsafe` or a `partial` block, one definition of which has a variable of no binder in its value, or a metavariable. Another one's check can unfold it
before its own turn comes (spec 014 FR15). Each block is refused; for what, that's what stock Lean is asked. -/
/-- (A local's name is each kernel's own.) -/
def _root_.Lean.Expr.eraseFVars (e : Expr) : Expr :=
  e.replace fun | .fvar n => if n.name == `p || n.name == `q then none else some (.const `local []) | _ => none
def says (e : Except Kernel.Exception Kernel.Environment) : String := match e with
  | .ok _ => "accepted"
  | .error (Kernel.Exception.appTypeMismatch _ lctx e f a) => s!"appTypeMismatch {lctx.decls.size} {e.eraseFVars} : {f.eraseFVars} : {a}"
  | .error (Kernel.Exception.other m) => s!"other {m}"
  | .error (Kernel.Exception.declTypeMismatch _ d t) => s!"declTypeMismatch {d.getNames} : {t.eraseFVars}"
  | .error (Kernel.Exception.declHasFVars _ n e) => s!"declHasFVars {n} {e}"
  | .error (Kernel.Exception.declHasMVars _ n e) => s!"declHasMVars {n} {e}"
  | .error (Kernel.Exception.typeExpected _ _ e) => s!"typeExpected {e}"
  | .error (Kernel.Exception.funExpected _ _ e) => s!"funExpected {e.eraseFVars}"
  | .error (Kernel.Exception.exprTypeMismatch _ _ e t) => s!"exprTypeMismatch {e} : {t}"
  | .error (Kernel.Exception.invalidProj _ _ e) => s!"invalidProj {e}"
  | .error _ => "another"
def nat := mkConst ``Nat
def group (safety : DefinitionSafety) (ds : List (Name × Expr × Expr)) : Declaration :=
  .mutualDefnDecl (ds.map fun (n, t, v) => { name := n, levelParams := [], type := t, value := v, hints := .opaque, safety, all := ds.map (·.1) })
def ask (label : String) (d : Declaration) : CoreM Unit := do
  IO.println s!"{label}: {says ((← getEnv).toKernelEnv.addDeclCore 0 0 d none)}"
axiom V : Nat → Type
def b := mkConst `b_
def lam (t v : Expr) := Expr.lam `x t v .default
/-- It's right if `b_` and `c_` are one. -/
def same := mkApp (lam (mkApp3 (mkConst ``Eq [2]) (.sort 1) b (mkConst `c_)) (mkRawNatLit 0)) (mkApp2 (mkConst ``Eq.refl [2]) (.sort 1) b)
#eval do
  for (what, odd) in [("a variable", mkFVar ⟨`p⟩), ("a metavariable", mkMVar ⟨`m⟩)] do
    for safety in [DefinitionSafety.unsafe, .partial] do
      -- the first one's application doesn't fit, whatever `b_` is
      ask s!"{what}, a wrong application" (group safety [(`a_, nat, mkApp (lam b (mkRawNatLit 0)) (mkRawNatLit 2)), (`b_, .sort 1, mkApp (mkConst ``V) odd)])
      -- the first one is right by itself
      ask s!"{what}, the first one right" (group safety [(`a_, nat, mkRawNatLit 0), (`b_, .sort 1, mkApp (mkConst ``V) odd)])
      -- the first one is right only if `b_` is `Nat`, which it is but for the odd piece that nothing reads
      ask s!"{what} that nothing reads" (group safety [(`a_, nat, mkApp (lam b (mkRawNatLit 0)) (mkRawNatLit 2)), (`b_, .sort 1, mkApp (lam nat nat) odd)])
      -- the odd piece itself is the type
      ask s!"{what} as the type" (group safety [(`a_, nat, mkApp (lam b (mkRawNatLit 0)) (mkRawNatLit 2)), (`b_, .sort 1, odd)])
      -- two that are one if the odd piece is the same in both
      ask s!"{what} compared with itself" (group safety [(`a_, nat, same), (`b_, .sort 1, mkApp (mkConst ``V) odd), (`c_, .sort 1, mkApp (mkConst ``V) odd)])
      -- and where it isn't
      let other := match odd with | .fvar _ => mkFVar ⟨`q⟩ | _ => mkMVar ⟨`n⟩
      ask s!"{what} compared with another" (group safety [(`a_, nat, same), (`b_, .sort 1, mkApp (mkConst ``V) odd), (`c_, .sort 1, mkApp (mkConst ``V) other)])
      -- its type is asked for
      ask s!"the type of {what}" (group safety [(`a_, nat, mkApp (lam (mkApp (mkConst ``V) (mkConst `n_)) (mkRawNatLit 0)) (mkRawNatLit 2)), (`n_, nat, odd)])
      -- what's said of the refusal has it
      let arrow := Expr.forallE `x nat (mkApp (mkConst ``V) odd) .default
      let uses (arg : Expr) := lam b (mkApp (.bvar 0) arg)
      ask s!"{what} in what's said" (group safety [(`a_, nat, uses (mkStrLit "x")), (`b_, .sort 1, arrow)])
      ask s!"{what} where a function is asked for" (group safety [(`a_, nat, uses (mkRawNatLit 1)), (`b_, .sort 1, mkApp (mkConst ``V) odd)])
      ask s!"{what} in the type of what's given" (group safety [(`a_, nat, uses (mkRawNatLit 1)), (`b_, .sort 1, arrow)])
      ask s!"{what} as a structure" (group safety [(`a_, nat, .proj ``Prod 0 (mkConst `p_)), (`p_, mkApp2 (mkConst ``Prod [0, 0]) nat nat, odd)])
  -- a definition that isn't of the block has none: it got in without a check
  let env := (← getEnv).toKernelEnv
  let bad : Declaration := .defnDecl { name := `bad, levelParams := [], type := nat, value := mkFVar ⟨`p⟩, hints := .abbrev, safety := .safe }
  match env.addDeclWithoutChecking bad with
  | .error _ => IO.println "not added"
  | .ok env =>
    let isBad (e : Expr) := mkApp3 (mkConst ``Eq [1]) nat (mkConst `bad) e
    let d : Declaration := .thmDecl { name := `t, levelParams := [], type := isBad (mkRawNatLit 0), value := mkApp2 (mkConst ``Eq.refl [1]) nat (mkRawNatLit 0) }
    -- (nor has a block one because of what it names)
    match env.addDeclWithoutChecking (.defnDecl { name := `worse, levelParams := [], type := nat, value := mkFVar ⟨`q⟩, hints := .abbrev, safety := .safe }) with
    | .error _ => IO.println "not added"
    | .ok env =>
      for safety in [DefinitionSafety.unsafe, .partial] do
        let eq := mkApp3 (mkConst ``Eq [1]) nat (mkConst `bad) (mkConst `worse)
        let d := group safety [(`u_, eq, mkApp2 (mkConst ``Eq.refl [1]) nat (mkConst `bad)), (`v_, nat, mkRawNatLit 0)]
        IO.println s!"two that nobody checked, as one: {match env.addDeclCore 0 0 d none with | .ok _ => "accepted" | .error _ => "refused"}"
    IO.println s!"a theorem about one that nobody checked: {match env.addDeclCore 0 0 d none with | .ok _ => "accepted" | .error _ => "refused"}"
