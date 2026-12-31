import Lean
/-! spec 027 FR42: from v4.37.0 on the walk behind a definition's unfolding (`smartUnfoldingReduce?`) asks of an `ite`, `dite`, `cond`, `&&` or `||` what its condition selects. It
looks past metadata and type annotations around the application and around each of its function parts, as `match_expr` does. slean looked at the head as it stands: with metadata
around `ite` it went into both arguments, and the definition stayed folded. -/
open Lean Meta

def number : Nat → Bool → Nat := fun n b => if b then 7 else match n with | 0 => 0 | n + 1 => number n b
def type : Nat → Bool → Type := fun n b => if b then Unit else match n with | 0 => Bool | n + 1 => type n b
axiom n : Nat

/-- `e` with `note` around its function without the last `k` arguments. -/
def within (note : Expr → Expr) : Nat → Expr → Expr
  | 0, e => note e
  | k + 1, .app f a => .app (within note k f) a
  | _, e => e

/-- `f` as it's unfolded where its body has `note` around that part of its `ite`. -/
def ask (f : Name) (what : String) (note : Expr → Expr) (k : Nat) : MetaM Unit := do
  let info ← getConstInfoDefn f
  let body := (← getConstInfoDefn (f ++ `_sunfold)).value
  let name := .str f s!"{what} {k}"
  let add (name : Name) (value : Expr) : MetaM Unit :=
    addDecl (.defnDecl { name, levelParams := [], type := info.type, value, hints := .abbrev, safety := .safe })
  add name info.value
  add (name ++ `_sunfold) (body.replace fun e => if e.isAppOfArity ``ite 5 then some (within note k e) else none)
  let r ← unfoldDefinition? (mkApp2 (mkConst name) (mkConst ``n) (mkConst ``true))
  IO.println s!"{f}, {what} without the last {k} arguments: {← r.mapM ppExpr}"

run_meta do
  let mark (e : Expr) : Expr := .mdata (KVMap.empty.insert `note (.ofBool true)) e
  for k in [0:6] do
    ask ``number "metadata" (.mdata {}) k
    ask ``number "metadata twice" (.mdata {} <| mark ·) k
  ask ``type "an annotation" (mkApp (mkConst ``outParam [1])) 0
  ask ``type "an annotation in metadata" (fun e => mark <| mkApp (mkConst ``outParam [1]) <| mark e) 0
