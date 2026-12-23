import Lean
/-!
spec 027 FR55: metavariables whose own local context isn't the question's: made in a scope that has ended, in one that
has more, fewer or other variables, more instances, or the same variable ids with other declarations. A variable's
declaration is that of the context the question works in, and no other. 18 questions on each of twelve pairs of terms in
108 settings, 23,328 answers, with what each leaves of its metavariables. A line has one number for a pair's answers;
stock Lean gives it in the same run of the oracle.
-/
open Lean Meta Elab

/-- Whether every answer is printed, besides the number for a group of them. -/
def whole := false

/-- A group's answers so far: how many, and one number for them. -/
abbrev Group := IO.Ref (Nat × UInt64)
def Group.add (g : Group) (what answer : String) : IO Unit := do
  if whole then IO.println s!"{what} ⟹ {answer}"
  g.modify fun (n, h) => (n + 1, mixHash h (hash answer))
def Group.print (g : Group) (name : String) : IO Unit := do
  let (n, h) ← g.get
  IO.println s!"{name}: {n} answers, {h}"

def nat := mkConst ``Nat
def nl := mkNatLit
opaque g : Nat → Nat → Nat
class Q (n : Nat) where q : Nat
class W (α : Type) where w : α
def useQ (n : Nat) [Q n] : Nat := Q.q n
def useW (α : Type) [W α] : α := W.w
instance q0 : Q 0 := ⟨5⟩
instance qs (n : Nat) [Q n] : Q (n + 1) := ⟨6⟩

def norm (m : MessageData) : MetaM String := do
  -- (on one line: where a wide one breaks depends on how many digits a metavariable's number has)
  let s := (← (← addMessageContext m).format).pretty (width := 1000000)
  -- numbers of variables and metavariables in the order they appear
  let mut ids : Array String := #[]
  let mut out := ""
  let mut rest := s.toList
  repeat
    match rest with
    | [] => break
    | c :: cs =>
      let tail := String.ofList rest
      if let some tag := ["_fvar.", "_uniq.", "_mvar.", "?m."].find? (tail.startsWith ·) then
        let ds := (rest.drop tag.length).takeWhile Char.isDigit
        let key := tag ++ String.ofList ds
        let i := match ids.findIdx? (· == key) with | some i => i | none => ids.size
        if i == ids.size then ids := ids.push key
        out := out ++ tag ++ s!"#{i}"
        rest := rest.drop (tag.length + ds.length)
      else
        out := out.push c
        rest := cs
  return (out.replace "\n" "⏎")

def Group.ask (g : Group) (n : String) (x : MetaM MessageData) : MetaM Unit := do
  let s ← saveState
  let r ← try x catch e => pure m!"throws {e.toMessageData}"
  s.restore
  g.add n (← norm r)

/-- How many declarations the metavariable's own context has. -/
def sizeOf' (m : Expr) : MetaM String := do
  -- the metavariables of the term too: the ones the question made
  let mut out : MessageData := m!""
  for id in (Lean.Expr.collectMVars {} m).result do
    let d ← id.getDecl
    let mut l : MessageData := m!""
    for x in d.lctx.decls.toArray.filterMap (fun o => o) do
      let t ← instantiateMVars (LocalDecl.type x)
      l := l ++ m!"{x.userName} : {t}"
      if let .ldecl (value := v) (nondep := n) .. := x then
        l := l ++ (if n then m!" have {v}" else m!" let {v}")
      l := l ++ m!", "
    let t ← instantiateMVars d.type
    let insts := d.localInstances.map fun i => i.fvar
    out := out ++ m!"[{l}{insts} |- {t}; {d.kind matches .natural} {d.numScopeArgs}]"
  (← addMessageContext out).toString

/-- What can be asked of two terms; the state of the given metavariables afterwards. -/
def questions (n : String) (ms : Array Expr) (a b : Expr) : MetaM Unit := do
  let after (r : MessageData) : MetaM MessageData := do
    let mut l : Array MessageData := #[]
    for m in ms do
      let v ← instantiateMVars m
      l := l.push m!"{v} {← sizeOf' m}"
    return m!"{r} | {l}"
  let g : Group ← IO.mkRef (0, 7)
  g.ask s!"{n}: whnf a" (do after m!"{← whnf a}")
  g.ask s!"{n}: whnf b" (do after m!"{← whnf b}")
  g.ask s!"{n}: type a" (do after m!"{← inferType a}")
  g.ask s!"{n}: type b" (do after m!"{← inferType b}")
  g.ask s!"{n}: a =?= b" (do after m!"{← isDefEq a b}")
  g.ask s!"{n}: b =?= a" (do after m!"{← isDefEq b a}")
  g.ask s!"{n}: a =?= b, constants" (do after m!"{← approxDefEq (isDefEq a b)}")
  g.ask s!"{n}: check a" (do check a; after m!"ok")
  g.ask s!"{n}: check b" (do check b; after m!"ok")
  g.ask s!"{n}: isProof a" (do after m!"{← isProof a}")
  g.ask s!"{n}: instances" (do let t ← mkFreshExprMVar (← inferType a); after m!"{← isDefEq t a}")
  g.ask s!"{n}: fun" (do let xs := (← getLCtx).getFVars; let e ← mkLambdaFVars xs a; after m!"{e}")
  g.ask s!"{n}: fun, last" (do let xs := (← getLCtx).getFVars; let e ← mkLambdaFVars (xs.extract (xs.size - 1) xs.size) a; after m!"{e}")
  g.ask s!"{n}: forall" (do let xs := (← getLCtx).getFVars; let e ← mkForallFVars xs (← mkEq a b); after m!"{e}")
  g.ask s!"{n}: let to have" (do let e ← letToHave (.letE `v nat (nl 1) (mkApp2 (mkConst ``g) (.bvar 0) a) false); after m!"{e}")
  g.ask s!"{n}: abstract" (do let r ← abstractMVars a; after m!"{r.expr} {r.numMVars}")
  g.ask s!"{n}: simp" (do let (r, _) ← Meta.simp (← mkEq a b) (← Simp.mkContext (simpTheorems := #[← getSimpTheorems])); after m!"{r.expr}")
  g.ask s!"{n}: dsimp" (do let (r, _) ← Meta.dsimp (← mkEq a b) (← Simp.mkContext (simpTheorems := #[← getSimpTheorems])); after m!"{r}")
  g.print n

def inst (n : Expr) : Expr := .app (mkConst ``Q) n

run_meta do
  withLocalDeclD `a nat fun a => do
  let gg (x y : Expr) := mkApp2 (mkConst ``g) x y
  let id' (e : Expr) : MetaM Expr := mkAppM ``id #[e]
  -- the scopes metavariables are made in
  let idx ← mkFreshFVarId
  let scopes : List (String × (∀ {α}, (Array Expr → MetaM α) → MetaM α)) := [
    ("x", fun k => withLocalDeclD `x nat fun x => k #[x]),
    ("x y", fun k => withLocalDeclD `x nat fun x => withLocalDeclD `y nat fun y => k #[x, y]),
    ("let z", fun k => withLetDecl `z nat (nl 3) fun z => k #[z]),
    ("have z", fun k => do
      let id ← mkFreshFVarId
      withLCtx ((← getLCtx).mkLetDecl id `z nat (nl 3) true) (← getLocalInstances) (k #[.fvar id])),
    ("inst", fun k => withLocalDeclD `x nat fun x => withLocalDecl `i .instImplicit (inst x) fun _ => k #[x]),
    ("p : a = 1", fun k => do withLocalDeclD `x (← mkEq a (nl 1)) fun x => k #[x]),
    ("again Nat", fun k => do withLCtx ((← getLCtx).mkLocalDecl idx `x nat) (← getLocalInstances) (k #[.fvar idx])),
    ("again Type", fun k => do withLCtx ((← getLCtx).mkLocalDecl idx `x (mkSort 1)) (← getLocalInstances) (k #[.fvar idx])),
    ("again let", fun k => do withLCtx ((← getLCtx).mkLetDecl idx `x nat (nl 7)) (← getLocalInstances) (k #[.fvar idx]))]
  -- the scopes they are asked in
  let asked : List (String × (∀ {α}, Expr → MetaM α → MetaM α)) := [
    ("a", fun _ k => k),
    ("nothing", fun _ k => withLCtx {} #[] k),
    ("new", fun _ k => withLocalDeclD `w nat fun _ => k),
    ("other let", fun x k => match x with | .fvar id => do withLCtx ((← getLCtx).mkLetDecl id `x nat (nl 4)) (← getLocalInstances) k | _ => k),
    ("other Nat", fun x k => match x with | .fvar id => do withLCtx ((← getLCtx).mkLocalDecl id `x nat) (← getLocalInstances) k | _ => k),
    ("other Prop", fun x k => match x with | .fvar id => do withLCtx ((← getLCtx).mkLocalDecl id `x (mkSort 0)) (← getLocalInstances) k | _ => k)]
  for (sn, scope) in scopes do for (qn, q) in asked do
    -- made in the scope, and the scope's variables used there or not before the question
    for used in [false, true] do
      let (x, m, k, i, t) ← scope fun xs => do
        let x := xs[xs.size - 1]!
        let m ← mkFreshExprMVar nat
        let k ← mkFreshExprMVar (← mkArrow nat nat)
        let i ← mkFreshExprMVar (inst xs[0]!) .synthetic
        let t ← mkFreshExprMVar (mkSort 1)
        if used then
          discard <| try isDefEq (gg x (nl 1)) (gg (nl 3) (nl 1)) catch _ => pure false
          discard <| try inferType (gg x x) catch _ => pure x
          discard <| try whnf (gg x (nl 1)) catch _ => pure x
        return (xs[0]!, m, k, i, t)
      let n := s!"made in {sn}, asked in {qn}, used {used}"
      q x do
        questions s!"{n}: ?m, a" #[m] m a
        questions s!"{n}: ?m, x" #[m] m x
        questions s!"{n}: ?m, ?k a" #[m, k] m (.app k a)
        questions s!"{n}: ?m, a + x" #[m] m (gg a x)
        let r ← mkFreshExprMVar nat
        questions s!"{n}: ?r, g a ?m" #[r, m] r (gg a m)
        questions s!"{n}: ?m, g a ?r" #[r, m] m (gg a r)
        let f ← mkFreshExprMVar (← mkArrow nat nat)
        questions s!"{n}: ?f a, g a ?m" #[f, m] (.app f a) (gg a m)
        questions s!"{n}: ?k a, g a ?m" #[k, m] (.app k a) (gg a m)
        questions s!"{n}: useQ x ?i, 5" #[i] (mkApp2 (mkConst ``useQ) x i) (nl 5)
        questions s!"{n}: useQ x ?i, itself" #[i] (mkApp2 (mkConst ``useQ) x i) (mkApp2 (mkConst ``useQ) x (← mkFreshExprMVar (inst x) .synthetic))
        let w ← mkFreshExprMVar (mkApp (mkConst ``W) t) .synthetic
        questions s!"{n}: ?t, Nat" #[t, w] t nat
        questions s!"{n}: ?t, type of x" #[t, w] t (mkApp (mkConst ``W) t)
