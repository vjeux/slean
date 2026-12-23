import Lean
/-!
spec 027 FR55: one variable id, declared differently in the question's context and in the context of a metavariable
whose instance is pending. Lean looks for that instance in the metavariable's context: its declaration of the
variable, its local instances. Two classes, their variable declared in seven and six ways here and there, with a local
instance or without: 3,920 answers, one number for the ten questions of a line.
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

class Q (n : Nat) where q : Nat
def useQ (n : Nat) [Q n] : Nat := Q.q n
instance q0 : Q 0 := ⟨5⟩
instance qs (n : Nat) [Q n] : Q (n + 1) := ⟨6⟩
class T (α : Type) where t : Nat
def useT (α : Type) [T α] : Nat := T.t α
instance : T Nat := ⟨1⟩
instance [T α] : T (List α) := ⟨2⟩
class P (n : Nat) (h : n = n) where p : Nat

inductive Decl where
  | var (type : Expr) | letE (type value : Expr) | have_ (type value : Expr)
instance : Inhabited Decl := ⟨.var (mkConst ``Nat)⟩
def Decl.add (d : Decl) (id : FVarId) (l : LocalContext) : LocalContext :=
  match d with
  | .var t => l.mkLocalDecl id `x t
  | .letE t v => l.mkLetDecl id `x t v
  | .have_ t v => l.mkLetDecl id `x t v true

/-- `s` without the numbers of variables and metavariables. -/
def blur (s : String) : String := Id.run do
  let parts := ["_fvar.", "_uniq.", "_mvar.", "?m.", "?u."].foldl (init := s) fun s tag =>
    let ps := s.splitOn tag
    tag.intercalate (ps.head! :: ps.tail!.map fun p => (p.dropWhile Char.isDigit).toString)
  return parts

def Group.ask (g : Group) (n : String) (x : MetaM MessageData) : MetaM Unit := do
  let s ← saveState
  let r ← try x catch e => pure m!"throws {e.toMessageData}"
  let t ← (← addMessageContext r).toString
  s.restore
  g.add n (blur (t.replace "\n" " "))

run_meta do
  let nat := mkConst ``Nat
  let lit := mkRawNatLit
  let ty1 := mkSort 1
  let l (α : Expr) := mkApp (mkConst ``List [0]) α
  let nats : List (String × Decl) := [("var", .var nat), ("let 0", .letE nat (mkNatLit 0)), ("let 2", .letE nat (mkNatLit 2)), ("let raw 2", .letE nat (lit 2)),
    ("have 2", .have_ nat (mkNatLit 2)), ("Type", .var ty1), ("Prop", .var (mkSort 0))]
  let types : List (String × Decl) := [("var", .var ty1), ("let Nat", .letE ty1 nat), ("let List Nat", .letE ty1 (l nat)), ("let String", .letE ty1 (mkConst ``String)),
    ("have Nat", .have_ ty1 nat), ("Nat", .var nat)]
  let id ← mkFreshFVarId
  let inst ← mkFreshFVarId
  let x := mkFVar id
  let here ← getLCtx
  for (cls, use, decls) in [(``Q, ``useQ, nats), (``T, ``useT, types)] do
    let goal := mkApp (mkConst cls) x
    for (mn, md) in decls do for withInst in [false, true] do
      -- the metavariable's context, with a local instance of the goal or not
      let lm := md.add id here
      let (lm, li) := if withInst then (lm.mkLocalDecl inst `i goal .instImplicit, #[{ className := cls, fvar := mkFVar inst : LocalInstance }]) else (lm, #[])
      let i ← withLCtx lm li <| mkFreshExprMVar goal .synthetic
      for (qn, qd) in decls ++ [("nowhere", default)] do for qInst in [false, true] do
        let lq := if qn == "nowhere" then here else qd.add id here
        let (lq, lj) := if qInst then (lq.mkLocalDecl inst `j goal .instImplicit, #[{ className := cls, fvar := mkFVar inst : LocalInstance }]) else (lq, #[])
        let j ← withLCtx lq lj <| mkFreshExprMVar goal .synthetic
        let n := s!"{cls} made {mn}{if withInst then "+i" else ""}, asked {qn}{if qInst then "+j" else ""}"
        let u (m : Expr) := mkApp2 (mkConst use) x m
        let after (r : MessageData) : MetaM MessageData := return m!"{r} | {← instantiateMVars i} | {← instantiateMVars j}"
        let g : Group ← IO.mkRef (0, 7)
        withLCtx lq lj do
          g.ask s!"{n}: whnf" (do after m!"{← whnf (u i)}")
          g.ask s!"{n}: =?= 5" (do after m!"{← isDefEq (u i) (mkNatLit 5)}")
          g.ask s!"{n}: =?= 6" (do after m!"{← isDefEq (u i) (mkNatLit 6)}")
          g.ask s!"{n}: =?= 1" (do after m!"{← isDefEq (u i) (mkNatLit 1)}")
          g.ask s!"{n}: ?i ?j" (do after m!"{← isDefEq (u i) (u j)}")
          g.ask s!"{n}: ?j ?i" (do after m!"{← isDefEq (u j) (u i)}")
          g.ask s!"{n}: 5, then whnf x" (do let a ← isDefEq (u i) (mkNatLit 5); after m!"{a} {← whnf x}")
          g.ask s!"{n}: ?i 5, x =?= 2" (do let a ← isDefEq (mkApp2 (mkConst ``Prod.mk [0, 0]) nat nat) (mkApp2 (mkConst ``Prod.mk [0, 0]) nat nat); let e := mkApp2 (mkApp2 (mkConst ``Prod.mk [0, 0]) nat nat) (u i) x; let f := mkApp2 (mkApp2 (mkConst ``Prod.mk [0, 0]) nat nat) (mkNatLit 5) (mkNatLit 2); after m!"{a} {← isDefEq e f}")
          g.ask s!"{n}: simp" (do let (r, _) ← Meta.simp (← mkEq (u i) (u j)) (← Simp.mkContext (simpTheorems := #[← getSimpTheorems])); after m!"{r.expr}")
          g.ask s!"{n}: synthPending" (do let b ← Meta.synthPending i.mvarId!; after m!"{b}")
        g.print n
