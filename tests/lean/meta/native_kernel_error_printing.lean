import Lean

/-!
spec 027 FR20: a kernel error's terms are printed in the environment the error carries, which has no
realization context: `g ax 3`, whose function has a function type once a recursion on an equation is
reduced, asks there for the argument information of an imported constant (`Eq`), which throws, and
the printer goes on without it. Each kind of error, from a declaration and from the
kernel's functions, as text and as the editor shows it, then one that `addDecl` logs. The output is reference Lean's.
-/

open Lean Meta

def f (n : Nat) : Nat := n
/-- `Nat → Nat`, by a recursion on an equation. -/
def T (h : f 1 = 1) : Type := Eq.rec (motive := fun (_ : Nat) (_ : f 1 = _) => Type) (Nat → Nat) h
axiom ax : f 1 = 1
axiom g (h : f 1 = 1) : T h
def pair : Nat × Nat := (1, 2)

def nat := mkConst ``Nat
def odd := mkApp2 (mkConst ``g) (mkConst ``ax) (mkRawNatLit 3)
def boolTrue := mkConst ``Bool.true

/-- A message as text, and as the editor gets it. -/
def show' (what : String) (msg : MessageData) : MetaM Unit := do
  let msg ← addMessageContext msg
  let text ← msg.toString
  let inEditor := (← Widget.msgToInteractive msg false).stripTags
  IO.println s!"{what}: {text}"
  unless inEditor.trimAscii == text.trimAscii do IO.println s!"  in the editor: {inEditor}"

def tryAdd (what : String) (d : Declaration) : MetaM Unit := do
  match (← getEnv).addDeclCore 0 1000 d none with
  | .ok _ => IO.println s!"{what}: accepted"
  | .error e => show' what (e.toMessageData {})

def defn (n : Name) (type value : Expr) : Declaration :=
  .defnDecl { name := n, levelParams := [], type, value, hints := .abbrev, safety := .safe }

run_meta do
  let same := mkApp3 (mkConst ``Eq [1]) nat odd odd
  tryAdd "type expected" (defn `a odd odd)
  tryAdd "type mismatch" (defn `a (mkConst ``Bool) odd)
  tryAdd "type mismatch, a proposition" (defn `a same odd)
  tryAdd "application type mismatch" (defn `a nat (mkApp (mkConst ``Nat.succ) (mkApp2 (mkConst ``g) boolTrue odd)))
  tryAdd "application type mismatch, outside" (defn `a nat (mkApp3 (mkConst ``ite [1]) nat odd odd))
  tryAdd "function expected" (defn `a nat (mkApp odd odd))
  tryAdd "let type mismatch" (defn `a nat (mkLet `x (mkConst ``Bool) odd (mkRawNatLit 0)))
  tryAdd "invalid projection" (defn `a nat (mkProj ``Prod 5 (mkApp4 (mkConst ``Prod.mk [0, 0]) nat nat odd odd)))
  tryAdd "projection of a number" (defn `a nat (mkProj ``Prod 0 odd))
  tryAdd "unknown constant" (defn `a nat (mkApp2 (mkConst `nothing) odd odd))
  tryAdd "already declared" (defn ``f nat odd)
  tryAdd "free variable" (defn `a nat (mkApp2 (mkConst ``Nat.add) odd (mkFVar ⟨`x⟩)))
  tryAdd "metavariable" (defn `a nat (mkApp2 (mkConst ``Nat.add) odd (mkMVar ⟨`m⟩)))
  tryAdd "theorem not a proposition"
    (.thmDecl { name := `a, levelParams := [], type := mkApp4 (mkConst ``ite [1]) (mkSort 1) same same nat, value := odd })
  tryAdd "theorem of a type" (.thmDecl { name := `a, levelParams := [], type := nat, value := odd })

run_meta do
  let env ← getEnv
  let kernel (what : String) (r : Except Kernel.Exception MessageData) : MetaM Unit :=
    match r with
    | .ok m => show' what m
    | .error e => show' what (e.toMessageData {})
  kernel "check" <| (toMessageData ·) <$> Kernel.check env {} (mkApp odd odd)
  kernel "check, well typed" <| (toMessageData ·) <$> Kernel.check env {} odd
  kernel "whnf" <| (toMessageData ·) <$> Kernel.whnf env {} (mkApp (mkConst ``T) (mkConst ``ax))
  kernel "isDefEq" <| (toMessageData ·) <$> Kernel.isDefEq env {} (mkApp odd odd) (mkApp odd (mkRawNatLit 0))

run_meta addDecl (defn `logged nat (mkApp2 (mkConst ``Nat.add) odd (mkApp odd odd)))
