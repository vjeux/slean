import Lean
/-!
spec 023 FR79: what's traced where a limit ends a step, met at every place of a type class search, of `mkAppM` and of a node's own
text: an instance's `apply` says what its first unification assigned, `mkAppM` why it failed, a goal which limit it was, and a node
whose text a limit ends keeps its own answer. And an answer's `resume` says the types as they were before the answer.
-/
open Lean Meta

class Out (a : outParam Type) (b : Type) where
  x : Nat
class Needs (b : Type) where
  y : Nat
class Two (a : outParam Type) (b : outParam Type) (c : Type) where
  z : Nat
instance : Out Bool Nat := ⟨1⟩
instance : Out Unit Bool := ⟨3⟩
instance [Out a b] : Needs b := ⟨2⟩
instance [Out a c] [Out b a] : Two a b c := ⟨3⟩
instance [Two a b c] : Needs (List c) := ⟨4⟩

inductive N where
  | z
  | s (n : N)
class Dp (a : outParam Type) (n : N) where
  d : Nat
class Un (n : N) where
  u : Nat
instance {n : N} : Dp Unit (.s (.s (.s (.s (.s (.s (.s (.s n)))))))) := ⟨1⟩
instance [Dp a n] : Un n := ⟨2⟩
instance [Dp a n] [Un n] : Un (.s n) := ⟨3⟩

class Cl (a : Type) where
  op : a → a
instance : Cl Nat := ⟨Nat.succ⟩
abbrev A0 (a : Type) := Cl a
abbrev A1 (a : Type) := A0 a
abbrev A2 (a : Type) := A1 a
abbrev A3 (a : Type) := A2 a
abbrev A4 (a : Type) := A3 a
abbrev A5 (a : Type) := A4 a
abbrev A6 (a : Type) := A5 a
class Foo (a : Type) where
  f : Nat
instance [A6 a] : Foo a := ⟨1⟩
def useFoo {a : Type} [Foo a] (x : a) : a := x
class Big (a : Type) where
  b : a
instance : Big Nat := ⟨1⟩
instance [Big a] [Big b] : Big (a × b) := ⟨(Big.b, Big.b)⟩
instance [Big a] : Big (List a) := ⟨[Big.b]⟩
def useBig {a : Type} [Big a] (x : a) : a × a := (x, Big.b)

/-- What `k` traces in these classes, with `left` calls left until `maxRecDepth`. -/
def shown (what : String) (classes : List Name) (k : MetaM Unit) (left : Option Nat := none) (values := true) : MetaM Unit :=
  withoutModifyingState do
    resetTraceState
    withOptions (fun o => classes.foldl (fun o c => o.setBool (`trace ++ c) true) (o.setBool `pp.instantiateMVars values)) do
      let k := match left with
        | some left => withTheReader Core.Context (fun c => { c with currRecDepth := c.maxRecDepth - left }) k
        | none => k
      let within := left.elim "" (s!" within {·}")
      tryCatchRuntimeEx (do k; IO.println s!"## {what}{within}") fun e => do
        IO.println s!"## {what}{within}: {← e.toMessageData.toString}"
      for t in ← getTraces do IO.println (← t.msg.toString)
    resetTraceState

run_meta do
  let nat := mkConst ``Nat
  let list a := mkApp (mkConst ``List [0]) a
  let m ← mkFreshExprMVar (mkSort 1) (userName := `m)
  let c := `Meta.synthInstance
  let num (n : Nat) := (List.range n).foldl (fun e _ => mkApp (mkConst ``N.s) e) (mkConst ``N.z)
  for (g, most) in [(mkApp2 (mkConst ``Dp) m (num 8), 14), (mkApp (mkConst ``Un) (num 9), 20)] do
    for left in [0:most] do
      shown s!"{← ppExpr g}" [c, c ++ `apply] (left := left) do discard <| synthInstance? g
  for g in [mkApp (mkConst ``Foo) nat, mkApp (mkConst ``Foo) m] do
    for left in [0:26] do
      shown s!"{← ppExpr g}" [c] (left := left) do discard <| synthInstance? g
  for values in [true, false] do
    shown s!"resume, values {values}" [c, c ++ `resume] (values := values) do
      discard <| synthInstance? (mkApp (mkConst ``Needs) (list nat))
  let a := `Meta.appBuilder
  withLocalDeclD `x nat fun x => do
    for left in [0:26] do
      shown "useFoo" [a, a ++ `error, a ++ `result, c] (left := left) do discard <| mkAppM ``useFoo #[x]
  withLocalDeclD `x (mkApp2 (mkConst ``Prod [0, 0]) (list (list nat)) (list nat)) fun x => do
    for left in [0:44] do
      shown "useBig" [a, a ++ `error] (left := left) do discard <| mkAppOptM ``useBig #[none, none, some x]
