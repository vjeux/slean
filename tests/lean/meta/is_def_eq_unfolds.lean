import Lean
open Lean Meta
set_option Elab.async false
/-!
spec 023 FR79: a line for each definition that `isDefEq` unfolds and goes on with: on the left, on the right or on both, by the heads,
their heights, what is reducible and what is a projection; and none where nothing unfolds.
-/
def a (n : Nat) : Nat := n + 1
def b (n : Nat) : Nat := a n
def c (n : Nat) : Nat := n + 1
def f : Nat → Nat
  | 0 => 0
  | n + 1 => f n
abbrev r (n : Nat) : Nat := a n
def pairOf (n : Nat) : Nat × Nat := (n, n)
class Pw (α : Type) where
  pw : α → Nat → α
def npw (x n : Nat) : Nat := x + n
instance : Pw Nat := ⟨npw⟩
structure Fn where
  g : Nat → Nat
def Fn.apply (x : Fn) (n : Nat) : Nat := x.g n
def u.{v} : Type (v + 1) := Type v
def w.{v} : Type (v + 1) := u.{v}
@[irreducible] def ir (n : Nat) : Nat := n
def two (n : Nat) (_ : Nat) : Nat := n
def one (n : Nat) : Nat := two n 0
def big (n : Nat) : Nat := b (b (b n))
run_meta
  let classes := [`Meta.isDefEq.delta.unfoldLeft, `Meta.isDefEq.delta.unfoldRight, `Meta.isDefEq.delta.unfoldLeftRight, `Meta.isDefEq.delta]
  let o := classes.foldl (fun (o : Options) c => o.set (`trace ++ c) true) (← getOptions)
  let nat := mkConst ``Nat
  let ask (what : String) (t s : Expr) (tr := TransparencyMode.default) : MetaM Unit := do
    let before ← getTraces
    modifyTraceState fun s => { s with traces := {} }
    let r ← withOptions (fun _ => o) <| withTransparency tr do
      try return s!"{← isDefEq t s}" catch ex => return s!"throws {← ex.toMessageData.toString}"
    IO.println s!"## {what}: {r}"
    for t in (← getTraces) do IO.println (← t.msg.toString)
    modifyTraceState fun s => { s with traces := before }
  let ap (n : Name) (xs : Array Expr) := mkAppN (mkConst n) xs
  withLocalDeclD `x nat fun x => withLocalDeclD `y nat fun y => do
    ask "other heads" (ap ``b #[x]) (ap ``c #[x])
    ask "the same, turned" (ap ``c #[x]) (ap ``b #[x])
    ask "neither unfolds" (ap ``f #[x]) (ap ``f #[y])
    ask "only the left one" (ap ``f #[mkNatSucc x]) (ap ``f #[y])
    ask "only the right one" (ap ``f #[y]) (ap ``f #[mkNatSucc x])
    ask "both, one head" (ap ``a #[x]) (ap ``a #[y])
    ask "a reducible one" (ap ``r #[x]) (ap ``c #[x])
    ask "a reducible one on the right" (ap ``c #[x]) (ap ``r #[x])
    ask "an irreducible one" (ap ``ir #[x]) (ap ``c #[x])
    ask "an irreducible one, all" (ap ``ir #[x]) (ap ``c #[y]) .all
    ask "other heights" (ap ``big #[x]) (ap ``a #[x])
    ask "other heights, turned" (ap ``a #[y]) (ap ``big #[x])
    ask "an argument more" (ap ``one #[x]) (ap ``two #[x, mkNatLit 0])
    ask "a class's function" (mkAppN (mkConst ``Pw.pw) #[nat, mkConst ``instPwNat, x, y]) (ap ``npw #[x, y])
    ask "the same, turned" (ap ``npw #[x, y]) (mkAppN (mkConst ``Pw.pw) #[nat, mkConst ``instPwNat, x, y])
    ask "a class's function and another" (mkAppN (mkConst ``Pw.pw) #[nat, mkConst ``instPwNat, x, y]) (ap ``c #[x])
    withLocalDeclD `s (mkConst ``Fn) fun s => do
      ask "a projection function" (ap ``Fn.g #[s, x]) (ap ``c #[x])
      ask "the same, turned" (ap ``c #[x]) (ap ``Fn.g #[s, x])
      ask "one that's unfolded" (ap ``Fn.apply #[s, x]) (ap ``Fn.g #[s, x])
      ask "a pair's part" (mkAppN (mkConst ``Prod.fst [0, 0]) #[nat, nat, ap ``pairOf #[x]]) (ap ``one #[x])
    let m ← mkFreshExprMVar nat
    ask "with a hole" (ap ``big #[m]) (ap ``c #[x])
    let m ← mkFreshExprMVar nat
    ask "with a hole, turned" (ap ``c #[x]) (ap ``one #[m])
    ask "reducible alone" (ap ``r #[x]) (ap ``c #[x]) .reducible
    ask "a variable" (ap ``one #[x]) x
    ask "a variable, turned" x (ap ``one #[x])
  let l ← mkFreshLevelMVar
  ask "constants" (mkConst ``u [1]) (mkConst ``w [1])
  ask "one constant, other levels" (mkConst ``u [1]) (mkConst ``u [2])
  ask "one constant, a level's hole" (mkConst ``w [l]) (mkConst ``w [2])
