import Lean

/-!
spec 027 FR11, FR20: before a `match` is reduced below `default`, Lean goes through the matcher's whole value (`unfoldNestedDIte`, a `Core.transform`) where that has a `dite`, as the `match`es on literals have. Each part of the
value that it hasn't come to before is a frame of the recursion, so a term that's 180 frames deep already can't be reduced at `maxRecDepth 200`. `simp_all` rewrites a `match` and its variable in turn, for ever, and
goes as many rounds as there's room for: what it says at the end has names whose numbers tell how many. (Slean kept that value and took no frame for it: `oracle goal-fuzz`, seed 1798729705997993.)

For each `match`: the lowest limit at which `reduceMatcher?`, `whnfCore` and `whnf` of it end, at each transparency, and asked once more.
-/

open Lean Meta Elab

def least (act : MetaM α) : MetaM (Option Nat) := do
  let at_ (k : Nat) := withTheReader Core.Context (fun c => { c with currRecDepth := 0, maxRecDepth := k })
  for k in [1:400] do
    let s ← saveState
    let ends ← tryCatchRuntimeEx (do discard <| at_ k act; return true) fun _ => return false
    s.restore
    if ends then return some k
  return none

def onInt (x : Int) : Int := match x with | 0 => 5 | 1 => 6 | _ => 7
def onMore (x : Nat) : Nat := match x with | 3 => 1 | 4 => 2 | 7 => 3 | 9 => 4 | 12 => 5 | 700 => 6 | _ => 7
def onString (x : String) : Nat := match x with | "a" => 1 | "b" => 2 | "cd" => 3 | _ => 4
def onChar (x : Char) : Nat := match x with | 'a' => 1 | 'b' => 2 | 'c' => 3 | _ => 4
def onTwo (x : Nat) (s : String) : Nat := match x, s with | 5, "a" => 1 | 5, _ => 2 | _, "b" => 3 | _, _ => 4
def onLists (x : List Nat) : Nat := match x with | [5] => 1 | [_, 6] => 2 | _ => 3
-- (no `dite` in these)
def onOption (x : Option Nat) : Nat := match x with | none => 1 | some 0 => 2 | some (n + 1) => n
def onPair (x : Nat × Bool) : Nat := match x with | (n, true) => n | (_, false) => 0
-- (a universe, which can be the same as another one)
def onAny.{u, v} {α : Type u} {β : Type v} (n : Nat) (a : α) (b : β) : Nat × α × β := match n with | 5 => (1, a, b) | 8 => (2, a, b) | _ => (n, a, b)

run_meta do
  let show' (what : String) (e : Expr) : MetaM Unit := do
    let mut line := s!"{what}:"
    for mode in [TransparencyMode.reducible, .instances, .default] do
      for ask in [fun e => discard <| reduceMatcher? e, fun e => discard <| whnfCore e, fun e => discard <| whnf e] do
        let first ← withTransparency mode <| least (ask e)
        let again ← withTransparency mode <| least (ask e)
        line := line ++ s!" {first.getD 0}{if again == first then "" else s!"({again})"}"
      line := line ++ ","
    IO.println line
  let of (f : Name) (us : List Level) (args : Array Expr) : MetaM Expr := do
    let some e ← withDefault <| unfoldDefinition? (mkAppN (mkConst f us) args) | throwError "{f}"
    return e
  let int := mkConst ``Int; let nat := mkConst ``Nat; let str := mkConst ``String
  withLocalDeclD `i int fun i => withLocalDeclD `n nat fun n => withLocalDeclD `s str fun s => withLocalDeclD `c (mkConst ``Char) fun c =>
   withLocalDeclD `o (mkApp (mkConst ``Option [0]) nat) fun o => withLocalDeclD `p (mkApp2 (mkConst ``Prod [0, 0]) nat (mkConst ``Bool)) fun p => do
    show' "onInt i" (← of ``onInt [] #[i])
    show' "onInt 1" (← of ``onInt [] #[mkIntLit 1])
    show' "onMore n" (← of ``onMore [] #[n])
    show' "onMore 12" (← of ``onMore [] #[mkNatLit 12])
    show' "onString s" (← of ``onString [] #[s])
    show' "onString b" (← of ``onString [] #[mkStrLit "b"])
    show' "onChar c" (← of ``onChar [] #[c])
    show' "onTwo n s" (← of ``onTwo [] #[n, s])
    show' "onTwo 5 s" (← of ``onTwo [] #[mkNatLit 5, s])
    show' "onLists [n]" (← of ``onLists [] #[← mkListLit nat [n]])
    show' "onOption o" (← of ``onOption [] #[o])
    show' "onPair p" (← of ``onPair [] #[p])
    let any (us : List Level) := do of ``onAny us #[nat, str, n, n, s]
    show' "onAny" (← any [0, 0])
    let u ← mkFreshLevelMVar; let v ← mkFreshLevelMVar
    let of_types (us : List Level) : MetaM Unit := do
      let [u, v] := us | return
      withLocalDeclD `α (mkSort (.succ u)) fun α => withLocalDeclD `β (mkSort (.succ v)) fun β => withLocalDeclD `a α fun a => withLocalDeclD `b β fun b => do
        -- (no number of a metavariable: it says how many names were taken before, and that's not what is asked here)
        show' s!"onAny at {us.map fun u => if u.isMVar then "?" else s!"{u}"}" (← of ``onAny us #[α, β, n, a, b])
    of_types [.param `u, .param `v]
    of_types [.param `u, .param `u]
    of_types [1, 2]
    of_types [1, 1]
    of_types [u, v]

def absOf (i : Int) : Int := if i < 0 then -i else i

-- a loop that ends at the limit, wherever it begins
theorem T (i j k a b : Int) (h0 : (match (-1 : Int) with | 0 => j | 1 => k | _ => (-1 : Int)) = (match (absOf i) with | 0 => (-1 : Int) | 1 => (1 : Int) | _ => (2 : Int)))
    (h1 : absOf i ≠ j) (h2 : a ≤ absOf i ∨ b < 2) : (-1 : Int) = absOf i := by simp_all
