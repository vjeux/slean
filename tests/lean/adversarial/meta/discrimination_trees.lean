import Lean
/-!
Adversarial meta test (spec 040 FR92, spec 023 FR1): discrimination trees. `simp`, instances, `ext`, `grind` and
unification hints ask them which entries may match a term, and the answer's order decides who is
tried first. Every pattern below goes into one tree, under several reducibilities, and every term is
asked of it by `getMatch`, `getMatchWithExtra`, `getUnify` and `getAllMatches`' kin: metavariables,
literals of every size, offsets, `Nat.succ` against `+ 1`, arrows and foralls, lambdas and eta,
projections and structure instances, `fun_prop`-like partial applications, reducible heads, `no_index`,
instances and proofs that are not keys, duplicates, and metadata.
-/
open Lean Meta Elab Command Term

namespace Tr
@[reducible] def red (n : Nat) := n + 1
def dflt (n : Nat) := n + 1
@[irreducible] def irr (n : Nat) := n + 1
instance instMine : Add (Fin 3) := ⟨fun a _ => a⟩
structure S where (x : Nat) (f : Nat → Nat)
abbrev Al := Nat
class C (α : Type) where c : α
opaque P : Nat → Prop
opaque R {α : Type} : α → α → Prop
opaque h : (Nat → Nat) → Nat
opaque k : Nat → Nat → Nat
end Tr
open Tr

/-- A term with `_`s as metavariables, closed over nothing. -/
def term (stx : TSyntax `term) : TermElabM Expr := do
  let e ← withoutErrToSorry (elabTerm stx none)
  try synthesizeSyntheticMVars (postpone := .yes) catch _ => pure ()
  instantiateMVars e

/-- The patterns, each inserted under its place in the list. -/
def patterns : TermElabM (Array (TSyntax `term)) := do return #[
  ← `(_), ← `(_ + _), ← `((_ : Nat) + 0), ← `((_ : Nat) + 1), ← `(Nat.succ _), ← `(0 + (_ : Nat)), ← `((2 : Nat)), ← `((2 : Int)),
  ← `((18446744073709551616 : Nat)), ← `(red _), ← `(dflt _), ← `(irr _), ← `(Tr.k _ _), ← `(Tr.k 0 _), ← `(Tr.k _ 0), ← `(Tr.k 0 0),
  ← `(Tr.P _), ← `(Tr.P (_ + 1)), ← `(Tr.R (_ : Nat) _), ← `(@Tr.R _ _ _), ← `(Tr.R (_ : List _) _), ← `(Tr.R [] _), ← `(Tr.R [_] [_, _]),
  ← `(Tr.h fun x => x), ← `(Tr.h fun _ => 0), ← `(Tr.h fun x => x + 1), ← `(Tr.h Nat.succ), ← `(Tr.h (Tr.k _)), ← `(Tr.h fun x => Tr.k x _), ← `(Tr.h _),
  ← `(∀ _ : Nat, _), ← `((_ : Prop) → _), ← `(Nat → Nat), ← `(∀ x : Nat, x = x), ← `((_ : S).x), ← `(S.x _), ← `(S.mk _ _), ← `(({ x := 1, f := _ } : S).x),
  ← `((_ : Nat × Nat).1), ← `((_, _)), ← `((_ : List _) ++ _), ← `(List.map _ _), ← `(List.map (fun x => x) _), ← `(fun x : Nat => x), ← `(fun x : Nat => _),
  ← `((_ : Nat) = _), ← `(_ = (0 : Nat)), ← `(¬ _), ← `(_ ∧ _), ← `(True), ← `(Type), ← `(Sort _), ← `(Prop), ← `("a"), ← `('a'), ← `((3.5 : Float)),
  ← `((_ : Fin 3) + _), ← `((1 : Fin 3)), ← `(@Tr.C.c _ ?i), ← `(@Tr.C.c Nat ?i), ← `(if _ then (_ : Nat) else _), ← `(no_index (Tr.k 5 5)), ← `(Tr.k (no_index 7) 7),
  ← `(max (_ : Nat) _), ← `((_ : Nat) - _), ← `(Nat.add _ _), ← `(HAdd.hAdd (α := Nat) _ _), ← `((_ : Al)), ← `(Tr.P (_ : Al)), ← `((_ : Nat) ∣ _), ← `(Nat.lt _ _), ← `((_ : Nat) < _)]

def terms : TermElabM (Array (TSyntax `term)) := do return #[
  ← `((5 : Nat)), ← `((2 : Nat)), ← `(Nat.succ 1), ← `(1 + 1), ← `((18446744073709551615 + 1 : Nat)), ← `(18446744073709551616), ← `((2 : Int)), ← `(fun a : Nat => a + 0),
  ← `(∀ a : Nat, a + 0 = a), ← `(∀ a b : Nat, a + b = b + a), ← `(red 3), ← `(dflt 3), ← `(irr 3), ← `(Tr.P 0), ← `(Tr.P 1), ← `(Tr.P (red 0)), ← `(Tr.P (Nat.succ 4)), ← `(Tr.P (dflt 4)),
  ← `(Tr.k 0 0), ← `(Tr.k 0 1), ← `(Tr.k 1 0), ← `(Tr.k (0 + 0) 0), ← `(Tr.k 5 5), ← `(Tr.k 7 7), ← `(Tr.R 1 2), ← `(Tr.R [1] [2, 3]), ← `(Tr.R ([] : List Nat) []), ← `(Tr.R "a" "b"),
  ← `(Tr.h fun x => x), ← `(Tr.h id), ← `(Tr.h fun _ => 0), ← `(Tr.h fun x => x + 1), ← `(Tr.h Nat.succ), ← `(Tr.h fun x => Nat.succ x), ← `(Tr.h (Tr.k 3)), ← `(Tr.h fun x => Tr.k 3 x), ← `(Tr.h fun x => Tr.k x 3),
  ← `(Nat → Nat), ← `(Nat → Bool), ← `(True → False), ← `(∀ p : Prop, p → p), ← `(∀ x : Nat, x = x), ← `((S.mk 1 id).x), ← `(S.mk 1 id), ← `(fun s : S => s.x), ← `((1, 2).1), ← `((1, 2)),
  ← `([1] ++ [2]), ← `(List.map (fun x => x) [1]), ← `(List.map (· + 1) [1]), ← `(fun x : Nat => x), ← `(fun x : Nat => x + 1), ← `(1 = 0), ← `(¬ (1 = 0)), ← `((1 = 0) → False), ← `(1 ≠ 0), ← `(True ∧ True), ← `(True),
  ← `(Type), ← `(Type 1), ← `(Prop), ← `("a"), ← `("b"), ← `('a'), ← `((3.5 : Float)), ← `((1 : Fin 3) + 2), ← `((1 : Fin 3)), ← `(if 1 = 1 then 2 else 3), ← `(max 1 2), ← `(5 - 3), ← `(Nat.add 1 2),
  ← `((3 : Al)), ← `(Tr.P (3 : Al)), ← `(2 ∣ 4), ← `(Nat.lt 1 2), ← `(1 < 2), ← `(2 > 1), ← `(let x := 5; x + 1), ← `((fun x => x + 1) 5), ← `(id 5), ← `((_ : Nat)), ← `(Tr.k _ 0), ← `(Tr.P _)]

run_cmd liftTermElabM do
  let ps ← patterns
  for (mode, m) in [("reducible", TransparencyMode.reducible), ("instances", .instances)] do
    let mut tree : DiscrTree Nat := {}
    let mut keys := #[]
    for i in [0:ps.size] do
      let some p := ps[i]? | continue
      let ks ← withoutModifyingState do
        let e ← term p
        withTransparency m (DiscrTree.mkPath e)
      tree := tree.insertKeyValue ks i
      -- The same entry again is one entry.
      tree := tree.insertKeyValue ks i
      if mode == "reducible" then keys := keys.push m!"{i}: {p}  {ks.map (·.format)}"
    if mode == "reducible" then logInfo (.joinSep keys.toList "\n")
    let entries : Nat := tree.fold (init := 0) fun n _ _ => n + 1
    let mut out := #[m!"{mode}: {tree.size} keys at the root, {entries} entries"]
    for t in ← terms do
      let line ← withoutModifyingState do
        let e ← term t
        withTransparency m do
          let found ← tree.getMatch e
          let extra ← tree.getMatchWithExtra e
          let unify ← tree.getUnify e
          return m!"{t}: match {found}, extra {extra.filter (·.2 != 0)}, unify {unify}"
      out := out.push line
    logInfo (.joinSep out.toList "\n")

/-! The same through what uses them: the order in which `simp` and instances are found. -/

axiom a1 (n : Nat) : k n 0 = n
axiom a2 (n : Nat) : k 0 n = n
axiom a3 (n m : Nat) : k n m = k m n
axiom a4 : k 0 0 = 0
run_cmd liftTermElabM do
  let mut thms : SimpTheorems := {}
  for (n, prio) in [(``a1, 1000), (``a2, 1000), (``a3, 500), (``a4, 1000), (``a1, 2000)] do thms ← thms.addConst n (prio := prio)
  for t in [← `(k 0 0), ← `(k 1 0), ← `(k 0 1), ← `(k 1 2)] do
    let e ← term t
    let found ← thms.post.getMatchWithExtra e
    logInfo m!"{t}: {found.map fun (t, n) => (t.origin.key, t.priority, n)}"
instance c1 : C Nat := ⟨1⟩
instance (priority := low) c2 (α : Type) [Inhabited α] : C α := ⟨default⟩
instance c3 : C (List Nat) := ⟨[]⟩
instance c4 (α : Type) : C (List α) := ⟨[]⟩
instance c5 : C Al := ⟨2⟩
run_cmd liftTermElabM do
  for t in [← `(C Nat), ← `(C Al), ← `(C (List Nat)), ← `(C (List Bool)), ← `(C Bool), ← `(C (Nat × Nat))] do
    let e ← term t
    logInfo m!"{t}: {(← SynthInstance.getInstances e).map (·.val)}"
