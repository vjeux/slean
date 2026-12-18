/-!
spec 027 FR18: the native `simp` (Step 4a) gives Meta's result. A file elaborated in a child
process with `SLEAN_DEBUG=simp-shadow` reports no `Simp.main` call whose native result (the
expression and the proof) differs from Meta's: rewriting with global theorems and hypotheses at
the default methods (`rewritePre`/`rewritePost`, priorities, `Eq.trans` of the steps), congruence
through applications (`congrArg`/`congrFun` and their fusions) and under `∀` (`simpForall`: `forall_congr`; an arrow by `simpArrow`'s `implies_congr`) and
under `fun` (`simpLambda`:
`funext` by `mkAppM`, whose metavariables take names), `dsimp` at the arguments the
other arguments depend on (each binder of a dependent type opens a variable: `withLocalDecl`), a
structure projection of a constructor (`reduceProjFn?`), a `@[congr]` theorem (`trySimpCongrTheorem?`: `ite_congr`'s
hypotheses under their binders, a user's with a `∀`), an automatically generated congruence theorem the
environment has (`ite.congr_simp`: a `Decidable` instance as `subsingletonInst`), an auxiliary recursor on a
constructor (`reduceRecMatcher?`: `PSigma.casesOn` unfolded, its recursor reduced), a constant to
unfold alone (`unfoldPartialApp`: its value), a `fun` of two binders applied
(`reduceStep`'s `betaRev`: each argument to its own binder), the cache found by a term under
other binder names (`Expr.eqv` keys: the cached result keeps its own names), a definition to unfold
(`unfoldDeclToUnfold?`: `unfoldDefinitionAny?`, a partial application left alone; smart
unfolding's match at the call's reducible transparency, so `List.map f []` under a `@[simp] def`
is rewritten by `List.map_nil` first), a
theorem whose instance argument its left-hand side leaves unassigned (`synthesizeArgs`'s
`trySynthInstance` at the goal's local instances, spec 020 FR10), and a bubble sort by
rewriting. (The reference prints no shadow count.)
-/

def dir : System.FilePath := "simp_shadow_agree_dir"

def src : String := "
example (a b : Nat) (h : a = b) : a + 0 = b := by simp [h]

example (xs : List Nat) : (xs ++ []).length = xs.length := by simp

example (a : Nat) : a * 1 + 0 = a := by simp

example (f : Nat → Nat) (a : Nat) (h : ∀ x, f x = x) : f (f a) = a := by simp [h]

example (a b c : Nat) : a + b + c = a + (b + c) := by simp only [Nat.add_assoc]

structure P where
  x : Nat
  y : Nat

example (a b : Nat) : (P.mk a b).x = a := by simp only

def dbl (n : Nat) : Nat := n + n

example (a : Nat) (h : a + a = 4) : dbl a = 4 := by simp only [dbl, h]

@[simp] def allPos : List Nat → Prop
  | [] => True
  | x :: xs => 0 < x ∧ allPos xs

example (f : Nat → Nat) : allPos (List.map f []) ↔ True := by simp

example (a b : Nat) (h : a + 2 * b = 0) : (fun x y => x + 2 * y) a b = 0 := by simp only [h]

example (f : Nat → Nat) (h : ∀ x, f x = x) : ∀ x : Nat, f (f x) = x := by
  simp only [h]
  exact fun _ => trivial

example (a b : Prop) (hb : b) : a → b ∧ True := by
  simp only [and_true]
  exact fun _ => hb

example (n m : Nat) (h : n < n.succ) :
    (PSigma.casesOn (motive := fun _ => Nat) (⟨n, m⟩ : (_ : Nat) ×' Nat) fun a _ => a) < n.succ := by
  simp only [h]

example (a b : Nat) (p : Prop) [Decidable p] : (if p then a + 0 else b) = (if p then a else b) := by
  simp

def foo (n : Nat) (f : Nat → Nat) : Nat := f n

@[congr] theorem foo_congr {n m : Nat} {f g : Nat → Nat} (h₁ : n = m) (h₂ : ∀ x, f x = g x) :
    foo n f = foo m g := by subst h₁; simp [foo, h₂]

example (a : Nat) : foo (a + 0) (fun x => x + 0) = foo a (fun x => x) := by simp

def incr : Nat → Nat := fun x => x + 1

example : incr = fun x => x + 1 := by
  simp (config := { unfoldPartialApp := true }) only [incr]

example {m : Type → Type} [Monad m] [LawfulMonad m] (f : Nat → Nat → m Nat) (x : Nat)
    (l : List Nat) (mb : m Nat)
    (ih : ∀ mb : m Nat, (mb >>= fun b => List.foldlM f b l) =
      List.foldl (fun mb a => mb >>= fun b => f b a) mb l) :
    (mb >>= fun b => List.foldlM f b (x :: l)) =
      List.foldl (fun mb a => mb >>= fun b => f b a) mb (x :: l) := by
  simp only [List.foldlM, List.foldl, ← ih, bind_assoc]

example (f : (Nat → Nat) → Nat) (h : dbl = fun n => 2 * n) : f dbl = f (fun n => 2 * n) := by
  simp only [h]

example (v : Fin 3 → Nat) (h : ∀ i, v i = 0) : v 0 + v 1 = 0 := by simp only [h]

example (f : (Nat → Nat → Nat) → Nat) (g : Nat → Nat) (h : ∀ x, g x = x) :
    f (fun x y => g x + g y) = f (fun x y => x + y) := by
  simp only [h]

class Foo (α : Type) where
  foo : α → α

def bar {α : Type} (x : α) : α := x

axiom bar_eq {α : Type} [Foo α] (x : α) : bar x = Foo.foo x

example {α : Type} [Foo α] (x : α) : bar x = Foo.foo x := by simp only [bar_eq]

namespace BubbleSort

inductive V where | a | b
open V

axiom L : Type
axiom N : Type
axiom z : N
axiom s : N → N
axiom nil : L
axiom f : V → L → L
axiom iter : N → (L → L) → (L → L)

axiom swap {xs : L} : f b (f a xs) = f a (f b xs)
axiom iter_zero {g : L → L} {x : L} : iter z g x = g x
axiom iter_succ {i : N} {g : L → L} {x : L} : iter (s i) g x = iter i g (iter i g x)

noncomputable def steps : N := s (s (s z))

theorem sorted :
    iter steps (f b) (iter steps (f a) nil) = iter steps (f a) (iter steps (f b) nil) := by
  simp only [swap, iter_zero, iter_succ, steps]

end BubbleSort
"

/-- The simp shadow's count on standard error, when it reports a differing call. -/
def differing (err : String) : List String :=
  (err.splitOn "\n").filter fun l =>
    (l.splitOn "simp-shadow: ").length > 1 && !((l.splitOn "differ 0,").length > 1)

#eval show IO Unit from do
  IO.FS.createDirAll dir
  let file := dir / "Agree.lean"
  IO.FS.writeFile file src
  let out ← IO.Process.output {
    cmd := (← IO.appPath).toString
    args := #[file.toString]
    env := #[("SLEAN_DEBUG", some "simp-shadow")]
  }
  IO.print s!"exit {out.exitCode}\n{out.stdout}"
  match differing out.stderr with
  | [] => IO.println "no differing simp"
  | ls => IO.println s!"differing simp:\n{String.intercalate "\n" ls}"
