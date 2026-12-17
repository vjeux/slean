/-!
Lambda lifting's name counter (spec 023 FR69). `f2`'s first lambda is the same auxiliary declaration
as `f1`'s, so `cacheAuxDecl` answers `alreadyCached` and `f2._lam_0` is never saved. Each new
auxiliary declaration rebuilds `LambdaLifting.State` with `nextIdx` back at 0, so the third lambda
is named `f2._lam_0` again, after `f2._lam_1`.
-/
@[noinline] def app (g : Nat → Nat) (x : Nat) : Nat := g x
def f1 (k : Nat) : Nat := app (fun y => y + k) 1
def f2 (k : Nat) : Nat := app (fun y => y + k) 1 + app (fun y => y * k) 2 + app (fun y => y - k) 3
