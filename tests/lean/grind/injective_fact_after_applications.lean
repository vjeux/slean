-- Regression test for spec 027 FR26 / Lean/Meta/Tactic/Grind/PropagateInj.lean:41 (`initInjFn`):
-- a `Function.Injective f` fact that becomes true after applications `f a` are already in the
-- E-graph must add `f⁻¹ (f a) = a` for each of them. The applications are recorded in the
-- flat-arena `appMap`; `initInjFn` once read the goal state's own `appMap`, which stays empty,
-- so these goals failed when the fact came after the applications (an E-matched instance, or a
-- hypothesis listed after them).

structure Emb (α β : Type) where
  toFun : α → β
  inj' : Function.Injective toFun

instance : CoeFun (Emb α β) (fun _ => α → β) := ⟨Emb.toFun⟩

@[grind! .] theorem Emb.injective {α β : Type} (f : Emb α β) : Function.Injective f := f.inj'

example {X Y : Type} (h : Emb Y X) (x : X) (y z : Y)
    (h1 : x = h y) (h2 : x = h z) (h3 : y ≠ z) : False := by
  grind

example {X Y : Type} (f : Y → X) (x : X) (y z : Y)
    (h1 : x = f y) (h2 : x = f z) (hi : Function.Injective f) (h3 : y ≠ z) : False := by
  grind
