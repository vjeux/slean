import Lean
open Lean Elab ConfigEval

/-! ConfigEval.foldConfigM/foldConfigsM at a generic monad (through `evalConst`, so the compiled
generic entries run rather than a specialization) against Lean: `+`/`-` items, a `(x := v)` item,
a bare atom, items under a null node, and an item `onErr` sees, at `CoreM` and at `StateT`. -/

abbrev Raw := Unit → Unit → NonScalar → NonScalar → NonScalar → Syntax → NonScalar → NonScalar → NonScalar

unsafe def getRaw (n : Name) : CoreM Raw := do
  IO.ofExcept <| (← getEnv).evalConst Raw (← getOptions) n

unsafe def fold {m : Type → Type} [Monad m] [MonadRef m] {α : Type} (f : Raw) (init : α) (cfg : Syntax)
    (k : α → ConfigItem → m α) (onErr : α → Syntax → m α) : m α :=
  unsafeCast (f () () (unsafeCast (inferInstance : Monad m)) (unsafeCast (inferInstance : MonadRef m))
    (unsafeCast init) cfg (unsafeCast k) (unsafeCast onErr))

def describe (item : ConfigItem) : String :=
  s!"{item.option.getId.eraseMacroScopes}:{item.bool?}:{item.value.getKind}"

unsafe def test : CoreM Unit := do
  let cfg ← `(Lean.Parser.Tactic.optConfig| +contextual -zeta (maxSteps := 5) +decide)
  let f ← getRaw ``foldConfigM
  let k := fun (acc : List String) item => (return acc ++ [describe item] : CoreM _)
  let onErr := fun (acc : List String) (stx : Syntax) => (return acc ++ [s!"err {stx.getKind}"] : CoreM _)
  IO.println (← fold f ([] : List String) cfg.raw k onErr)
  -- a node the interpreter rejects goes to onErr
  let bad := Syntax.node .none `foo #[Syntax.atom .none "?", Syntax.atom .none "x", Syntax.atom .none "y"]
  IO.println (← fold f ([] : List String) (mkNullNode #[cfg.raw, bad]) k onErr)
  -- a bare atom
  IO.println (← fold f ([] : List String) (Syntax.atom .none "simp.arith") k onErr)
  -- foldConfigsM over an array
  let g : Unit → Unit → NonScalar → NonScalar → NonScalar → Array Syntax → NonScalar → NonScalar → NonScalar ←
    IO.ofExcept <| (← getEnv).evalConst _ (← getOptions) ``foldConfigsM
  let r : CoreM (List String) := unsafeCast (g () () (unsafeCast (inferInstance : Monad CoreM))
    (unsafeCast (inferInstance : MonadRef CoreM)) (unsafeCast ([] : List String)) #[cfg.raw, bad, Syntax.atom .none "x"]
    (unsafeCast k) (unsafeCast onErr))
  IO.println (← r)
  -- at StateT
  let (r, n) ← (fold (m := StateT Nat CoreM) f (0 : Nat) cfg.raw (fun acc _ => do modify (· + 1); return acc + 10)
    (fun acc _ => return acc)).run 100
  IO.println s!"{r} {n}"

#eval test
