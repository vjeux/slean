import Lean
open Lean
def nat := mkConst ``Nat
def k : Kernel.Exception → String | .other m => s!"other {m}" | .funExpected .. => "funExpected" | .appTypeMismatch .. => "app" | .invalidProj .. => "proj" | _ => "another"
run_meta do
  let env ← getEnv
  let m := mkMVar ⟨`m⟩; let m' := mkMVar ⟨`m'⟩
  let succ := mkConst ``Nat.succ
  let f := mkLambda `x .default nat (mkApp succ (.bvar 0))
  for (l, a, b) in [("m m", m, m), ("m n", m, m'), ("m nat", m, nat), ("nat m", nat, m), ("succ m, succ m", mkApp succ m, mkApp succ m), ("succ m, succ n", mkApp succ m, mkApp succ m'), ("succ m, 1", mkApp succ m, mkRawNatLit 1), ("f m, succ m", mkApp f m, mkApp succ m),
      ("m 1, m 2", mkApp m (mkRawNatLit 1), mkApp m (mkRawNatLit 2)), ("m 1, m 1", mkApp m (mkRawNatLit 1), mkApp m (mkRawNatLit 1)), ("sort", mkSort (.mvar ⟨`l⟩), mkSort (.mvar ⟨`l⟩)), ("sort'", mkSort (.mvar ⟨`l⟩), mkSort (.mvar ⟨`l'⟩)), ("sort max", mkSort (.max (.mvar ⟨`l⟩) .zero), mkSort (.mvar ⟨`l⟩)),
      ("#0 #0", .bvar 0, .bvar 0), ("#0 #1", .bvar 0, .bvar 1), ("nat #0", nat, .bvar 0), ("succ #0 succ #0", mkApp succ (.bvar 0), mkApp succ (.bvar 0)), ("f #0, succ #0", mkApp f (.bvar 0), mkApp succ (.bvar 0)), ("fun, #1", mkLambda `x .default nat (.bvar 1), mkLambda `x .default nat (.bvar 1)), ("fun, #1 #2", mkLambda `x .default nat (.bvar 1), mkLambda `x .default nat (.bvar 2)), ("(fun x => fun y => x) #0", mkApp (mkLambda `x .default nat (mkLambda `y .default nat (.bvar 1))) (.bvar 0), mkLambda `y .default nat (.bvar 1)), ("bad", mkApp succ (mkApp (mkRawNatLit 1) (.bvar 0)), nat)] do
    let s := fun (r : Except Kernel.Exception Expr) => match r with | .ok e => toString e | .error x => k x
    IO.println s!"{l}: {match Kernel.isDefEq env {} a b with | .ok b => toString b | .error x => k x} | whnf {s (Kernel.whnf env {} a)} | {s (Kernel.whnf env {} b)} | check {s (Kernel.check env {} a)} | {s (Kernel.check env {} b)}"
