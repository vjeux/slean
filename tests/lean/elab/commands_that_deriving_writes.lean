import Lean
/-!
spec 023 FR93: the commands and tactics that `deriving` writes, as `trace.Elab.command` and `trace.Elab.definition` print them. A node with a part too
many or too few is no node of its parser's: nobody can print it ("failed to pretty print term"), and what reads its parts by number finds another one.
Until Dec 25, 2026 slean's port for v4.33.1 and v4.34.1 wrote `constructor` with the options that it has since v4.35.0 (`Nonempty`), and `inductive`
with a last part of v4.35.0's (`RpcEncodable`): 95 of these lines were otherwise there.
-/
open Lean
set_option trace.Elab.command true
set_option trace.Elab.definition true

structure Point where
  a : Nat
  b : Bool := true
  deriving Repr, BEq, DecidableEq, Hashable, Inhabited, Nonempty, Ord, ToJson, FromJson, ToExpr, TypeName, Lean.Server.RpcEncodable, ReflBEq, LawfulBEq

structure Of (α : Type u) (n : Nat) where
  a : α
  b : Fin n
  c : List α
  deriving Repr, BEq, DecidableEq, Hashable, Ord, ReflBEq, LawfulBEq

inductive Color where
  | red | green | blue
  deriving Repr, BEq, DecidableEq, Hashable, Inhabited, Nonempty, Ord, ToJson, FromJson, ToExpr, TypeName, Lean.Server.RpcEncodable, ReflBEq, LawfulBEq

inductive Tree (α : Type) where
  | leaf (a : α) (n : Nat)
  | node (l r : Tree α) (named : Option α)
  deriving Repr, BEq, DecidableEq, Hashable, Inhabited, Nonempty, Ord, ToJson, FromJson, ToExpr, ReflBEq, LawfulBEq

inductive Vec (α : Type) : Nat → Type where
  | nil : Vec α 0
  | cons (n : Nat) (a : α) (v : Vec α n) : Vec α (n + 1)
  deriving Repr, BEq, DecidableEq, Hashable, Ord

inductive Rose where
  | mk (children : List Rose) (n : Nat)
  deriving Repr, BEq, Inhabited, Nonempty, Hashable, ToExpr

mutual
inductive Even where
  | zero | succ (o : Odd)
  deriving Repr, BEq, Inhabited, Nonempty, Hashable, Ord, ToExpr
inductive Odd where
  | succ (e : Even)
  deriving Repr, BEq, Hashable, Ord, ToExpr
end

inductive Sum' where
  | a (n : Nat) (x : Bool) | b (s : String)
  deriving Lean.Server.RpcEncodable

structure Params (α : Type) where
  a : α
  b : Array α
  deriving ToJson, FromJson, Lean.Server.RpcEncodable, Inhabited, Nonempty

deriving instance DecidableEq, Ord for Except
deriving instance Nonempty for Sum'
inductive P : Nat → Prop where
  | a : P 0 | b (h : P 1) : P 2
  deriving Nonempty
class C (α : Type) where
  a : α
  deriving Nonempty
