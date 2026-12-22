/-!
Adversarial elaborator test (spec 040 FR92, spec 023 FR1): the operator elaborators (`binop%`,
`binrel%`, `unop%`, `leftact%`, `rightact%`) and coercions. Where a `↑` goes, and at which leaf, is
decided for the whole tree of operators at once: with numerals among the leaves, unknown types,
expected types, mixed directions, `Prop` and `Bool`, powers and shifts (whose right side is a tree of
its own), user operators and instances between other types. Then coercions by themselves: chains,
dependent ones, to functions, to sorts, from monads and subtypes, and the ones that are not found.
-/

variable (n m : Nat) (i j : Int) (f : Fin 5) (b c : Bool) (p q : Prop) (u : UInt8) (x : Float)

/-! Where the arrows go. -/

#check n + i
#check i + n
#check n + n + i
#check n * m + i * n - j
#check (n + m : Int)
#check ((n + m : Nat) : Int)
#check (n : Int) + m
#check n + (m + i)
#check -n + i
#check -(n + i)
#check i - n / 2
#check n / 2 + i / 2
#check 2 * n + i
#check 1 + n + 2 + i + 3
#check (1 + 2 : Int)
#check 1 + 2
#check n < i
#check i = n
#check n = i ∧ i = n
#check n + 1 < i * 2
#check (n < m) = (i < j)
#check f < n
#check f.val + i
#check (f : Nat) + i
#check n ∣ i
#check i % n + n % 3
#check n + x
#check max n i
#check n == i
#check n != i
#check (n + 1 == m) = b
#check i ≤ n + m
#check n ≥ i
#check Int.toNat i + n + i

/-! Powers, shifts, and heterogeneous instances. -/

#check i ^ n
#check n ^ m + i
#check (n + i) ^ 2
#check 2 ^ n + i
#check (2 : Int) ^ n
#check i ^ (n + 1) * n
#check n ^ i
#check n <<< m
#check n >>> 2 + i
#check u <<< 3
#check (1 : BitVec 8) <<< n
#check (1 : BitVec 8) ++ (2 : BitVec 4)
#check "a" ++ toString n ++ "b"
#check [n] ++ [m]
#check [n] ++ [i]
#check n :: [i]
#check n • m
structure V where (x y : Nat)
instance : HMul Nat V V := ⟨fun n v => ⟨n * v.x, n * v.y⟩⟩
instance : HAdd V Nat V := ⟨fun v n => ⟨v.x + n, v.y⟩⟩
instance : Add V := ⟨fun a b => ⟨a.x + b.x, a.y + b.y⟩⟩
instance : Neg V := ⟨fun v => ⟨v.y, v.x⟩⟩
variable (v w : V)
#check n * v
#check n * v + w
#check v + n
#check v + 1
#check v + n * w
#check 2 * v + 3
#check -v + v
#check v * n
#check n * i * v

/-! `Prop` and `Bool`. -/

#check b && c
#check b && n < m
#check n < m && c
#check (n < m : Bool)
#check b = (n < m)
#check b ∧ c
#check b → c
#check p ∧ b
#check ¬ b
#check !b
#check (p : Bool)
#check (b : Prop)
#check if b then 1 else 2
#check if b ∧ n = m then 1 else 2
#check b = true ↔ c
#check (b == c) = (n == m)
#check decide (n < m) || b
#check b ^^ (n = 1)
#check ∀ b : Bool, b
#check (b && c : Prop)
#check (fun b : Bool => b : Bool → Prop)

/-! Expected types and numerals. -/

#check (n : Float)
#check (3 : Fin 5)
#check (7 : Fin 5)
#check (f + 1 : Fin 5)
#check (n + 1 : Fin 5)
#check (-1 : Int)
#check (-1 : Nat)
#check (1.5 : Float) + 1
#check (1 : Fin 0)
#check (1 : Fin (n + 1))
#check (1 : Fin n)
#check [1, i, n]
#check [n, i]
#check #[n, 1, i]
#check (n, i) = (i, n)
#check if b then n else i
#check if b then i else n
#check (if b then n else 0 : Int)
#check match b with | true => n | false => i
#check fun x => x + 1
#check fun x => x + n
#check fun x => x + i + n
#check fun (x : _) (h : x = n) => x + i
#check (fun x y => x + y) n i
#check let z := n; z + i
#check have z : Int := n; z + i
#check (n + · : Int → Int)
#check (· + i) n

/-! Coercions by themselves. -/

structure A where n : Nat
structure B where a : A
structure C where b : B
instance : Coe A Nat := ⟨A.n⟩
instance : Coe B A := ⟨B.a⟩
instance : CoeHead C B := ⟨C.b⟩
variable (aa : A) (bb : B) (cc : C)
#check (aa : Nat)
#check (bb : Nat)
#check (cc : Nat)
#check (cc : Int)
#check aa + 1
#check aa + n
#check n + aa
#check bb + i
#check (aa : Fin 3)
def needsNat (n : Nat) := n
def needsInt (i : Int) := i
#check needsNat aa
#check needsInt bb
#check needsInt cc
#eval needsInt (C.mk ⟨⟨7⟩⟩)
#check [aa, n]
#check [n, aa]
instance dep (n : Nat) (h : n < 3) : CoeDep Nat n (Fin 3) := ⟨⟨n, h⟩⟩
example (h : n < 3) : Fin 3 := n
instance : CoeDep Nat 2 (Fin 3) := ⟨⟨2, by decide⟩⟩
#check ((2 : Nat) : Fin 3)
structure Fn where f : Nat → Nat
instance : CoeFun Fn fun _ => Nat → Nat := ⟨Fn.f⟩
variable (fn : Fn)
#check fn 1
#check fn (fn aa)
#check (fn : Nat → Nat)
#check [1, 2].map fn
#eval (Fn.mk (· + 1)) 5
structure Ty where (carrier : Type) (one : carrier)
instance : CoeSort Ty Type := ⟨Ty.carrier⟩
variable (T : Ty) (t : T)
#check (T.one : T)
#check fun (x : T) => x
#check List T
#check T → T
#check (T : Type)
#check ({ x : T // x = T.one })
#check (⟨3, by decide⟩ : { n : Nat // n > 2 })
def sub : { n : Nat // n > 2 } := ⟨3, by decide⟩
#check (sub : Nat)
#check sub + 1
#check (sub : Int)
#eval (sub : Int) + sub
def io : IO Nat := pure 5
def inState : StateT Nat IO Nat := do let n ← io; let m ← get; return n + m
def lifted : StateT Nat IO Nat := io
def liftedExcept : ExceptT String (StateT Nat IO) Nat := do return (← io) + (← get)
#check (io : StateT Nat IO Nat)
#check (some n : Option Int)
#check (n : Option Nat)
#check (n : Option Int)
#check (n : Option (Option Nat))
#check (n : String)
#check (toString n : String)
#check ↑n + i
#check (↑n : Int)
#check (↑(n + m) : Int) = ↑n + ↑m
#check ↑(3 : Nat) + i
#check ⇑fn
#check ↥T
#check ↑aa
instance loopy1 : Coe (List Nat) (Array Nat) := ⟨List.toArray⟩
instance loopy2 : Coe (Array Nat) (List Nat) := ⟨Array.toList⟩
#check ([1] : Array Nat)
#check (#[1] : List Nat)
#check ([1] : List Int)
#check (#[1] ++ [2] : List Nat)
