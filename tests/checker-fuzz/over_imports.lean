import Lean

/-! spec 040 FR134: theorems over an import that is wrong in one place. `leanchecker` is asked about the theorem's module alone, and `lean` about a file over it: nobody has checked then what
the import says, and the answer has to be stock Lean's all the same. `lean --run over_imports.lean DIR` writes for each shape below, by its number `k`:

* `W<k>M0.olean`: the import, over `Init.Prelude`, behind the kernel's back;
* `W<k>M1.olean`: `def b : Bool := slowly 3000 && …`, which computes with what the import has, and `theorem t : b = true := rfl`. The kernel takes some thousand steps to come to the import's
  part: whatever else slean asks about a closed `Bool` has begun by then (spec 014 FR111);
* `W<k>.lean`: `b = true` by `decide +kernel`;
* `W<k>.txt`: what's wrong; `W<k>.ask`: what's asked, as `groups.lean` says it.

A definition that's wrong is there twice, as a constant and as an abbreviation with an argument, which is unfolded where it stands. A third of the shapes are right for stock Lean: it goes by names,
by how many arguments there are and by the types of proofs, and looks at nothing else. -/

open Lean

namespace OverImports

def bool := mkConst ``Bool
def nat := mkConst ``Nat
def yes := mkConst ``true
def no := mkConst ``false
def true_ := mkConst ``True
def trivial_ := mkConst ``True.intro
def T := mkConst `T
def S := mkConst `S
def P := mkConst `P
def lit (n : Nat) : Expr := .lit (.natVal n)
def fn (t b : Expr) : Expr := .lam `x t b .default
def arrow (a b : Expr) : Expr := .forallE `x a b .default
def equal (a b : Expr) : Expr := mkApp3 (mkConst ``Eq [1]) nat a b

/-- A module with something wrong in it, and a closed `Bool` over it. -/
structure Shape where
  what : String
  decls : List Declaration := []
  /-- What's changed of a constant once the kernel has made it. -/
  change : ConstantInfo → ConstantInfo := id
  asks : Expr
  /-- Whether stock `lean` takes a file over it to its end: it crashes on some. -/
  isForLean : Bool := true

def defn (name : Name) (type value : Expr) (hints := ReducibilityHints.regular 1) (levelParams : List Name := []) (safety := DefinitionSafety.safe) : Declaration :=
  .defnDecl { name, levelParams, type, value, hints, safety }

def ax (name : Name) (type : Expr) : Declaration := .axiomDecl { name, levelParams := [], type, isUnsafe := false }

/-- An inductive type: its constructors with the types of their fields. -/
def ind (name : Name) (ctors : List (Name × List Expr)) (sort : Level := 1) : Declaration :=
  .inductDecl [] 0 [{ name, type := .sort sort, ctors := ctors.map fun (c, fields) => { name := name ++ c, type := fields.foldr arrow (mkConst name) } }] false

/-- `T` with two constructors, and with three; `U` with two; a structure of two `Bool`s. -/
def ab := ind `T [(`a, []), (`b, [])]
def abc := ind `T [(`a, []), (`b, []), (`c, [])]
def two := ind `U [(`a, []), (`b, [])]
def pair (name : Name) := ind name [(`mk, [bool, bool])]
def made (name : Name) := mkApp2 (mkConst (name ++ `mk)) yes no

/-- `x` by its cases, a `Bool` for each. -/
def cases (type : Name) (minors : List Expr) (x : Expr) (levels : List Level := [1]) : Expr :=
  mkApp (mkAppN (mkConst (type ++ `rec) levels) (fn (mkConst type) bool :: minors).toArray) x

def isTrue (x : Expr) := cases ``Bool [no, yes] x

/-- Changes the recursor of `T`; its rules one by one; a constructor. -/
def onRec (f : RecursorVal → RecursorVal) : ConstantInfo → ConstantInfo
  | .recInfo r => .recInfo (if r.name == `T.rec || r.name == `P.rec then f r else r)
  | c => c
def onRules (f : RecursorRule → RecursorRule) := onRec fun r => { r with rules := r.rules.map f }
def onCtor (name : Name) (f : ConstructorVal → ConstructorVal) : ConstantInfo → ConstantInfo
  | .ctorInfo c => .ctorInfo (if c.name == name then f c else c)
  | c => c

/-- The side of a rule of a recursor for `type` with `n` minor premises, given as `Bool`s. -/
def side (n : Nat) (b : Expr) (type := T) : Expr := .lam `m (arrow type (.sort (.param `u))) (n.repeat (fn bool) b) .default

/-- `y : type := value`, and what `f` makes of it. -/
def withY (what : String) (decls : List Declaration) (type value : Expr) (f : Expr → Expr := id) (change : ConstantInfo → ConstantInfo := id) : List Shape :=
  [{ what, decls := decls ++ [defn `y type value], change, asks := f (mkConst `y) },
    { what := what ++ ", in an abbreviation", decls := decls ++ [defn `y (arrow bool type) (fn bool value) .abbrev], change, asks := f (mkApp (mkConst `y) yes) }]

/-- `(fun b => f e) true`, where `f` looks at its argument once it runs. -/
def inArg (e : Expr) : Expr := mkApp (fn bool (mkApp (mkConst `f) e)) yes
def f := defn `f (arrow bool bool) (fn bool (isTrue (.bvar 0)))

/-! ## What isn't of the type that it says -/

def types : List Shape :=
  withY "y : Bool := T.b, another type's constructor" [ab] bool (mkConst `T.b) isTrue
  ++ withY "y : S := U.mk true false, another structure's, and its field" [pair `S, pair `U] S (made `U) (.proj `S 0)
  ++ withY "the same by S's recursor" [pair `S, pair `U] S (made `U) (cases `S [fn bool (fn bool (.bvar 1))])
  ++ withY "y : Nat := true" [] nat yes (mkApp2 (mkConst ``Nat.beq) · (lit 1))
  ++ withY "y : Bool := 1" [] bool (lit 1) isTrue
  ++ withY "y : Bool := \"a\"" [] bool (.lit (.strVal "a")) isTrue
  ++ withY "y : T := 3, a number where T's constructors are like Nat's" [ind `T [(`a, []), (`b, [T])]] T (lit 3) (cases `T [no, fn T (fn bool yes)])
  ++ withY "y : Nat := T.b T.a" [ind `T [(`a, []), (`b, [T])]] nat (mkApp (mkConst `T.b) (mkConst `T.a)) (cases ``Nat [no, fn nat (fn bool yes)])
  ++ withY "y : Bool is the text's first field" [] bool (.proj ``String 0 (.lit (.strVal "a"))) isTrue
  ++ [{ what := "a rule of T's recursor gives another type's constructor", decls := [ab, two], change := onRules ({ · with rhs := side 2 (mkConst `U.b) }), asks := isTrue (cases `T [no, no] (mkConst `T.a)) },
    { what := "the constructor U.b says that it's a Bool", decls := [two], change := onCtor `U.b ({ · with type := bool }), asks := isTrue (mkConst `U.b) },
    { what := "V.mk says that it makes an S, and its field", decls := [pair `S, pair `V], change := onCtor `V.mk ({ · with type := arrow bool (arrow bool S) }), asks := .proj `S 0 (made `V) },
    { what := "the same by S's recursor", decls := [pair `S, pair `V], change := onCtor `V.mk ({ · with type := arrow bool (arrow bool S) }), asks := cases `S [fn bool (fn bool (.bvar 1))] (made `V) },
    { what := "a type of data that calls itself a proposition", decls := [ab], change := (fun | .inductInfo v => .inductInfo { v with type := .sort 0 } | c => c), asks := cases `T [no, yes] (mkConst `T.b) }]

/-! ## Recursors that take a proof for the constructor (`k`) -/

def onP (minor proof : Expr) (index : List Expr := []) : Expr :=
  let of := index.foldl (fun p _ => mkApp p (.bvar 0)) P
  let motive := index.foldl (fun m _ => fn nat m) (fn of bool)
  mkAppN (mkConst `P.rec [1]) (#[motive, minor] ++ index ++ [proof])

/-- `Eq.rec (motive := fun _ _ => Bool) true h : Bool`, for `h : a = b`. -/
def along (sort : Level) (type a b h : Expr) : Expr :=
  mkAppN (mkConst ``Eq.rec [1, sort]) #[type, a, fn type (fn (mkApp3 (mkConst ``Eq [sort]) type a (.bvar 0)) bool), yes, b, h]

def refl (n : Nat) := mkApp2 (mkConst ``Eq.refl [1]) nat (lit n)

def three : Declaration := .inductDecl [] 0 [{ name := `P, type := arrow nat (.sort 0), ctors := [{ name := `P.mk, type := mkApp P (lit 3) }] }] false

def proofs : List Shape :=
  let one := ind `P [(`mk, [])] 0
  let kOf (rhs : Expr) (r : RecursorVal) : RecursorVal := { r with levelParams := [`u], k := true, numMinors := 1, rules := (r.rules.drop (r.rules.length - 1)).map ({ · with nfields := 0, rhs }) }
  withY "a proof of True where one of P is due" [one] bool (onP yes trivial_)
  ++ withY "a proof of True where one of 1 = 1 is due" [] bool (along 1 nat (lit 1) (lit 1) trivial_)
  ++ withY "a proof of 1 = 1 where one of 1 = 2 is due" [] bool (along 1 nat (lit 1) (lit 2) (refl 1))
  ++ withY "a proof of 1 = 2, an axiom" [ax `h (equal (lit 1) (lit 2))] bool (along 1 nat (lit 1) (lit 2) (mkConst `h))
  ++ withY "an equation between proofs of two propositions" [ax `h (equal (lit 1) (lit 1)), ax `i (equal (lit 1) (lit 2)), ax `e true_] bool (along 0 (equal (lit 1) (lit 1)) (mkConst `h) (mkConst `i) (mkConst `e))
  ++ withY "a proof of P 4, whose constructor says 3" [three, ax `h (mkApp P (lit 4))] bool (onP yes (mkConst `h) [lit 4])
  ++ withY "a proof of P 3, an axiom" [three, ax `h (mkApp P (lit 3))] bool (onP yes (mkConst `h) [lit 3])
  ++ [{ what := "a rule of T's recursor goes by a proof of True where one of P is due", decls := [ab, one], asks := cases `T [no, no] (mkConst `T.a),
        change := (fun | .recInfo r => .recInfo (if r.name == `T.rec then { r with rules := r.rules.map ({ · with rhs := side 2 (onP yes trivial_) }) } else r) | c => c) },
    { what := "P.mk has a field, and P's recursor takes any proof for it", decls := [ind `P [(`mk, [true_])] 0, ax `h P], change := onRec fun r => { kOf (side 1 yes P) r with numMinors := r.numMinors },
      asks := onP (fn true_ yes) (mkConst `h) },
    { what := "P has two constructors, and its recursor takes any proof for the second one", decls := [ind `P [(`a, []), (`b, [])] 0, ax `h P], asks := onP yes (mkConst `h),
      change := onRec fun r => { kOf (side 1 (.bvar 0) P) r with
        type := .forallE `m (arrow P (.sort (.param `u))) (arrow (mkApp (.bvar 0) (mkConst `P.b)) (.forallE `t P (mkApp (.bvar 2) (.bvar 0)) .default)) .default } },
    { what := "a type of data whose recursor takes any value for its constructor", decls := [ind `T [(`a, [])], ax `h T], change := onRec ({ · with k := true }), asks := cases `T [yes] (mkConst `h) },
    { what := "a theorem says 1 = 2, and its proof is one of 1 = 1", decls := [.thmDecl { name := `h, levelParams := [], type := equal (lit 1) (lit 2), value := refl 1 }], asks := along 1 nat (lit 1) (lit 2) (mkConst `h) },
    { what := "a theorem says P 4, and its proof is P.mk", decls := [three, .thmDecl { name := `h, levelParams := [], type := mkApp P (lit 4), value := mkConst `P.mk }], asks := onP yes (mkConst `h) [lit 4] }]

/-! ## Which constructor a proof is taken for, and which proofs are one -/

/-- A type of proofs or of data, whose value isn't what its own type says. -/
structure Foo where
  what : String
  type : Expr
  value : Expr
  hints := ReducibilityHints.abbrev

def firsts : List Shape :=
  let minor (motive : Nat) := mkApp (.bvar motive) (mkConst `P.mk)
  let type : Expr := .forallE `m (arrow (mkConst `P) (.sort (.param `u))) (arrow (minor 0) (arrow (minor 1) (.forallE `t (mkConst `P) (mkApp (.bvar 3) (.bvar 0)) .default))) .default
  -- P's first constructor is `foo` now, and its recursor has two minor premises and these rules, each with the premise that it gives
  let of (rules : List (Name × Nat)) : ConstantInfo → ConstantInfo
    | .inductInfo v => .inductInfo (if v.name == `P then { v with ctors := [`foo] } else v)
    | .recInfo r => .recInfo (if r.name == `P.rec then { r with type, k := true, levelParams := [`u], numMinors := 2, rules := rules.map fun (ctor, i) => { ctor := ctor, nfields := 0, rhs := side 2 (.bvar i) (mkConst `P) } } else r)
    | c => c
  let mk := mkConst `P.mk
  let P := ind `P [(`mk, [])] 0
  let on (h : Expr) := mkAppN (mkConst `P.rec [1]) #[fn (mkConst `P) bool, yes, no, h]
  let h := ax `h (mkConst `P)
  let foo (value : Expr) (hints := ReducibilityHints.abbrev) := defn `foo (mkConst `P) value hints
  let thm : Declaration := .thmDecl { name := `foo, levelParams := [], type := mkConst `P, value := mk }
  withY "P's first constructor is a definition, whose rule says true" [P, foo mk, h] bool (on (mkConst `h)) (change := of [(`foo, 1)])
  ++ withY "P's first constructor is a definition, whose rule says true, and P.mk's says false" [P, foo mk, h] bool (on (mkConst `h)) (change := of [(`foo, 1), (`P.mk, 0)])
  ++ withY "P's first constructor is a definition, whose rule says false, and P.mk's says true" [P, foo mk, h] bool (on (mkConst `h)) (change := of [(`foo, 0), (`P.mk, 1)])
  ++ withY "P's first constructor is a definition that isn't unfolded first" [P, foo mk (.regular 1), h] bool (on (mkConst `h)) (change := of [(`foo, 1), (`P.mk, 0)])
  ++ withY "P's first constructor is a theorem" [P, thm, h] bool (on (mkConst `h)) (change := of [(`foo, 1), (`P.mk, 0)])
  ++ withY "P's first constructor is an axiom" [P, ax `foo (mkConst `P), h] bool (on (mkConst `h)) (change := of [(`foo, 1), (`P.mk, 0)])
  ++ withY "P's first constructor is an axiom of another type" [P, ax `foo true_, h] bool (on (mkConst `h)) (change := of [(`foo, 1), (`P.mk, 0)])
  ++ withY "P's first constructor is another type's, which says that it makes a P" [P, ind `Q [(`mk, [])] 0, h] bool (on (mkConst `h))
    (change := fun c => onCtor `Q.mk ({ · with type := mkConst `P }) (match of [(`Q.mk, 1), (`P.mk, 0)] c with | .inductInfo v => .inductInfo (if v.name == `P then { v with ctors := [`Q.mk] } else v) | c => c))
  ++ withY "P's first constructor is P.mk itself, handed over" [P, foo mk, h] bool (on mk) (change := of [(`foo, 1), (`P.mk, 0)])
  ++ withY "P's first constructor is a definition, and the proof is that one" [P, foo mk, h] bool (on (mkConst `foo)) (change := of [(`foo, 1), (`P.mk, 0)])
  ++ withY "P has no constructor" [P, h] bool (on (mkConst `h)) (change := fun c => match of [(`P.mk, 1)] c with | .inductInfo v => .inductInfo (if v.name == `P then { v with ctors := [] } else v) | c => c)

/-- `I a b` for two of `Q`, whose one constructor is `mk : I a a`. -/
def indI (Q : Expr) : Declaration :=
  let mk : Constructor := { name := `I.mk, type := .forallE `a Q (mkApp2 (mkConst `I) (.bvar 0) (.bvar 0)) .default }
  .inductDecl [] 1 [{ name := `I, type := .forallE `a Q (arrow Q (.sort 0)) .default, ctors := [mk] }] false

/-- `I.rec (motive := fun _ _ => Bool) true h`, where `h : I p q`: the kernel compares `q` with `p`. -/
def onI (Q p q h : Expr) : Expr := mkAppN (mkConst `I.rec [1]) #[p, fn Q (fn (mkApp2 (mkConst `I) p (.bvar 0)) bool), yes, q, h]

def sames : List Shape :=
  let foos : List Foo := [{ what := "Foo : Type := True", type := .sort 1, value := true_ }, { what := "Foo : Type := True, a regular one", type := .sort 1, value := true_, hints := .regular 1 },
    { what := "Foo : Prop := T", type := .sort 0, value := T }, { what := "Foo : Prop := True", type := .sort 0, value := true_ }, { what := "Foo : Type := T", type := .sort 1, value := T },
    { what := "Foo : Sort 2 := True", type := .sort 2, value := true_ }, { what := "Foo : Prop := Prop", type := .sort 0, value := .sort 0 }]
  let ps : List (String × (Expr → List Declaration)) := [
    ("theorems", fun t => [(`p, mkConst `T.a), (`q, mkConst `T.b)].map fun (name, value) => .thmDecl { name, levelParams := [], type := t, value }),
    ("axioms", fun t => [ax `p t, ax `q t]),
    ("definitions", fun t => [defn `p t (mkConst `T.a) .abbrev, defn `q t (mkConst `T.b) .abbrev]),
    ("theorems of one value", fun t => [`p, `q].map fun name => .thmDecl { name, levelParams := [], type := t, value := mkConst `T.a })]
  let withArg (b : Bool) (e : Expr) (f : Expr → Expr) := if b then f e else e
  (foos.flatMap fun foo => ps.flatMap fun (what, ps) => [false, true].map fun arg =>
    let Foo := withArg arg (mkConst `Foo) (mkApp · (lit 1))
    { what := s!"I p q, where p and q are {what} of {foo.what}{if arg then ", with an argument" else ""}",
      decls := [ab, defn `Foo (withArg arg foo.type (arrow nat)) (withArg arg foo.value (fn nat)) foo.hints] ++ ps Foo ++ [indI Foo, ax `h (mkApp2 (mkConst `I) (mkConst `p) (mkConst `q))],
      asks := onI Foo (mkConst `p) (mkConst `q) (mkConst `h) })

/-! ## What the kernel does before it finds two terms the same

It steps both of them, asks the first one for its type, and that one for its own; only then it unfolds. So what a term says of its type counts, and which term it is by then. (The cast is in the import:
a term in the theorem's own module that isn't of its type is refused by itself.) -/

/-- `x : T` by its cases, for two of a type. -/
def caseT (sort : Level) (type a b x : Expr) : Expr := mkApp4 (mkConst `T.rec [sort]) (fn T type) a b x

def steps : List Shape :=
  let q := mkConst `q
  let a := mkConst `T.a
  let b := mkConst `T.b
  let r := fn T (fn T true_)
  let any := mkApp3 (mkConst ``Quot.mk [1]) T r a
  let lift (v : Expr) := mkAppN (mkConst ``Quot.lift [1, 0]) #[T, r, true_, fn T v, fn T (fn T (fn true_ trivial_)), any]
  let ind' (v : Expr) := mkAppN (mkConst ``Quot.ind [1]) #[T, r, fn (mkApp2 (mkConst ``Quot [1]) T r) true_, fn T v, any]
  let byCase (v : Expr) := caseT 0 true_ v v a
  -- the recursor says of what it gives that it's a proof of `True`, whatever its motive is
  let says := onRec fun v => { v with type := .forallE `m (arrow T (.sort (.param `u))) (arrow (mkApp (.bvar 0) a) (arrow (mkApp (.bvar 1) b) (arrow T true_))) .default }
  let M := mkApp (mkConst `M) a
  let byM (v : Expr) := mkApp4 (mkConst `T.rec [0]) (mkConst `M) v v a
  let ofM := [ax `M (arrow T (.sort 0)), ax `q M]
  let both (what : String) (Q p : Expr) (decls : List Declaration) (change : ConstantInfo → ConstantInfo := id) : List Shape :=
    [(", on the left", q, p), (", on the right", p, q)].map fun (side, x, y) =>
      { what := what ++ side, decls := ab :: decls ++ [indI Q, ax `h (mkApp2 (mkConst `I) x y), defn `y bool (onI Q x y (mkConst `h))], change, asks := mkConst `y }
  let one := [ax `q true_]
  both "a proof lifted from a quotient" true_ (lift trivial_) one
  ++ both "T.b lifted from a quotient for a proof" true_ (lift b) one
  ++ both "another proposition's proof lifted from a quotient" true_ (lift (refl 1)) one
  ++ both "a number that takes an argument, lifted from a quotient for a proof" true_ (lift (mkApp (lit 3) (lit 1))) one
  ++ both "a proof by Quot.ind" true_ (ind' trivial_) one
  ++ both "T.b by Quot.ind for a proof" true_ (ind' b) one
  ++ both "a proof by T's recursor, which says that it's one" true_ (byCase trivial_) one says
  ++ both "T.b by T's recursor, which says that it's a proof" true_ (byCase b) one says
  ++ both "a proof by T's recursor, whose motive is a constant" M (byM (mkConst `w)) (ofM ++ [ax `w M])
  ++ both "T.b by T's recursor, whose motive is a constant" M (byM b) ofM
  ++ both "a definition of T.b that says it's a proof" true_ (mkConst `p) (one ++ [defn `p true_ b])
  ++ both "an abbreviation of T.b that says it's a proof" true_ (mkConst `p) (one ++ [defn `p true_ b .abbrev])
  ++ both "T.b by a `let`, for a proof" true_ (.letE `x true_ trivial_ b false) one
  ++ both "T.b by a `fun`, for a proof" true_ (mkApp (fn true_ b) trivial_) one

/-- `J v`, for one `v` alone: the proof's own index is compared with that one. -/
def indexed : List Shape :=
  let J (Q v : Expr) : Declaration := .inductDecl [] 0 [{ name := `J, type := arrow Q (.sort 0), ctors := [{ name := `J.mk, type := mkApp (mkConst `J) v }] }] false
  let g := mkApp (mkConst `g) no
  let of (what : String) (Q v x : Expr) (decls : List Declaration) : Shape :=
    let y := defn `y bool (mkAppN (mkConst `J.rec [1]) #[fn Q (fn (mkApp (mkConst `J) (.bvar 0)) bool), yes, x, mkConst `h])
    { what, decls := ab :: decls ++ [J Q v, ax `h (mkApp (mkConst `J) x), y], asks := mkConst `y }
  let mdata (e : Expr) : Expr := .mdata {} e
  let says (type value : Expr) := [defn `g (arrow bool type) (fn bool value)]
  let a := mkConst `T.a
  [of "`true` by a function" bool yes g (says bool yes),
    of "`true` by a function that says it's a proof" bool yes g (says true_ yes),
    of "`true` by a function, compared with one in metadata" bool (mdata yes) g (says bool yes),
    of "`true` by a function that says it's a proof, compared with one in metadata" bool (mdata yes) g (says true_ yes),
    of "`true` by a function that says it's of type 3, compared with one in metadata" bool (mdata yes) g (says (lit 3) yes),
    of "T.a by a function" T a g (says T a),
    of "T.a by a function that says it's a proof" T a g (says (equal (lit 0) (lit 0)) a),
    of "T.a in metadata, compared with T.a" T a (mdata a) [],
    of "T.a, compared with one in metadata" T (mdata a) a []]

/-- One variable stands for one term, also once somebody has looked at another one that comes to the same. -/
def variables : List Shape :=
  let a := mkConst `T.a
  let zero := equal (lit 0) (lit 0)
  let P2 := ind `P2 [(`mk, [T, T])]
  let mk2 (x y : Expr) := mkApp2 (mkConst `P2.mk) x y
  let fst (type : Expr) := defn `fst (arrow (mkConst `P2) type) (fn (mkConst `P2) (.proj `P2 0 (.bvar 0))) .abbrev
  let hh := ax `hh (.forallE `v T (.forallE `w T (mkApp2 (mkConst `I) (.bvar 1) (.bvar 0)) .default) .default)
  let onHH (x y : Expr) := onI T x y (mkApp2 (mkConst `hh) x y)
  let bound (type value body : Expr) := [("", mkApp (fn type body) value), (", by a `let`", .letE `w type value body false)]
  let looks (x : Expr) := caseT 1 bool x no (.bvar 0)
  -- `fun v => (fun w => …) (other v)`, where `w` is looked at before `v` is compared with it, or isn't
  let words (what : String) (other : Expr → Expr) (decls : List Declaration) : List Shape :=
    let cases := [(", looked at", looks (onHH (.bvar 1) (.bvar 0))), (", looked at, on the right", looks (onHH (.bvar 0) (.bvar 1))), (", not looked at", onHH (.bvar 1) (.bvar 0))]
    cases.flatMap fun (how, body) => (bound T (other (.bvar 0)) body).map fun (by_, e) =>
      { what := what ++ how ++ by_, decls := [ab, indI T] ++ decls ++ [hh, defn `u (arrow T bool) (fn T e)], asks := mkApp (mkConst `u) a }
  -- the same of a pair that's taken apart: `other` of the pair, beside its first field
  let fields (what : String) (other : Expr → Expr) (decls : List Declaration) : List Shape :=
    (bound T (other (.bvar 2)) (looks (onHH (.bvar 2) (.bvar 0)))).map fun (by_, e) =>
      let u := mkApp3 (mkConst `P2.rec [1]) (fn (mkConst `P2) bool) (fn T (fn T e)) (.bvar 0)
      { what := what ++ by_, decls := [ab, indI T, P2] ++ decls ++ [hh, defn `u (arrow (mkConst `P2) bool) (fn (mkConst `P2) u)], asks := mkApp (mkConst `u) (mk2 a (mkConst `T.b)) }
  -- a cast in one of `v`'s cases, along a proof whose type goes by `other v`, too
  let known (what : String) (other : Expr → Expr) (decls : List Declaration) : List Shape :=
    let F := defn `F (arrow T (arrow T (.sort 0))) (fn T (fn T (caseT 1 (.sort 0) (mkApp2 (mkConst `I) (.bvar 1) (.bvar 0)) (mkApp2 (mkConst `I) (.bvar 1) (.bvar 0)) (.bvar 0))))
    [false, true].map fun swap =>
      let two (f : Expr → Expr → Expr) := let (v, w) := (Expr.bvar 0, other (.bvar 0)); if swap then f w v else f v w
      let hh := ax `hh (.forallE `v T (two (mkApp2 (mkConst `F))) .default)
      let u := fn T (caseT 1 bool (two fun x y => onI T x y (mkApp (mkConst `hh) (.bvar 0))) no (.bvar 0))
      { what := what ++ if swap then ", on the right" else "", decls := [ab, indI T] ++ decls ++ [F, hh, defn `u (arrow T bool) u], asks := mkApp (mkConst `u) a }
  let field (v : Expr) := mkApp (mkConst `fst) (mk2 v v)
  let same := defn `id_ (arrow T zero) (fn T (.bvar 0)) .abbrev
  words "a field by a function" field [P2, fst T]
  ++ words "a field by a function that says it's a proof" field [P2, fst zero]
  ++ words "a field by a function that says it's of type 3" field [P2, fst (lit 3)]
  ++ words "a field" (fun v => .proj `P2 0 (mk2 v v)) [P2]
  ++ words "a function that gives its argument and says it's a proof" (fun v => mkApp (mkConst `id_) v) [same]
  ++ words "a case that gives it and says it's a proof" (fun v => caseT 1 zero v v a) []
  ++ words "it in metadata" (.mdata {}) []
  ++ fields "a pair's field" (.proj `P2 0) []
  ++ fields "a pair's field by a function that says it's a proof" (mkApp (mkConst `fst)) [fst zero]
  ++ known "a known variable's other name, a field by a function" field [P2, fst T]
  ++ known "a known variable's other name, a field by a function that says it's a proof" field [P2, fst zero]
  ++ known "a known variable's other name, a field by a function that says it's of type 3" field [P2, fst (lit 3)]
  ++ known "a known variable's other name, by a `fun`" (fun v => mkApp (fn T (.bvar 0)) v) []
  ++ known "a known variable's other name, by a function that says it's a proof" (fun v => mkApp (mkConst `id_) v) [same]

/-! ## Rules, and the numbers that a recursor, a constructor and a type go by -/

def rules : List Shape :=
  let more (ctor : Name) (n : Nat) (b : Expr) : RecursorRule := { ctor, nfields := n - 2, rhs := side n b }
  let last (r : RecursorRule) (v : RecursorVal) : RecursorVal := { v with rules := v.rules ++ [r] }
  let renamed (names : List Name) (r : RecursorVal) : RecursorVal := { r with rules := (r.rules.zip names).map fun (ru, ctor) => { ru with ctor } }
  let numbers := ind `T [(`a, []), (`b, [T])]
  let numberCases (a b : Expr) := cases `T [a, fn T (fn bool b)]
  let withField := ind `T [(`a, [bool]), (`b, [])]
  withY "T.a has a second rule, which says true" [ab] T (mkConst `T.a) (cases `T [no, no]) (onRec (last (more `T.a 2 yes)))
  ++ withY "T.b has a second rule, which says true" [ab] T (mkConst `T.b) (cases `T [no, no]) (onRec (last (more `T.b 2 yes)))
  ++ withY "T.a has a rule before its own, which says true" [ab] T (mkConst `T.a) (cases `T [no, no]) (onRec fun r => { r with rules := more `T.a 2 yes :: r.rules })
  ++ withY "T.a has a second rule with a field more" [ab] T (mkConst `T.a) (cases `T [no, yes]) (onRec (last (more `T.a 3 yes)))
  ++ withY "a number, and the rule for 0 is another type's constructor's" [two, numbers] T (lit 0) (numberCases yes no) (onRec (renamed [`U.a, ``Nat.succ]))
  ++ withY "a number, and the rule for a successor is another type's constructor's" [two, numbers] T (lit 3) (numberCases no yes) (onRec (renamed [``Nat.zero, `U.b]))
  ++ withY "a number, and T's rules are Nat's" [numbers] T (lit 3) (numberCases no yes) (onRec (renamed [``Nat.zero, ``Nat.succ]))
  ++ withY "T.b says that it's the first constructor, asked of T.a" [abc] T (mkConst `T.a) (cases `T [yes, no, no]) (onCtor `T.b ({ · with cidx := 0 }))
  ++ withY "T.b says that it's the first constructor, asked of T.b" [abc] T (mkConst `T.b) (cases `T [yes, no, no]) (onCtor `T.b ({ · with cidx := 0 }))
  ++ withY "T.b says that it's the first constructor, which it isn't" [abc] T (mkConst `T.b) (cases `T [no, yes, no]) (onCtor `T.b ({ · with cidx := 0 }))
  ++ withY "a rule takes a field that its constructor doesn't have" [withField] T (mkConst `T.b) (cases `T [fn bool no, yes]) (onRules ({ · with nfields := 1 }))
  ++ withY "a constructor calls its field a parameter" [withField] T (mkApp (mkConst `T.a) no) (cases `T [fn bool yes, no]) (onCtor `T.a ({ · with numParams := 1, numFields := 0 }))
  ++ withY "a rule takes the last of two fields" [ind `T [(`a, [bool, bool]), (`b, [])]] T (mkApp2 (mkConst `T.a) no yes) (cases `T [fn bool (fn bool no), no])
    (onRules fun r => if r.ctor == `T.a then { r with nfields := 1, rhs := .lam `m (arrow T (.sort (.param `u))) (.lam `a (arrow bool (arrow bool bool)) (fn bool (fn bool (.bvar 0))) .default) .default } else r)
  ++ withY "a constructor with an argument too many" [withField] T (mkApp2 (mkConst `T.a) no yes) (cases `T [fn bool (.bvar 0), no])
  ++ withY "a field of a second constructor" [ind `T [(`a, [bool]), (`b, [bool])]] bool (.proj `T 0 (mkApp (mkConst `T.b) yes))
  ++ withY "a field that isn't there" [pair `S] bool (.proj `S 2 (made `S))
  ++ withY "an argument more than the type of the recursor's application has" [ab] bool (mkApp (cases `T [fn bool (.bvar 0), no] (mkConst `T.a)) yes)
  ++ withY "two minor premises and an index for three minor premises" [abc] T (mkConst `T.a) (cases `T [yes, no, no]) (onRec ({ · with numMinors := 2, numIndices := 1 }))
  ++ withY "a parameter for the motive" [abc] T (mkConst `T.a) (cases `T [yes, no, no]) (onRec ({ · with numParams := 1, numMotives := 0 }))
  ++ (withY "two minor premises for three" [abc] T (mkConst `T.a) (cases `T [yes, no, mkConst `T.a]) (onRec ({ · with numMinors := 2 }))).map ({ · with isForLean := false })
  ++ withY "an index more" [abc] T (mkConst `T.a) (fun y => mkApp (cases `T [yes, no, no] y) (mkConst `T.b)) (onRec ({ · with numIndices := 1 }))

/-! ## Numbers by a type's rules, a field that's a function, and metadata between `fun`s -/

def numbers : List Shape :=
  let numbers := ind `T [(`a, []), (`b, [T])]
  let numberCases (a b : Expr) := cases `T [a, fn T (fn bool b)]
  let rule (ctor : Name) (nfields : Nat) (b : Expr) : RecursorRule := { ctor, nfields, rhs := .lam `m (arrow T (.sort (.param `u))) (fn bool (fn bool (nfields.repeat (fn T) b))) .default }
  let as (rules : List RecursorRule) := onRec ({ · with rules })
  let zero := rule ``Nat.zero 0
  let succ := rule ``Nat.succ 1
  withY "a number, and a second rule for a successor" [numbers] T (lit 3) (numberCases no no) (as [zero no, succ no, succ yes])
  ++ withY "a number, and a second rule for a successor, which takes two fields" [numbers] T (lit 3) (numberCases no no) (as [zero no, succ no, rule ``Nat.succ 2 yes])
  ++ withY "a number, and a second rule for a successor, which takes none" [numbers] T (lit 3) (numberCases no no) (as [zero no, succ no, rule ``Nat.succ 0 yes])
  ++ withY "a number, and the first rule for a successor takes two fields" [numbers] T (lit 3) (numberCases no no) (as [zero no, rule ``Nat.succ 2 yes, succ yes])
  ++ withY "a number, and the first rule for a successor takes none" [numbers] T (lit 3) (numberCases no no) (as [zero no, rule ``Nat.succ 0 yes, succ no])
  ++ withY "0, and a second rule for it" [numbers] T (lit 0) (numberCases no no) (as [zero no, zero yes, succ no])
  ++ withY "0, and the rule for a successor comes first" [numbers] T (lit 0) (numberCases no no) (as [succ no, zero yes])
  ++ withY "0, and its rule takes a field" [numbers] T (lit 0) (numberCases no no) (as [rule ``Nat.zero 1 yes, succ no])
  ++ withY "0, and there's only a rule for a successor" [numbers] T (lit 0) (numberCases no no) (as [succ yes])
  ++ withY "T.b of a number, and T's rules are Nat's" [numbers] T (mkApp (mkConst `T.b) (lit 2)) (numberCases no no) (as [zero no, succ yes])
  ++ withY "a successor's number is the number before" [ind `T [(`a, []), (`b, [nat])]] T (lit 3) (cases `T [no, fn nat (mkApp2 (mkConst ``Nat.beq) (.bvar 0) (lit 2))])
    (onRules fun r => if r.ctor == `T.b then { r with ctor := ``Nat.succ } else { r with ctor := ``Nat.zero })

def functions : List Shape :=
  let holder := ind `S [(`mk, [arrow bool bool])]
  let not_ := fn bool (isTrue (.bvar 0))
  let fst (value : Expr) := defn `fst (arrow S (arrow bool bool)) value
  let ofS := mkApp (mkConst `S.mk) not_
  let wrap (e : Expr) : Expr := .mdata {} e
  withY "a field that's a function, by its projection function, with its argument" [holder, fst (fn S (.proj `S 0 (.bvar 0)))] S ofS (fun y => mkApp2 (mkConst `fst) y yes)
  ++ withY "the same, false" [holder, fst (fn S (.proj `S 0 (.bvar 0)))] S ofS (fun y => mkApp2 (mkConst `fst) y no)
  ++ withY "the projection function by itself, handed on" [holder, fst (fn S (.proj `S 0 (.bvar 0)))] S ofS (fun y => mkApp (fn (arrow S (arrow bool bool)) (mkApp2 (.bvar 0) y yes)) (mkConst `fst))
  ++ withY "the projection function takes the function's argument, too" [holder, fst (fn S (fn bool (mkApp (.proj `S 0 (.bvar 1)) (.bvar 0))))] S ofS (fun y => mkApp2 (mkConst `fst) y yes)
  ++ withY "the projection function has metadata in it" [holder, fst (wrap (fn S (wrap (.proj `S 0 (wrap (.bvar 0))))))] S ofS (fun y => mkApp2 (mkConst `fst) y yes)
  ++ withY "the projection function names another structure" [holder, pair `U, fst (fn S (.proj `U 0 (.bvar 0)))] S ofS (fun y => mkApp2 (mkConst `fst) y yes)
  ++ withY "the projection function takes a field that isn't there" [holder, fst (fn S (.proj `S 1 (.bvar 0)))] S ofS (fun y => mkApp2 (mkConst `fst) y yes)
  ++ withY "the projection function's argument is of another type" [holder, ind `U [(`mk, [arrow bool bool])], fst (fn S (.proj `S 0 (.bvar 0)))] S (mkApp (mkConst `U.mk) not_) (fun y => mkApp2 (mkConst `fst) y yes)
  ++ withY "metadata between two `fun`s" [] (arrow bool (arrow bool bool)) (fn bool (wrap (fn bool (.bvar 1)))) (mkApp2 · yes no)
  ++ withY "metadata between two `fun`s, false" [] (arrow bool (arrow bool bool)) (fn bool (wrap (fn bool (.bvar 0)))) (mkApp2 · yes no)
  ++ withY "metadata before each of three `fun`s and around the last one's body" [] (arrow bool (arrow bool (arrow bool bool))) (wrap (fn bool (wrap (wrap (fn bool (wrap (fn bool (wrap (.bvar 1))))))))) (mkApp3 · no yes no)
  ++ withY "metadata between two `fun`s, and one argument" [] (arrow bool (arrow bool bool)) (fn bool (wrap (fn bool (.bvar 1)))) (fun y => mkApp (fn (arrow bool bool) (mkApp (.bvar 0) no)) (mkApp y yes))
  ++ withY "metadata between two `fun`s, and three arguments" [] (arrow bool (arrow bool (arrow bool bool))) (fn bool (wrap (fn bool (wrap (fn bool (.bvar 0)))))) (mkApp3 · no no yes)
  ++ withY "metadata around the function of an application, between two arguments" [] (arrow bool (arrow bool bool)) (fn bool (fn bool (.bvar 0))) (fun y => mkApp (wrap (mkApp (wrap y) no)) yes)
  ++ withY "metadata around a recursor and between its premises" [ab] T (mkConst `T.b) (fun y => mkApp (wrap (mkApp (wrap (mkApp (wrap (mkApp (wrap (mkConst `T.rec [1])) (fn T bool))) no)) yes)) (wrap y))
  ++ withY "metadata around a constructor's fields" [pair `S] S (wrap (mkApp (wrap (mkApp (wrap (mkConst `S.mk)) (wrap yes))) no)) (.proj `S 0)

/-! ## Levels -/

def levels : List Shape :=
  let op (n : Name) (ls : List Level) (a b : Nat) := mkApp2 (mkConst n ls) (lit a) (lit b)
  withY "Nat.beq with a level" [] bool (op ``Nat.beq [1] 1 1)
  ++ withY "Nat.add with a level" [] bool (mkApp2 (mkConst ``Nat.beq) (op ``Nat.add [1] 1 1) (lit 2))
  ++ withY "Nat.succ with a level" [] bool (mkApp2 (mkConst ``Nat.beq) (mkApp (mkConst ``Nat.succ [1]) (lit 1)) (lit 2))
  ++ withY "Nat.zero with a level" [] bool (mkApp2 (mkConst ``Nat.beq) (mkConst ``Nat.zero [1]) (lit 0))
  ++ withY "Nat.zero with a level, by its cases" [] bool (cases ``Nat [yes, fn nat (fn bool no)] (mkConst ``Nat.zero [1]))
  ++ withY "a recursor with a level too many" [ab] bool (cases `T [yes, no] (mkConst `T.a) [1, 1])
  ++ withY "a recursor with a level too few" [ab] bool (cases `T [yes, no] (mkConst `T.a) [])
  ++ withY "a constructor with a level too many" [ab] T (mkConst `T.a [1]) (cases `T [yes, no])
  ++ withY "true with a level, by its cases" [] bool (mkConst ``true [1]) isTrue
  ++ withY "true with a level" [] bool (mkConst ``true [1])
  ++ withY "a definition without the level that it has" [defn `z bool yes (levelParams := [`u])] bool (mkConst `z)
  ++ withY "an abbreviation with a level more than it has" [defn `z (arrow bool bool) (fn bool yes) .abbrev [`u]] bool (mkApp (mkConst `z [1, 1]) yes)
  ++ withY "a structure's field by a function with a level that it hasn't" [pair `S, defn `fst (arrow S bool) (fn S (.proj `S 0 (.bvar 0)))] bool (mkApp (mkConst `fst [1]) (made `S))
  ++ withY "a structure's field by a function without the level that it has" [pair `S, defn `fst (arrow S bool) (fn S (.proj `S 0 (.bvar 0))) (levelParams := [`u])] bool (mkApp (mkConst `fst) (made `S))

/-! ## Variables that nothing binds, and names that nobody has -/

def loose : List Shape :=
  let b := Expr.bvar 0
  let mine (what : String) (n : Nat) (hints : ReducibilityHints) (value : Expr) (asks : Expr) : Shape := { what, decls := [f, defn `y (n.repeat (arrow bool) bool) value hints], asks }
  let y := mkConst `y
  let onT (x : Expr) := inArg (cases `T [b, b] x)
  [mine "y b names a variable past its own, in an abbreviation" 1 .abbrev (fn bool (.bvar 1)) (inArg (mkApp y b)),
    mine "y b names a variable past its own" 1 (.regular 1) (fn bool (.bvar 1)) (inArg (mkApp y b)),
    mine "y b names a variable past its own, where nothing is around it" 1 .abbrev (fn bool (.bvar 1)) (mkApp (fn bool (mkApp y no)) yes),
    mine "y a b names the outer one of two around it" 2 .abbrev (fn bool (fn bool (.bvar 3))) (mkApp2 (fn bool (fn bool (mkApp (mkConst `f) (mkApp2 y (.bvar 1) b)))) yes no),
    { what := "a rule names a variable past its own", decls := [f, ab], change := onRules ({ · with rhs := side 2 (.bvar 3) }), asks := onT (mkConst `T.a) },
    { what := "the same, and the constructor comes out of a definition", decls := [f, ab, defn `z T (mkConst `T.a)], change := onRules ({ · with rhs := side 2 (.bvar 3) }), asks := onT (mkConst `z) },
    { what := "a rule names its motive", decls := [f, ab], change := onRules ({ · with rhs := side 2 (.bvar 2) }), asks := onT (mkConst `T.a) }]
  ++ withY "a value that's a variable" [] bool b
  ++ withY "a name that nobody has, not looked at" [] bool (mkApp (fn bool yes) (mkConst `nobody))
  ++ withY "a name that nobody has" [] bool (mkConst `nobody)
  ++ withY "a free variable" [] bool (.fvar ⟨`x⟩)
  ++ withY "a hole" [] bool (.mvar ⟨`x⟩)

/-! ## What a constant is -/

def kinds : List Shape :=
  let y := mkConst `y
  let v := { name := `y, levelParams := [], type := bool, value := yes : TheoremVal }
  let decidable := mkApp (mkConst ``Decidable) true_
  withY "an unsafe definition behind a safe one" [defn `z bool yes (safety := .unsafe)] bool (mkConst `z)
  ++ withY "a partial definition behind a safe one" [defn `z bool yes (safety := .partial)] bool (mkConst `z)
  ++ withY "metadata around everything" [] bool (mkApp2 (.mdata {} (mkConst ``and)) (.mdata {} yes) (.mdata {} (.mdata {} yes)))
  ++ withY "nothing is wrong" [ab] T (mkConst `T.b) (cases `T [no, yes])
  ++ [{ what := "an unsafe definition", decls := [defn `y bool yes (safety := .unsafe)], asks := y },
    { what := "a partial definition", decls := [defn `y bool yes (safety := .partial)], asks := y },
    { what := "a theorem of type Bool", decls := [defn `y bool yes], change := (fun | .defnInfo d => .thmInfo { v with name := d.name } | c => c), asks := y },
    { what := "an axiom of type Bool", decls := [ax `y bool], asks := y },
    { what := "an opaque constant", decls := [.opaqueDecl { name := `y, levelParams := [], type := bool, value := yes, isUnsafe := false, all := [`y] }], asks := y },
    { what := "an instance that is itself, not looked at", decls := [defn `i decidable (mkConst `i)],
      asks := mkApp2 (mkConst ``or) yes (mkApp2 (mkConst ``Decidable.decide) true_ (mkConst `i)) }]

def shapes : List Shape := types ++ proofs ++ firsts ++ sames ++ steps ++ indexed ++ variables ++ rules ++ numbers ++ functions ++ levels ++ loose ++ kinds

/-- `b`, once this many steps are done. -/
def slowly (n : Nat) (b : Expr) : Expr :=
  mkApp2 (mkConst ``and) (cases ``Nat [yes, fn nat (fn bool (mkApp2 (mkConst ``and) (.bvar 0) yes))] (lit n)) b

/-- `env` with `d`, which nobody checks. -/
def add (env : Environment) (d : Declaration) : IO Environment :=
  match env.addDeclCore 0 0 d none (doCheck := false) with
  | .ok env => return env
  | .error _ => throw <| .userError s!"{d.getNames}: it can't be added"

unsafe def mayLoad_ : IO Unit := enableInitializersExecution
/-- (An import turns it off again.) -/
@[implemented_by mayLoad_] opaque mayLoad : IO Unit

/-- An import with what the modules say of their constants, by which Lean goes when it writes one over them. -/
def import_ (modules : Array Name) : IO Environment := do
  mayLoad
  importModules (modules.map ({ module := · })) {} (trustLevel := 1024) (loadExts := true) (leakEnv := true)

def write (dir : System.FilePath) (k : Nat) (s : Shape) : IO Unit := do
  let [m0, m1] := [0, 1].map fun m => Name.mkSimple s!"W{k}M{m}" | return
  let file (m : Name) := dir / s!"{m}.olean"
  let mut env ← import_ #[`Init.Prelude]
  env := env.setMainModule m0
  for d in s.decls do env ← add env d
  let data ← mkModuleData env
  -- (as a chain of one: since Lean 4.37 that's what puts the tree of the names into the file)
  saveModuleDataParts m0 #[(file m0, { data with constants := data.constants.map s.change })]
  let over ← import_ #[`Init.Prelude, m0]
  let over ← add (over.setMainModule m1) (defn `b bool (slowly 3000 s.asks) (.regular 2))
  let type := mkApp3 (mkConst ``Eq [1]) bool (mkConst `b) yes
  let over ← add over (.thmDecl { name := `t, levelParams := [], type, value := mkApp2 (mkConst ``Eq.refl [1]) bool yes })
  writeModule over (file m1)
  IO.FS.writeFile (dir / s!"W{k}.lean") s!"import {m1}\nexample : b = true := by decide +kernel\n"
  IO.FS.writeFile (dir / s!"W{k}.txt") s!"{s.what}\n"
  IO.FS.writeFile (dir / s!"W{k}.ask") (s!"{m1}\t\n" ++ if s.isForLean then s!"lean W{k}.lean\t\n" else "")

def main (args : List String) : IO Unit := do
  let [dir] := args | throw <| IO.userError "DIR"
  initSearchPath (← getBuildDir) [dir]
  for (s, k) in shapes.zipIdx do write dir k s

end OverImports

def main := OverImports.main
