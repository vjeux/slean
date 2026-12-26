import Lean
/-! spec 001 FR5: 334 kinds of small questions, each asked 40 times and then 40 times again, whose heartbeats aren't above what
stock Lean counts for them: a proof that stock Lean accepts mustn't run out of heartbeats here. A command's count says little of
that, as it's made of many kinds. (On Dec 26, 2026 `f a … a =?= f a … a` with 40 arguments would have counted 1.85 times stock
Lean's, while no command of Mathlib was above it.) The table has the largest of the counts of stock Lean 4.33.1 to 4.37.0. -/
set_option linter.unusedVariables false
open Lean Meta Elab Term

namespace Q
structure Two (α β : Type) where (a : α) (b : β)
structure Uno where
class Op (α : Type u) where op : α → α → α
instance : Op Nat := ⟨Nat.add⟩
instance [Op α] [Op β] : Op (α × β) := ⟨fun x y => (Op.op x.1 y.1, Op.op x.2 y.2)⟩
class Law (α : Type) extends Op α where law : ∀ a b : α, op a b = op b a
instance : Law Nat := ⟨Nat.add_comm⟩
class NoneOf (α : Type) where
def d1 (x : Nat) : Nat := x
def d2 (x : Nat) : Nat := d1 (d1 x)
@[reducible] def r1 (x : Nat) : Nat := x
@[irreducible] def i1 (x : Nat) : Nat := x
def m1 : Nat → Nat | 0 => 0 | n + 1 => n
def useOp (α : Type) [Op α] (a : α) : Nat := 0
def lvl.{u} (α : Sort u) : Nat := 0
def pr (p : Prop) (h : p) : Nat := 0
theorem h1 : 1 = 1 := rfl
end Q
open Q

/-- Stock Lean's counts: two for each question, in the order they're asked. -/
def leans : Array Nat := #[
  39, 17, 18, 17, 58, 57, 58, 57, 58, 57, 58, 57, 18, 17, 18, 17, 4238, 3096, 4827, 3296, 2444, 1205, 2450, 1205, 3320, 2190,
  3317, 2190, 3561, 2429, 3569, 2429, 3178, 2034, 3177, 2034, 4415, 3285, 4413, 3285, 4373, 3249, 4370, 3246, 4647, 3520, 4649,
  3520, 4907, 3770, 4906, 3770, 1424, 210, 1426, 206, 7192, 6011, 7186, 6011, 9437, 8234, 9436, 8234, 1002, 245, 996, 245, 2707,
  2032, 2717, 2032, 2926, 1725, 2962, 1725, 2945, 1692, 2939, 1696, 3189, 1947, 3081, 1866, 3191, 1949, 3070, 1868, 3946, 2732,
  3929, 2729, 2799, 1563, 2490, 1245, 3776, 2479, 3326, 2123, 3270, 2013, 3213, 2007, 3642, 2451, 3382, 2175, 3474, 2094, 3593,
  2216, 9377, 8010, 9380, 8010, 2860, 1497, 2977, 1618, 28328, 17394, 27748, 17345, 3610, 2217, 3512, 2136, 3193, 1912, 3204,
  1952, 12745, 11606, 12901, 11766, 3581, 2287, 3586, 2328, 3135, 1888, 3145, 1888, 3708, 2498, 3710, 2498, 15099, 13854, 15095,
  13850, 98, 97, 98, 97, 6207, 4292, 6202, 4293, 2510, 445, 2545, 485, 3735, 3047, 3734, 3051, 1557, 874, 1516, 834, 8019, 6798,
  9451, 7004, 9590, 8447, 9492, 8367, 48944, 43116, 40685, 39006, 4407, 4364, 3489, 3484, 10813, 10804, 4457, 4444, 10467,
  10404, 5014, 5004, 19757, 19569, 24893, 24233, 1492, 1484, 466, 444, 484, 484, 549, 524, 524, 524, 444, 444, 533, 524, 533,
  524, 536, 524, 567, 524, 568, 524, 585, 524, 572, 524, 600, 524, 565, 524, 444, 444, 451, 444, 346, 324, 466, 444, 466, 444,
  310, 284, 306, 284, 414, 404, 534, 524, 534, 524, 284, 284, 324, 324, 324, 324, 444, 444, 444, 444, 284, 284, 284, 284, 324,
  324, 444, 444, 444, 444, 284, 284, 284, 284, 508, 404, 548, 524, 634, 524, 524, 524, 1084, 1084, 604, 604, 724, 724, 724, 724,
  364, 364, 284, 284, 324, 324, 444, 444, 444, 444, 284, 284, 284, 284, 564, 564, 684, 684, 684, 684, 324, 324, 284, 284, 2124,
  2124, 1324, 1324, 1524, 1524, 684, 684, 1444, 1444, 5804, 5804, 1324, 1324, 1524, 1524, 684, 684, 1524, 1524, 2164, 2164,
  2564, 2564, 2324, 2324, 684, 684, 1484, 1484, 1244, 1244, 1364, 1364, 1564, 1564, 684, 684, 644, 644, 895, 404, 550, 524, 555,
  524, 684, 684, 1604, 1604, 8349, 8186, 1324, 1324, 1524, 1524, 684, 684, 1604, 1604, 1124, 1124, 1244, 1244, 1444, 1444, 924,
  924, 284, 284, 644, 644, 764, 764, 764, 764, 404, 404, 284, 284, 3644, 3644, 4084, 4084, 4004, 4004, 684, 684, 2164, 2164,
  832, 404, 548, 524, 994, 524, 524, 524, 1164, 1164, 13442, 13032, 1244, 1244, 22018, 21706, 524, 524, 1164, 1164, 548, 444,
  588, 564, 674, 564, 564, 564, 284, 284, 644, 644, 764, 764, 764, 764, 404, 404, 284, 284, 9008, 8750, 1324, 1324, 8847, 8587,
  684, 684, 2204, 2204, 836, 804, 466, 444, 836, 804, 546, 524, 306, 284, 724, 724, 404, 404, 724, 724, 524, 524, 284, 284, 364,
  364, 324, 324, 324, 324, 524, 524, 284, 284, 404, 404, 364, 364, 364, 364, 564, 564, 444, 444, 404, 404, 284, 284, 284, 284,
  2298, 2293, 444, 444, 902, 884, 444, 444, 902, 884, 1805, 1804, 284, 284, 907, 884, 524, 524, 901, 884, 604, 604, 484, 484,
  404, 404, 364, 364, 364, 364, 4749, 4724, 444, 444, 706, 684, 644, 644, 773, 724, 737, 724, 449, 364, 373, 364, 373, 364, 372,
  364, 372, 364, 707, 684, 627, 604, 1552, 1556, 1024, 976, 1263, 1220, 801, 771, 952, 901, 568, 524, 573, 524, 4600, 4578,
  1645, 1644, 1085, 1084, 3185, 3184, 3127, 3117, 3387, 3377, 2226, 2206, 2361, 2333, 637, 524, 686, 524, 22170, 22071, 10045,
  10044, 5285, 5284, 17474, 17474, 23824, 23781, 23997, 24005, 14651, 14643, 14746, 14784, 1284, 524, 1722, 524, 178481, 178518,
  508, 484, 524, 524, 644, 644, 444, 444, 284, 284, 1100, 1084, 20177, 20184, 17718, 17662, 306, 72, 2722, 2484, 1655, 57, 4122,
  2524, 306, 56, 2708, 2484, 156, 26, 1392, 1284, 170, 26, 1408, 1284, 309, 55, 2694, 2444, 931, 86, 4488, 3684, 308, 55, 2690,
  2444, 120, 86, 3492, 3481, 525, 488, 1484, 1430]

/-- How many counts have been taken, and those above stock Lean's, by more than a twentieth and one heartbeat a question. -/
class Asked where
  ref : IO.Ref (Nat × Array String)

variable [Asked]

def N := 40
def nat := Lean.mkConst ``Nat
def arr (f : Nat → MetaM Expr) : MetaM (Array Expr) := (Array.range N).mapM f
def beats (x : MetaM Unit) : MetaM Nat := do
  let h0 ← IO.getNumHeartbeats
  x
  return (← IO.getNumHeartbeats) - h0

/-- Asks `x` twice, first with empty caches. -/
def ask (what : String) (x : MetaM Unit) : MetaM Unit := do
  let s ← saveState
  modifyThe Meta.State fun s => { s with cache := {} }
  let a ← beats (try x catch _ => pure ())
  s.restore
  let b ← beats (try x catch _ => pure ())
  s.restore
  let (i, _) ← Asked.ref.get
  Asked.ref.modify fun (i, above) => (i + 2, above)
  for (count, lean, when) in [(a, leans[i]!, ""), (b, leans[i + 1]!, ", again")] do
    if count * 20 > lean * 21 + 40 then
      Asked.ref.modify fun (i, above) => (i, above.push s!"{what}{when}: {count}, stock Lean {lean}")

/-- `isDefEq (g a…) (g b…)`, with `a` and `b` by number. -/
def de (what : String) (ty : Expr) (a b : Nat → MetaM Expr) : MetaM Unit := do
  let as ← arr a; let bs ← arr b
  let gty := as.foldl (init := nat) fun t _ => .forallE `x ty t .default
  withLocalDeclD `g gty fun g => do
    let (l, r) := (mkAppN g as, mkAppN g bs)
    ask s!"de {what}" (discard <| isDefEq l r)
    ask s!"de {what}, turned" (discard <| isDefEq r l)

def each (what : String) (es : Array Expr) (f : Expr → MetaM Unit) : MetaM Unit := ask what (es.forM f)
def lit (n : Nat) : Expr := mkRawNatLit n
def ofNat (n : Nat) : Expr := mkNatLit n
def app (f : Name) (xs : List Expr) : Expr := mkAppN (Lean.mkConst f) xs.toArray

set_option maxRecDepth 100000
run_meta Term.TermElabM.run' do
  let asked ← IO.mkRef (0, #[])
  letI : Asked := ⟨asked⟩
  withLocalDeclD `a nat fun a => withLocalDeclD `b nat fun b => do
  let nn := Lean.mkForall `a .default nat nat
  let nnn := Lean.mkForall `a .default nat nn
  withLocalDeclD `f nn fun f => withLocalDeclD `h nnn fun h => do
  withLocalDeclD `t (mkApp2 (Lean.mkConst ``Two) nat nat) fun t => withLocalDeclD `o (Lean.mkConst ``Uno) fun o => do
  withLetDecl `v nat (ofNat 5) fun v => withLocalDeclD `p (mkSort .zero) fun p => withLocalDeclD `hp p
      fun hp => withLocalDeclD `hq p fun hq => do
  let two := mkApp2 (Lean.mkConst ``Two) nat nat
  let mk (x y : Expr) := mkApp4 (Lean.mkConst ``Two.mk) nat nat x y
  let mv (ty : Expr) : MetaM Expr := mkFreshExprMVar ty
  -- One answer at once.
  de "equal variables" nat (fun _ => return a) (fun _ => return a)
  de "a constant" nat (fun _ => return Lean.mkConst ``Nat.zero) (fun _ => return Lean.mkConst ``Nat.zero)
  de "equal applications" nat (fun i => return mkApp f (lit i)) (fun i => return mkApp f (lit i))
  de "literals" nat (fun i => return lit i) (fun i => return lit i)
  de "literals and ofNat" nat (fun i => return lit i) (fun i => return ofNat i)
  de "metadata" nat (fun _ => return .mdata {} a) (fun _ => return a)
  de "?m = a" nat (fun _ => mv nat) (fun _ => return a)
  de "?m = f a" nat (fun _ => mv nat) (fun _ => return mkApp f a)
  de "?m = 3" nat (fun _ => mv nat) (fun _ => return ofNat 3)
  de "?m = f ?n" nat (fun _ => mv nat) (fun _ => return mkApp f (← mv nat))
  de "?m = ?n" nat (fun _ => mv nat) (fun _ => mv nat)
  de "?f a = f a" nat (fun _ => return mkApp (← mv (← mkArrow nat nat)) a) (fun _ => return mkApp f a)
  de "?f a = h b a" nat (fun _ => return mkApp (← mv (← mkArrow nat nat)) a) (fun _ => return mkApp2 h b a)
  de "?f a = b" nat (fun _ => return mkApp (← mv (← mkArrow nat nat)) a) (fun _ => return b)
  de "f ?m = f a" nat (fun _ => return mkApp f (← mv nat)) (fun _ => return mkApp f a)
  de "h ?m ?n = h a b" nat (fun _ => return mkApp2 h (← mv nat) (← mv nat)) (fun _ => return mkApp2 h a b)
  de "a proof" p (fun _ => return hp) (fun _ => return hq)
  de "theorems" (mkSort .zero) (fun _ => return mkApp3 (Lean.mkConst ``Eq [1]) nat (mkApp2 (Lean.mkConst ``pr) p hp) a)
      (fun _ => return mkApp3 (Lean.mkConst ``Eq [1]) nat (mkApp2 (Lean.mkConst ``pr) p hq) a)
  de "a let variable" nat (fun _ => return v) (fun _ => return ofNat 5)
  de "id a = a" nat (fun _ => return mkApp2 (Lean.mkConst ``id [1]) nat a) (fun _ => return a)
  de "d1 a = a" nat (fun _ => return app ``d1 [a]) (fun _ => return a)
  de "r1 a = a" nat (fun _ => return app ``r1 [a]) (fun _ => return a)
  de "d2 a = d1 a" nat (fun _ => return app ``d2 [a]) (fun _ => return app ``d1 [a])
  de "beta" nat (fun _ => return mkApp (.lam `x nat (.bvar 0) .default) a) (fun _ => return a)
  de "(a, b).1 = a" nat (fun _ => return mkProj ``Two 0 (mk a b)) (fun _ => return a)
  de "projection function" nat (fun _ => return mkApp3 (Lean.mkConst ``Two.a) nat nat (mk a b)) (fun _ => return a)
  de "t.1 = t.1" nat (fun _ => return mkProj ``Two 0 t) (fun _ => return mkApp3 (Lean.mkConst ``Two.a) nat nat t)
  de "eta structure" two (fun _ => return t) (fun _ => return mk (mkProj ``Two 0 t) (mkProj ``Two 1 t))
  de "constructors" two (fun _ => return mk a (← mv nat)) (fun _ => return mk a b)
  de "one element" (Lean.mkConst ``Uno) (fun _ => return o) (fun _ => return Lean.mkConst ``Uno.mk)
  de "matcher" nat (fun i => return app ``m1 [ofNat (i + 1)]) (fun i => return ofNat i)
  de "matcher on succ" nat (fun _ => return app ``m1 [app ``Nat.succ [a]]) (fun _ => return a)
  de "a + 1 = succ a" nat (fun _ => return mkNatAdd a (ofNat 1)) (fun _ => return app ``Nat.succ [a])
  de "a + b = ?m + b" nat (fun _ => return mkNatAdd a b) (fun _ => return mkNatAdd (← mv nat) b)
  de "Op.op a b = a + b" nat (fun _ => return mkApp4 (Lean.mkConst ``Op.op [0]) nat (Lean.mkConst ``instOpNat) a b)
      (fun _ => return app ``Nat.add [a, b])
  de "2 + 3 = 5" nat (fun _ => return mkNatAdd (ofNat 2) (ofNat 3)) (fun _ => return ofNat 5)
  de "irreducible" nat (fun _ => return app ``i1 [a]) (fun _ => return app ``i1 [.mdata {} a])
  de "lists" (mkApp (Lean.mkConst ``List [0]) nat) (fun _ => mkListLit nat [a, b, a]) (fun _ => do mkListLit nat [a, ← mv nat, a])
  let fn ← mkArrow nat nat
  de "lambda" fn (fun _ => return .lam `x nat (mkApp f (.bvar 0)) .default)
      (fun _ => return .lam `x nat (mkApp f (.bvar 0)) .implicit)
  de "lambda, ?m" fn (fun _ => return .lam `x nat (mkApp f (.bvar 0)) .default)
      (fun _ => return .lam `x nat (mkApp (← mv fn) (.bvar 0)) .default)
  de "eta" fn (fun _ => return .lam `x nat (mkApp f (.bvar 0)) .default) (fun _ => return f)
  de "types" (mkSort 1) (fun _ => return fn) (fun _ => do mkArrow nat (← mv (mkSort 1)))
  de "a sort" (mkSort 2) (fun _ => return mkSort 1) (fun _ => return mkSort (← mkFreshLevelMVar))
  de "levels" nat (fun _ => return mkApp (Lean.mkConst ``lvl [1]) nat)
      (fun _ => return mkApp (Lean.mkConst ``lvl [← mkFreshLevelMVar]) nat)
  de "an instance" nat (fun _ => return mkApp3 (Lean.mkConst ``useOp) nat (Lean.mkConst ``instOpNat) a)
      (fun _ => return mkApp3 (Lean.mkConst ``useOp) nat (← mkFreshExprMVar (mkApp (Lean.mkConst ``Op [0]) nat) .synthetic) a)
  de "an instance to find" nat
      (fun _ => do
        let m ← mkFreshExprMVar (mkApp (Lean.mkConst ``Op [0]) nat) .synthetic
        return mkApp4 (Lean.mkConst ``Op.op [0]) nat m a b)
      (fun _ => return app ``Nat.add [a, b])
  -- No.
  for (what, x, y) in [
      ("a = b", a, b), ("zero = succ", Lean.mkConst ``Nat.zero, app ``Nat.succ [a]), ("d1 a = d1 b", app ``d1 [a], app ``d1 [b]),
      ("3 = 4", ofNat 3, ofNat 4), ("f a = f b", mkApp f a, mkApp f b), ("a = succ a", a, app ``Nat.succ [a]),
      ("m1 a = a", app ``m1 [a], a), ("1 + a = a", mkNatAdd (ofNat 1) a, a)] do
    each s!"no {what}" (Array.replicate N x) fun x => discard <| isDefEq x y
  each "opaque" (← arr fun _ => mkFreshExprMVar nat .syntheticOpaque) fun m => discard <| isDefEq m a
  -- Types.
  for (what, x) in [
      ("a variable", a), ("a constant", Lean.mkConst ``Nat.zero), ("a constant with levels", Lean.mkConst ``Prod [0, 0]),
      ("a sort", mkSort 1), ("a literal", lit 3), ("an application", mkApp f a), ("two arguments", mkApp2 h a b),
      ("dependent", mk a b), ("a projection", mkProj ``Two 0 t), ("a lambda", .lam `x nat (mkApp f (.bvar 0)) .default),
      ("two binders", .lam `x nat (.lam `y nat (mkApp2 h (.bvar 0) (.bvar 1)) .default) .default), ("an arrow", fn),
      ("two arrows", ← mkArrow nat fn), ("a let", .letE `x nat a (mkApp f (.bvar 0)) false), ("metadata", .mdata {} a)] do
    each s!"infer {what}" (Array.replicate N x) fun x => discard <| inferType x
  each "infer a metavariable" (← arr fun _ => mv nat) fun x => discard <| inferType x
  -- Reductions.
  for (what, x) in [
      ("a variable", a), ("a constant", Lean.mkConst ``Nat.zero), ("a sort", mkSort 1), ("a literal", lit 3), ("ofNat", ofNat 3),
      ("an application", mkApp f a), ("a lambda", .lam `x nat (.bvar 0) .default),
      ("beta", mkApp (.lam `x nat (.bvar 0) .default) a), ("d1", app ``d1 [a]), ("d2", app ``d2 [a]), ("r1", app ``r1 [a]),
      ("i1", app ``i1 [a]), ("matcher", app ``m1 [ofNat 3]), ("stuck matcher", app ``m1 [a]),
      ("a projection", mkProj ``Two 0 (mk a b)), ("stuck projection", mkProj ``Two 0 t),
      ("projection function", mkApp3 (Lean.mkConst ``Two.a) nat nat (mk a b)), ("a sum", mkNatAdd (ofNat 2) (ofNat 3)),
      ("a stuck sum", mkNatAdd a (ofNat 3)), ("a let variable", v), ("a let", .letE `x nat a (mkApp f (.bvar 0)) false),
      ("a class's function", mkApp4 (Lean.mkConst ``Op.op [0]) nat (Lean.mkConst ``instOpNat) a b)] do
    each s!"whnf {what}" (Array.replicate N x) fun x => discard <| whnf x
    each s!"whnfR {what}" (Array.replicate N x) fun x => discard <| whnfR x
    each s!"whnfI {what}" (Array.replicate N x) fun x => discard <| whnfI x
    each s!"whnfCore {what}" (Array.replicate N x) fun x => discard <| whnfCore x
    each s!"unfold {what}" (Array.replicate N x) fun x => discard <| unfoldDefinition? x
  -- The rest.
  for (what, x) in [
      ("a variable", a), ("a proof", hp), ("a proposition", p), ("a type", nat), ("an arrow", fn), ("an application", mkApp f a),
      ("a theorem", Lean.mkConst ``h1), ("Eq", mkApp3 (Lean.mkConst ``Eq [1]) nat a b)] do
    each s!"isProp {what}" (Array.replicate N x) fun x => discard <| isProp x
    each s!"isProof {what}" (Array.replicate N x) fun x => discard <| isProof x
    each s!"isType {what}" (Array.replicate N x) fun x => discard <| isType x
    each s!"check {what}" (Array.replicate N x) fun x => check x
    each s!"isClass {what}" (Array.replicate N x) fun x => discard <| isClass? x
  for (what, x) in [("a type", nat), ("a proposition", p), ("an arrow", fn), ("Eq", mkApp3 (Lean.mkConst ``Eq [1]) nat a b)] do
    each s!"getLevel {what}" (Array.replicate N x) fun x => discard <| getLevel x
  for (what, x) in [
      ("a variable", f), ("a constant", Lean.mkConst ``Nat.add), ("levels", Lean.mkConst ``Prod.mk [0, 0]),
      ("Two.mk", Lean.mkConst ``Two.mk), ("Op.op", Lean.mkConst ``Op.op [0])] do
    each s!"funinfo {what}" (Array.replicate N x) fun x => discard <| getFunInfo x
  for n in [1, 5, 40] do
    withLocalDeclsD (Array.replicate n (`x, fun _ => pure nat)) fun xs => do
      let e := xs.foldl (fun e x => mkApp2 h e x) a
      each s!"mkLambda {n}" (Array.replicate N e) fun e => discard <| mkLambdaFVars xs e
      each s!"mkForall {n}" (Array.replicate N e) fun e => discard <| mkForallFVars xs nat
      let m ← mv nat
      each s!"mkLambda {n}, ?m" (Array.replicate N (mkApp2 h e m)) fun e => discard <| mkLambdaFVars xs e
      let ty ← mkForallFVars xs nat
      each s!"forall telescope {n}" (Array.replicate N ty) fun ty => forallTelescope ty fun _ _ => pure ()
      each s!"forall telescope reducing {n}" (Array.replicate N ty) fun ty => forallTelescopeReducing ty fun _ _ => pure ()
      each s!"meta telescope {n}" (Array.replicate N ty) fun ty => discard <| forallMetaTelescope ty
      each s!"meta telescope reducing {n}" (Array.replicate N ty) fun ty => discard <| forallMetaTelescopeReducing ty
      each s!"infer lambda {n}" (Array.replicate N (← mkLambdaFVars xs e)) fun e => discard <| inferType e
      each s!"infer forall {n}" (Array.replicate N ty) fun e => discard <| inferType e
      each s!"check lambda {n}" (Array.replicate N (← mkLambdaFVars xs e)) fun e => check e
  let ms ← arr fun _ => mv nat
  for m in ms do m.mvarId!.assign a
  each "instantiate ?m" ms fun m => discard <| instantiateMVars m
  each "instantiate f ?m" (ms.map (mkApp f ·)) fun m => discard <| instantiateMVars m
  each "instantiate h ?m ?m" (ms.map fun m => mkApp2 h m (mkApp f m)) fun m => discard <| instantiateMVars m
  each "instantiate unassigned" (← arr fun _ => mv nat) fun m => discard <| instantiateMVars m
  each "instantiate nothing" (Array.replicate N (mkApp f a)) fun m => discard <| instantiateMVars m
  let sum := (List.range 10).foldl (fun e _ => mkNatAdd e a) b
  each "kabstract" (Array.replicate N sum) fun e => discard <| kabstract e a
  each "kabstract ?m" (Array.replicate N sum) fun e => do discard <| kabstract e (mkApp f (← mv nat))
  each "kabstract a + ?m" (Array.replicate N sum) fun e => do discard <| kabstract e (mkNatAdd (← mv nat) (← mv nat))
  -- Instances.
  let pair := mkApp2 (Lean.mkConst ``Prod [0, 0]) nat nat
  for (what, x) in [
      ("Op Nat", mkApp (Lean.mkConst ``Op [0]) nat), ("Op (Nat × Nat)", mkApp (Lean.mkConst ``Op [0]) pair),
      ("Law Nat", mkApp (Lean.mkConst ``Law) nat), ("none", mkApp (Lean.mkConst ``NoneOf) nat),
      ("Law (Nat × Nat)", mkApp (Lean.mkConst ``Law) pair), ("Inhabited Nat", mkApp (Lean.mkConst ``Inhabited [1]) nat),
      ("Decidable", mkApp (Lean.mkConst ``Decidable) (mkApp3 (Lean.mkConst ``Eq [1]) nat a b)),
      ("Add Nat", mkApp (Lean.mkConst ``Add [0]) nat), ("no class", nat)] do
    ask s!"synth {what}" (do try discard <| synthInstance? x catch _ => pure ())
    each s!"synth {what}, again" (Array.replicate N x) fun x => do try discard <| synthInstance? x catch _ => pure ()
  ask "synth ?" (do discard <| trySynthInstance (mkApp (Lean.mkConst ``Op [0]) (← mv (mkSort 1))))
  ask "synth ? × ?"
      (do discard <| trySynthInstance (mkApp (Lean.mkConst ``Op [0]) (mkApp2 (Lean.mkConst ``Prod [0, 0]) (← mv (mkSort 1)) nat)))
  let (n, above) ← asked.get
  above.forM (IO.println ·)
  IO.println s!"{n / 2} kinds of questions, {above.size} counts above stock Lean's"
