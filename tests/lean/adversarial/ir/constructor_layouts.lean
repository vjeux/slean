/-!
Adversarial IR test (spec 006 FR16, spec 015 FR23, spec 047 FR8): constructor layouts. A constructor
keeps its objects first, then `USize`, then its other scalars by size, so a field's offset depends
on every other field; compiled code also splits, flattens and reuses constructors. Structures mix
every scalar width in every order, nest in one another, in pairs, options and arrays, and are
updated one field at a time; enumerations cross the 256-constructor limit of a byte tag; types with
one relevant field are represented by it. Each value goes through functions the compiler cannot
see through, and every field is read back after every update.
-/

structure Mixed where
  a : UInt8
  b : Nat
  c : UInt64
  d : Bool
  e : Float
  f : UInt16
  g : USize
  h : String
  i : UInt32
  j : Char
  k : Float32
  l : Int8
  m : Int64
  deriving Repr, BEq, Inhabited

@[noinline] def mkMixed (n : Nat) : Mixed :=
  { a := n.toUInt8, b := n * 1000000007 * 1000000007, c := n.toUInt64 * 0x9E3779B97F4A7C15, d := n % 3 == 0,
    e := n.toFloat / 7, f := (n * 31).toUInt16, g := n.toUSize * 12345678901, h := toString n,
    i := (n * 65537).toUInt32, j := Char.ofNat (0x4e00 + n % 1000), k := n.toFloat32 * 0.5, l := (n : Int).toInt8,
    m := -(n.toUInt64.toInt64) * 1000003 }

/-! Every field updated alone, on a value only the update holds and on one held elsewhere. -/
@[noinline] def updates (m : Mixed) : List Mixed := [
  { m with a := m.a + 1 }, { m with b := m.b + 1 }, { m with c := ~~~m.c }, { m with d := !m.d },
  { m with e := -m.e }, { m with f := m.f * 2 }, { m with g := m.g ^^^ 0xff }, { m with h := m.h ++ "!" },
  { m with i := m.i - 7 }, { m with j := 'x' }, { m with k := m.k + 1 }, { m with l := -m.l },
  { m with m := m.m / 3 }, { m with a := 0, c := 1, f := 2, i := 3, d := true }]

@[noinline] def chain (n : Nat) (m : Mixed) : Mixed :=
  match n with
  | 0 => m
  | n + 1 => chain n { m with
      a := m.a + m.f.toUInt8, c := m.c * 31 + m.i.toUInt64, d := m.d != (m.c % 2 == 0), e := m.e + 0.25,
      f := m.f + 257, g := m.g + m.a.toUSize, i := m.i ^^^ m.c.toUInt32, j := Char.ofNat (m.j.toNat + 1),
      k := m.k * 0.5, l := m.l + 3, m := m.m - m.l.toInt64 }

/-! Scalar-only structures, nested in one another at different offsets. -/

structure P8 where
  x : UInt8
  y : UInt8
  deriving Repr, BEq, Inhabited, Hashable
structure Vec3 where
  x : Float
  y : Float
  z : Float
  deriving Repr, BEq, Inhabited
structure Particle where
  tag : UInt8
  pos : Vec3
  alive : Bool
  vel : Vec3
  mass : Float
  id : UInt32
  corner : P8
  deriving Repr, BEq, Inhabited
structure Pack where
  p : Particle
  q : Particle
  w : UInt16
  deriving Repr, BEq, Inhabited

@[noinline] def mkParticle (n : Nat) : Particle :=
  { tag := n.toUInt8, pos := ⟨n.toFloat, n.toFloat * 2, -n.toFloat⟩, alive := n % 2 == 1,
    vel := ⟨0.5, -0.25, n.toFloat⟩, mass := 1 + n.toFloat, id := n.toUInt32 * 1000, corner := ⟨n.toUInt8 + 1, n.toUInt8 + 2⟩ }

@[noinline] def step (p : Particle) (dt : Float) : Particle :=
  { p with
    pos := { x := p.pos.x + p.vel.x * dt, y := p.pos.y + p.vel.y * dt, z := p.pos.z + p.vel.z * dt }
    vel := { p.vel with y := p.vel.y - 9.75 * dt }
    alive := p.alive && p.pos.z < 1000
    corner := { p.corner with x := p.corner.x + 1 } }
@[noinline] def steps (n : Nat) (p : Particle) : Particle := n.fold (fun _ _ p => step p 0.125) p
@[noinline] def swapPack (s : Pack) : Pack := { p := s.q, q := s.p, w := s.w + 1 }
@[noinline] def tweakPack (s : Pack) : Pack :=
  { s with p.pos.x := s.q.pos.z, q.vel.y := s.p.vel.x, q.corner.y := s.p.corner.x, p.id := s.q.id + 1 }

/-! Structures in pairs, options and sums; pairs of scalars. -/

@[noinline] def pairUp (n : Nat) : (Particle × UInt64) × Option (P8 × Float) × (UInt16 × Bool × Char) :=
  ((mkParticle n, n.toUInt64), if n % 2 == 0 then some (⟨n.toUInt8, 9⟩, n.toFloat) else none, (n.toUInt16, n > 3, 'ω'))
@[noinline] def rotatePair (x : (Particle × UInt64) × Option (P8 × Float) × (UInt16 × Bool × Char)) :
    Option (P8 × Float) × (Particle × UInt64) × (UInt16 × Bool × Char) :=
  match x with
  | ((p, k), o, (a, b, c)) => (o.map fun (q, f) => ({ q with y := q.x }, f * 2), ({ p with mass := k.toFloat }, k + 1), (a + 1, !b, c))

/-! One relevant field: the type is represented by it. -/

structure Wrap (α : Type) where
  val : α
  prop : True := trivial
def Wrap.map (f : α → β) (w : Wrap α) : Wrap β := ⟨f w.val, trivial⟩
@[noinline] def wrapU64 (n : UInt64) : Wrap UInt64 := ⟨n * 3, trivial⟩
@[noinline] def fins (n : Nat) : List (Fin 300) := [Fin.ofNat 300 n, Fin.ofNat 300 (n * 7), ⟨n % 300, Nat.mod_lt _ (by decide)⟩]
@[noinline] def subs (n : Nat) : { x : UInt64 // x ≠ 0 } := if h : n.toUInt64 ≠ 0 then ⟨n.toUInt64, h⟩ else ⟨1, by decide⟩

/-! Constructors: more than one, with and without objects, and enumerations of 3 and 300. -/

inductive Shape where
  | unit
  | circle (r : Float) (id : UInt8)
  | poly (n : Nat) (sides : Array UInt32) (closed : Bool)
  | tagged (c : Char) (s : String) (w : USize)
  | nested (l : Shape) (k : UInt16) (r : Shape)
  deriving Repr, Inhabited, BEq
@[noinline] def grow (n : Nat) (s : Shape) : Shape :=
  match n, s with
  | 0, s => s
  | n + 1, .unit => grow n (.circle 1.5 3)
  | n + 1, .circle r id => grow n (.poly id.toNat #[r.toUInt32, 7] (r > 1))
  | n + 1, .poly k s c => grow n (.tagged (if c then 'y' else 'n') (toString (k, s)) s.size.toUSize)
  | n + 1, .tagged c s w => grow n (.nested (.circle s.length.toFloat c.toNat.toUInt8) w.toUInt16 .unit)
  | n + 1, .nested l k r => .nested (grow n l) (k + 1) (grow n r)

inductive Dir where | n | e | s | w
  deriving Repr, BEq, DecidableEq, Hashable, Ord
@[noinline] def Dir.turn : Dir → Dir | .n => .e | .e => .s | .s => .w | .w => .n
@[noinline] def Dir.turns (k : Nat) (d : Dir) : Dir := k.fold (fun _ _ d => d.turn) d

/-- An enumeration of 300 constructors: its tag needs two bytes. -/
inductive Big where
  | c0 | c1 | c2 | c3 | c4 | c5 | c6 | c7 | c8 | c9 | c10 | c11 | c12 | c13 | c14 | c15 | c16
  | c17 | c18 | c19 | c20 | c21 | c22 | c23 | c24 | c25 | c26 | c27 | c28 | c29 | c30 | c31 | c32
  | c33 | c34 | c35 | c36 | c37 | c38 | c39 | c40 | c41 | c42 | c43 | c44 | c45 | c46 | c47 | c48
  | c49 | c50 | c51 | c52 | c53 | c54 | c55 | c56 | c57 | c58 | c59 | c60 | c61 | c62 | c63 | c64
  | c65 | c66 | c67 | c68 | c69 | c70 | c71 | c72 | c73 | c74 | c75 | c76 | c77 | c78 | c79 | c80
  | c81 | c82 | c83 | c84 | c85 | c86 | c87 | c88 | c89 | c90 | c91 | c92 | c93 | c94 | c95 | c96
  | c97 | c98 | c99 | c100 | c101 | c102 | c103 | c104 | c105 | c106 | c107 | c108 | c109 | c110
  | c111 | c112 | c113 | c114 | c115 | c116 | c117 | c118 | c119 | c120 | c121 | c122 | c123
  | c124 | c125 | c126 | c127 | c128 | c129 | c130 | c131 | c132 | c133 | c134 | c135 | c136
  | c137 | c138 | c139 | c140 | c141 | c142 | c143 | c144 | c145 | c146 | c147 | c148 | c149
  | c150 | c151 | c152 | c153 | c154 | c155 | c156 | c157 | c158 | c159 | c160 | c161 | c162
  | c163 | c164 | c165 | c166 | c167 | c168 | c169 | c170 | c171 | c172 | c173 | c174 | c175
  | c176 | c177 | c178 | c179 | c180 | c181 | c182 | c183 | c184 | c185 | c186 | c187 | c188
  | c189 | c190 | c191 | c192 | c193 | c194 | c195 | c196 | c197 | c198 | c199 | c200 | c201
  | c202 | c203 | c204 | c205 | c206 | c207 | c208 | c209 | c210 | c211 | c212 | c213 | c214
  | c215 | c216 | c217 | c218 | c219 | c220 | c221 | c222 | c223 | c224 | c225 | c226 | c227
  | c228 | c229 | c230 | c231 | c232 | c233 | c234 | c235 | c236 | c237 | c238 | c239 | c240
  | c241 | c242 | c243 | c244 | c245 | c246 | c247 | c248 | c249 | c250 | c251 | c252 | c253
  | c254 | c255 | c256 | c257 | c258 | c259 | c260 | c261 | c262 | c263 | c264 | c265 | c266
  | c267 | c268 | c269 | c270 | c271 | c272 | c273 | c274 | c275 | c276 | c277 | c278 | c279
  | c280 | c281 | c282 | c283 | c284 | c285 | c286 | c287 | c288 | c289 | c290 | c291 | c292
  | c293 | c294 | c295 | c296 | c297 | c298 | c299
  deriving DecidableEq
def Big.all : Array Big := (Array.range 300).map Big.ofNat
@[noinline] def bigNext (b : Big) : Big := Big.ofNat ((b.ctorIdx + 257) % 300)
@[noinline] def bigIs (b : Big) : Nat := match b with | .c0 => 1000 | .c255 => 2000 | .c256 => 3000 | .c299 => 4000 | b => b.ctorIdx
structure HoldsBig where
  b : Big
  t : UInt8
  d : Dir
  deriving DecidableEq
@[noinline] def bump (h : HoldsBig) : HoldsBig := { h with b := bigNext h.b, t := h.t - 1 }

def main : IO Unit := do
  for n in [0, 1, 6, 255, 256, 1000] do
    let m := mkMixed n
    IO.println s!"{repr m}"
    IO.println s!"  {repr (updates m)}"
    IO.println s!"  {repr (chain (n % 7) m)} {m == mkMixed n} {(updates m).map (· == m)}"
  for n in [0, 1, 5, 200] do
    let p := mkParticle n
    IO.println s!"{repr (steps n p)} {repr (p.corner, p.id)}"
    let s : Pack := { p, q := step (mkParticle (n + 1)) 1, w := 7 }
    IO.println s!"{repr (swapPack s)}\n{repr (tweakPack s)}\n{repr (swapPack (tweakPack (swapPack s)))}"
    IO.println s!"{repr (rotatePair (pairUp n))}"
  IO.println s!"{((wrapU64 5).map (· + 1)).val} {(wrapU64 (0 - 1)).val} {fins 299} {fins 1000} {(subs 0).val} {(subs 77).val}"
  for k in [0, 1, 2, 3, 4, 5, 6, 9] do
    IO.println s!"{repr (grow k .unit)}"
  IO.println s!"{repr ((List.range 6).map (Dir.turns · .n))} {Dir.n == .e} {repr (compare Dir.s Dir.e)}"
  IO.println s!"{Big.all.size} {(Big.all.map bigIs).foldl (· + ·) 0} {(Big.all.map (bigNext · |> bigIs)).foldl (fun h x => h * 31 % 1000003 + x) 7}"
  IO.println s!"{Big.all.toList.countP (fun b => decide (b = bigNext b))} {bigIs (bigNext Big.c299)} {bigIs (bigNext (bigNext Big.c0))}"
  let h := (List.range 300).foldl (fun h _ => bump h) (⟨.c255, 0, .s⟩ : HoldsBig)
  IO.println s!"{bigIs h.b} {h.t} {repr h.d} {decide (h = ⟨.c255, 212, .s⟩)} {decide (bump h = h)}"

#eval main
