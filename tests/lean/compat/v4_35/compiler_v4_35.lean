/-!
spec 036 FR5 (Layer 2, v4.35): the code generator at Lean v4.35.0's `Lean/Compiler`. Each block's
IR (after `ExplicitRC` and `ToIR`), mono code or message is what stock v4.35.0 prints:
- `ExplicitRC` collects the derived values of a declaration before its liveness pass
  (`CollectDerivedValInfo`): values projected from a borrowed parameter, or read from a borrowed
  array, stay borrowed, constants are borrowed by nature, and a `reset` target is owned;
- `ToIR` draws variable and join point indices from one counter (`nextId`);
- `Simp.addDefaultAlt` folds the most frequent alternative into `default` (the first one on a
  tie, `getMaxOccs`);
- a constructor with 256 fields is rejected (`maxCtorFields`, no spill objects).
-/

structure Pair where
  fst : List Nat
  snd : String

set_option trace.compiler.ir.result true in
def projBorrowed (p : @& Pair) : Nat :=
  p.snd.length + p.fst.length

set_option trace.compiler.ir.result true in
def getBorrowed (xs : @& Array String) (i : Nat) : Nat :=
  xs[i]!.length + xs[i+1]!.length

def someList : List Nat := [1, 2, 3]

set_option trace.compiler.ir.result true in
def useConstant (n : Nat) : List Nat :=
  if n == 0 then someList else n :: someList

set_option trace.compiler.ir.result true in
def joinPoint (x : Nat) (s : String) : String :=
  let y := if x > 3 then s ++ "a" else s ++ "b"
  y ++ y ++ toString x

set_option trace.compiler.ir.result true in
def mapSucc : List Nat → List Nat
  | [] => []
  | x :: xs => (x + 1) :: mapSucc xs

inductive Four where
  | a | b | c | d

set_option trace.Compiler.saveMono true in
def tieAlts : Four → Nat
  | .a => 10
  | .b => 10
  | .c => 20
  | .d => 20

set_option trace.Compiler.saveMono true in
def mostAlts : Four → Nat
  | .a => 10
  | .b => 20
  | .c => 20
  | .d => 20

/-- error: constructor 'Big256.mk' has too many fields -/
#guard_msgs in
structure Big256 where
  mk ::
  (f0 f1 f2 f3 f4 f5 f6 f7 : Nat)
  (f8 f9 f10 f11 f12 f13 f14 f15 : Nat)
  (f16 f17 f18 f19 f20 f21 f22 f23 : Nat)
  (f24 f25 f26 f27 f28 f29 f30 f31 : Nat)
  (f32 f33 f34 f35 f36 f37 f38 f39 : Nat)
  (f40 f41 f42 f43 f44 f45 f46 f47 : Nat)
  (f48 f49 f50 f51 f52 f53 f54 f55 : Nat)
  (f56 f57 f58 f59 f60 f61 f62 f63 : Nat)
  (f64 f65 f66 f67 f68 f69 f70 f71 : Nat)
  (f72 f73 f74 f75 f76 f77 f78 f79 : Nat)
  (f80 f81 f82 f83 f84 f85 f86 f87 : Nat)
  (f88 f89 f90 f91 f92 f93 f94 f95 : Nat)
  (f96 f97 f98 f99 f100 f101 f102 f103 : Nat)
  (f104 f105 f106 f107 f108 f109 f110 f111 : Nat)
  (f112 f113 f114 f115 f116 f117 f118 f119 : Nat)
  (f120 f121 f122 f123 f124 f125 f126 f127 : Nat)
  (f128 f129 f130 f131 f132 f133 f134 f135 : Nat)
  (f136 f137 f138 f139 f140 f141 f142 f143 : Nat)
  (f144 f145 f146 f147 f148 f149 f150 f151 : Nat)
  (f152 f153 f154 f155 f156 f157 f158 f159 : Nat)
  (f160 f161 f162 f163 f164 f165 f166 f167 : Nat)
  (f168 f169 f170 f171 f172 f173 f174 f175 : Nat)
  (f176 f177 f178 f179 f180 f181 f182 f183 : Nat)
  (f184 f185 f186 f187 f188 f189 f190 f191 : Nat)
  (f192 f193 f194 f195 f196 f197 f198 f199 : Nat)
  (f200 f201 f202 f203 f204 f205 f206 f207 : Nat)
  (f208 f209 f210 f211 f212 f213 f214 f215 : Nat)
  (f216 f217 f218 f219 f220 f221 f222 f223 : Nat)
  (f224 f225 f226 f227 f228 f229 f230 f231 : Nat)
  (f232 f233 f234 f235 f236 f237 f238 f239 : Nat)
  (f240 f241 f242 f243 f244 f245 f246 f247 : Nat)
  (f248 f249 f250 f251 f252 f253 f254 f255 : Nat)

structure Big255 where
  mk ::
  (f0 f1 f2 f3 f4 f5 f6 f7 : Nat)
  (f8 f9 f10 f11 f12 f13 f14 f15 : Nat)
  (f16 f17 f18 f19 f20 f21 f22 f23 : Nat)
  (f24 f25 f26 f27 f28 f29 f30 f31 : Nat)
  (f32 f33 f34 f35 f36 f37 f38 f39 : Nat)
  (f40 f41 f42 f43 f44 f45 f46 f47 : Nat)
  (f48 f49 f50 f51 f52 f53 f54 f55 : Nat)
  (f56 f57 f58 f59 f60 f61 f62 f63 : Nat)
  (f64 f65 f66 f67 f68 f69 f70 f71 : Nat)
  (f72 f73 f74 f75 f76 f77 f78 f79 : Nat)
  (f80 f81 f82 f83 f84 f85 f86 f87 : Nat)
  (f88 f89 f90 f91 f92 f93 f94 f95 : Nat)
  (f96 f97 f98 f99 f100 f101 f102 f103 : Nat)
  (f104 f105 f106 f107 f108 f109 f110 f111 : Nat)
  (f112 f113 f114 f115 f116 f117 f118 f119 : Nat)
  (f120 f121 f122 f123 f124 f125 f126 f127 : Nat)
  (f128 f129 f130 f131 f132 f133 f134 f135 : Nat)
  (f136 f137 f138 f139 f140 f141 f142 f143 : Nat)
  (f144 f145 f146 f147 f148 f149 f150 f151 : Nat)
  (f152 f153 f154 f155 f156 f157 f158 f159 : Nat)
  (f160 f161 f162 f163 f164 f165 f166 f167 : Nat)
  (f168 f169 f170 f171 f172 f173 f174 f175 : Nat)
  (f176 f177 f178 f179 f180 f181 f182 f183 : Nat)
  (f184 f185 f186 f187 f188 f189 f190 f191 : Nat)
  (f192 f193 f194 f195 f196 f197 f198 f199 : Nat)
  (f200 f201 f202 f203 f204 f205 f206 f207 : Nat)
  (f208 f209 f210 f211 f212 f213 f214 f215 : Nat)
  (f216 f217 f218 f219 f220 f221 f222 f223 : Nat)
  (f224 f225 f226 f227 f228 f229 f230 f231 : Nat)
  (f232 f233 f234 f235 f236 f237 f238 f239 : Nat)
  (f240 f241 f242 f243 f244 f245 f246 f247 : Nat)
  (f248 f249 f250 f251 f252 f253 f254 : Nat)

set_option trace.compiler.ir.result true in
def big255 (b : Big255) : Nat := b.f0 + b.f254
