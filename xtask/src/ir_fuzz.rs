//! spec 040 FR98: random Lean programs for slean-ir (`cargo xtask oracle ir-fuzz`), each run with
//! 1. stock Lean (`lean --run`),
//! 2. slean's interpreter (`SLEAN_JIT=0`),
//! 3. slean's just-in-time compiler (`SLEAN_TUNE=jit-threshold=1`),
//! 4. as an executable slean's `lake build` compiled from its IR, and
//! 5. in slean's `lean`, from a library linked with an argument (`precompileModules`), every other one of them
//!    compiled so that it holds some of its objects once more than it has to (`SLEAN_DEBUG=held-more`, spec 048 FR22),
//!
//! which must all print the same and exit with 0. A seed names its programs. They come in families
//! by turns ([`generate`]), each aimed at what some pass assumes. Every third one is two modules ([`divided`]): an import's code gets into a program in another way than its own.

use rayon::prelude::*;
use std::path::Path;
use std::process::Command;
use std::time::Instant;

use crate::soundness_corpus::{ToolchainBins, resolve_pair};
use slean_base::random::Random;

/// Shared cross-module helper library imported by generated cases to exercise cross-module
/// inlining, cross-module `DeclFacts`, `FileEnv`, and calling-convention boundaries.
fn helper_module_source() -> String {
    format!("{HELPER}{}\nend IrFuzzHelper\n", foreign_makers())
}

const HELPER: &str = r#"namespace IrFuzzHelper

structure Vec3 where
  x : Float
  y : Float
  z : Float
  deriving Inhabited

structure Particle where
  pos : Vec3
  vel : Vec3
  tag : UInt8
  id  : UInt64
  deriving Inhabited

def bumpSmall (x : Nat) (k : Nat) : Nat :=
  (x + k) % 1000003

@[noinline] def crossMix (a b : Nat) : Nat :=
  ((a ^^^ b) + (a / (b % 7 + 1))) % (1 <<< 62)

def applyPair (f : Nat → Nat → Nat) (a b : Nat) : Nat :=
  f a b + f b a

def stepVec3 (p : Vec3) (v : Vec3) (dt : Float) : Vec3 :=
  ⟨p.x + v.x * dt, p.y + v.y * dt, p.z + v.z * dt⟩

@[noinline] def optAdd (a b : Nat) : Option (Nat × Nat) :=
  if a % 5 == 0 then none else some (a + b, a - b)
"#;

/// Random interesting `Nat` literal strings spanning small scalars, `2^62`, `2^63-1`,
/// `2^63..2^64-1` (`Nat::Small` > `MAX_SMALL`), `2^64`, `2^128`, and `2^200`.
const NAT_CONSTS: &[&str] = &[
    "0",
    "1",
    "2",
    "7",
    "63",
    "127",
    "255",
    "256",
    "1024",
    "(1 <<< 31)",
    "(1 <<< 62)",
    "((1 <<< 63) - 1)",
    "(1 <<< 63)",
    "10000000000000000000",
    "18446744073709551615",
    "(1 <<< 64)",
    "(1 <<< 65)",
    "(1 <<< 127)",
    "((1 <<< 128) - 1)",
    "(1 <<< 128)",
    "(1 <<< 200)",
];

const INT_CONSTS: &[&str] = &[
    "0",
    "1",
    "-1",
    "42",
    "-42",
    "2147483647",
    "-2147483648",
    "2147483648",
    "-2147483649",
    "4294967296",
    "-4294967296",
    "(Int.ofNat (1 <<< 63))",
    "(-Int.ofNat (1 <<< 63))",
    "(Int.ofNat (1 <<< 100))",
    "(-Int.ofNat (1 <<< 100))",
];

/// Family 0: Big `Nat`, loops over numbers near a word's end, `Fin`/`BitVec`/subtypes,
/// custom `LT`/`LE`/`OfNat` instances + `native_decide`.
fn gen_nat_facts_case(rng: &mut Random, idx: usize) -> String {
    let a0 = *rng.pick(NAT_CONSTS);
    let b0 = *rng.pick(NAT_CONSTS);
    let c0 = *rng.pick(NAT_CONSTS);
    let shr_amt = *rng.pick(&["0", "1", "7", "62", "63", "64", "65", "127", "128", "200"]);
    let div_const = *rng.pick(&["0", "1", "2", "3", "7", "64", "(1 <<< 62)", "(1 <<< 65)"]);
    let mod_const = *rng.pick(&["0", "1", "2", "13", "256", "(1 <<< 62)", "(1 <<< 65)"]);
    let sub_hi = *rng.pick(&["10", "127", "255", "1000", "((1 <<< 63) - 1)"]);
    // spec 015 FR115: a number that `leaves_c` or another number is left of, by a literal
    let leaves_by = *rng.pick(&[3u64, 5, 6, 7, 12, 97, 100, 640, 1 << 40, (1 << 62) - 1]);
    let leaves_c = *rng.pick(&[0, 1, 2, leaves_by / 2, leaves_by - 1, leaves_by]);
    // spec 015 FR117, FR118: literals of every size, powers of two and others
    let any = |rng: &mut Random| match rng.below(4) {
        0 => 1u64 << rng.below(63),
        1 => (rng.bits() >> 1).max(1),
        2 => 1 + rng.below(1000) as u64,
        _ => (rng.bits() >> (1 + rng.below(60))).max(1),
    };
    let [by1, by2, by3, with1, with2, with3] = std::array::from_fn(|_| any(rng));
    let (shift1, shift2) = (rng.below(66), 1 + rng.below(80));
    let iters = 32 + rng.below(120);
    let fin_n = 17 + rng.below(200);
    let fin_v = rng.below(fin_n);
    let custom_bound = 5 + rng.below(20);
    let custom_val = custom_bound + 30 + rng.below(200);
    let ops = [
        "Nat.add",
        "Nat.sub",
        "Nat.div",
        "Nat.mod",
        "Nat.land",
        "Nat.lor",
        "Nat.xor",
        "Nat.gcd",
        "Nat.shiftRight",
    ];
    let op1 = *rng.pick(&ops);
    let op2 = *rng.pick(&ops);
    let op3 = *rng.pick(&ops);

    format!(
        r#"import IrFuzzHelper

set_option warn.classDefReducibility false

def revLT_{idx} : LT Nat := ⟨fun a b => b < a⟩
def revLE_{idx} : LE Nat := ⟨fun a b => b ≤ a⟩
def badOfNat_{idx} : OfNat Nat {custom_bound} := ⟨{custom_val}⟩

@[noinline] def loopNat_{idx} (x y : Nat) : Nat → Nat → Nat
  | 0, acc => acc
  | k + 1, acc =>
    let s1 := {sub_hi} - Nat.log2 x
    let s2 := {sub_hi} - (x >>> {shr_amt})
    let s3 := {sub_hi} - (x / {div_const})
    let s4 := x % {mod_const}
    let s5 := {op1} ({op2} s1 s2) ({op3} s3 (y % 997))
    let s6 := (s4 % 1000003) + IrFuzzHelper.bumpSmall s5 k
    let s7 := if (x + k) % {leaves_by} == {leaves_c} then 1 else if (acc + y) % {leaves_by} = {leaves_c} then 2 else 0
    let t1 := ((x + k) >>> {shift1}) &&& {with1}
    let t2 := (acc ^^^ (acc >>> 1)) ||| ({with2} >>> (k % {shift2}))
    let t3 := acc / {by1} + acc % {by2} + (x + k) / {by3} % 1009 + (y ^^^ {with3}) % {by1} + (s5 - k).pred
    loopNat_{idx} x y k ((acc + s6 + s7 + (t1 + t2) % 1000003 + t3 % 999983) % (1 <<< 62))

@[noinline] def loopCustom_{idx}
    (r : {{ v : Nat // @LT.lt Nat revLT_{idx} v {custom_bound} }})
    (l : {{ v : Nat // @LE.le Nat revLE_{idx} v {custom_bound} }})
    (f : Fin (@OfNat.ofNat Nat {custom_bound} badOfNat_{idx})) : Nat → Nat → Nat
  | 0, acc => acc
  | k + 1, acc =>
    let d1 := {custom_bound} - r.val
    let d2 := {custom_bound} - l.val
    let d3 := {custom_bound} - f.val
    loopCustom_{idx} r l f k (acc + d1 + d2 + d3)

@[noinline] def loopFinBv_{idx} (f : Fin {fin_n}) (bv : BitVec 16) : Nat → Nat → Nat
  | 0, acc => acc
  | k + 1, acc =>
    let d := ({fin_n} - 1) - f.val
    let u := bv.toNat + d + (k % 17)
    loopFinBv_{idx} f bv k ((acc + u) % 1000003)

def runCase : String :=
  let a : Nat := {a0}
  let b : Nat := {b0}
  let c : Nat := {c0}
  let r1 := loopNat_{idx} a b {iters} 0
  let r2 := loopNat_{idx} c a {iters} 7
  let rx : {{ v : Nat // @LT.lt Nat revLT_{idx} v {custom_bound} }} := ⟨{custom_val}, show {custom_bound} < {custom_val} from by decide⟩
  let lx : {{ v : Nat // @LE.le Nat revLE_{idx} v {custom_bound} }} := ⟨{custom_val}, show {custom_bound} ≤ {custom_val} from by decide⟩
  let fx : Fin (@OfNat.ofNat Nat {custom_bound} badOfNat_{idx}) := ⟨{custom_val} - 1, show {custom_val} - 1 < {custom_val} from by decide⟩
  let r3 := loopCustom_{idx} rx lx fx 150 0
  let r4 := loopFinBv_{idx} ⟨{fin_v}, by decide⟩ (BitVec.ofNat 16 ({fin_v} * 37 + 11)) 80 0
  let r5 := IrFuzzHelper.crossMix r1 (r2 + r4)
  let c1 := (decide (a < b), decide (a ≤ b), a == b, Nat.log2 a, (a >>> {shr_amt}) % 997, (a / {div_const}) % 997)
  s!"nat_{idx}: {{r1}} {{r2}} {{r3}} {{r4}} {{r5}} {{c1}}"

theorem check_custom_zero_{idx} :
    loopCustom_{idx} ⟨{custom_val}, show {custom_bound} < {custom_val} from by decide⟩ ⟨{custom_val}, show {custom_bound} ≤ {custom_val} from by decide⟩ ⟨{custom_val} - 1, show {custom_val} - 1 < {custom_val} from by decide⟩ 150 0 == 0 := by
  native_decide

def main : IO Unit := IO.println runCase
"#
    )
}

/// Family 1: Signed `Int`, `UInt8/16/32/64/USize`, and `Float` arithmetic + LICM in loops.
fn gen_int_uint_float_case(rng: &mut Random, idx: usize) -> String {
    let i1 = *rng.pick(INT_CONSTS);
    let i2 = *rng.pick(INT_CONSTS);
    let i3 = *rng.pick(INT_CONSTS);
    let u8a = rng.below(256);
    let u8b = *rng.pick(&[0usize, 1, 7, 8, 9, 128, 255]);
    let u16a = rng.below(65536);
    let u16b = *rng.pick(&[0usize, 1, 15, 16, 17, 32768, 65535]);
    let u32a = rng.bits() as u32;
    let u32b = *rng.pick(&[0u32, 1, 31, 32, 33, 0x8000_0000, u32::MAX]);
    let u64a = rng.bits();
    let u64b = *rng.pick(&[0u64, 1, 63, 64, 65, 1u64 << 63, u64::MAX]);
    let mant = 1 + rng.below(10000);
    let exp = 1 + rng.below(5);
    let iters = 40 + rng.below(100);
    // spec 015 FR117
    let int_by = *rng.pick(&[
        "0",
        "1",
        "(-1)",
        "2",
        "(-2)",
        "3",
        "(-7)",
        "8",
        "(-8)",
        "1000003",
        "2147483647",
        "(-2147483648)",
        "2147483648",
        "(-(1 <<< 70))",
    ]);
    let less = rng.below(100);
    // spec 015 FR115
    let leaves_by = *rng.pick(&[3u32, 5, 6, 7, 10, 28, 100, 127, 240, 255]);
    let leaves_c = *rng.pick(&[0, 1, 2, leaves_by / 2, leaves_by - 1]);

    format!(
        r#"import IrFuzzHelper

@[noinline] def loopInt_{idx} (a b : Int) : Nat → Int → Int
  | 0, acc => acc
  | k + 1, acc =>
    let x := a + b
    let y := a - b
    let z := (a % 10007) * (b % 10009)
    let w := -y
    let cmp : Int := (if a < b then 1 else 0) + (if a ≤ b then 2 else 0) + (if a == b then 4 else 0)
    let d : Int := k - {less}
    let q := a / {int_by} + a % {int_by} + b.tdiv {int_by} + b.tmod {int_by} + a / d + b % d + a.tdiv d + b.tmod d
    let n := (a.natAbs + b.toNat) % 1009 + (if 0 ≤ b then a.natAbs.pred % 997 else (d * d).toNat)
    let step := (x % 99991) + (w % 99989) + (z % 99971) + cmp + q % 99961 + n
    loopInt_{idx} b (a - 1) k (acc + step)

@[noinline] def loopUInt_{idx} (a8 b8 : UInt8) (a16 b16 : UInt16) (a32 b32 : UInt32) (a64 b64 : UInt64) : Nat → UInt64 → UInt64
  | 0, acc => acc
  | k + 1, acc =>
    let r8 := (a8 + b8) ^^^ (a8 - b8) ^^^ (a8 * b8) ^^^ (a8 / b8) ^^^ (a8 % b8) ^^^ (a8 <<< b8) ^^^ (a8 >>> b8) ^^^ (~~~a8) ^^^ (-a8)
    let r16 := (a16 + b16) ^^^ (a16 / b16) ^^^ (a16 % b16) ^^^ (a16 <<< b16) ^^^ (a16 >>> b16)
    let r32 := (a32 + b32) ^^^ (a32 - b32) ^^^ (a32 / b32) ^^^ (a32 % b32) ^^^ (a32 <<< b32) ^^^ (a32 >>> b32)
    let r64 := (a64 + b64) ^^^ (a64 - b64) ^^^ (a64 * b64) ^^^ (a64 / b64) ^^^ (a64 % b64) ^^^ (a64 <<< b64) ^^^ (a64 >>> b64)
    let us : USize := a64.toUSize + b64.toUSize
    let asks := [a8 % {leaves_by} == {leaves_c}, a16 % {leaves_by} == {leaves_c}, a32 % {leaves_by} != {leaves_c}, {leaves_c} == a64 % {leaves_by},
      us % {leaves_by} == {leaves_c}]
    let fromBig : UInt64 := UInt64.ofNat ((1 <<< 63) + r8.toNat + r16.toNat + k)
    let toN : Nat := r64.toNat + us.toNat
    let asked := asks.foldl (fun n b => 2 * n + b.toUInt64) 0
    let step := r8.toUInt64 + r16.toUInt64 + r32.toUInt64 + r64 + fromBig + UInt64.ofNat (toN % 1000003) + asked
    loopUInt_{idx} (a8 + 1) b8 (a16 + 3) b16 (a32 + 5) b32 (a64 + 7) b64 k (acc ^^^ step)

@[noinline] def loopFloatLicm_{idx} (n : Nat) (acc : Float) : Float :=
  match n with
  | 0 => acc
  | k + 1 =>
    let scale := Float.ofScientific {mant} true {exp}
    let dt := Float.ofScientific 125 true 3
    let v := acc + scale * dt - (scale / (dt + 1.0))
    loopFloatLicm_{idx} k v

def runCase : String :=
  let ri := loopInt_{idx} ({i1}) ({i2}) {iters} (({i3}) % 1000003)
  let ru := loopUInt_{idx} {u8a} {u8b} {u16a} {u16b} {u32a} {u32b} {u64a} {u64b} {iters} 0
  let rf := loopFloatLicm_{idx} {iters} 1.0
  let nan : Float := 0.0 / 0.0
  let inf : Float := 1.0 / 0.0
  let fc := (nan == nan, decide (nan < 1.0), decide (nan ≤ 1.0), -0.0 == 0.0, decide (inf > 1000.0), decide (rf > 0.0))
  let fbits := rf.toBits
  s!"iuf_{idx}: {{ri}} {{ru}} {{fbits}} {{fc}}"

theorem check_nan_{idx} : ((0.0 : Float) / 0.0 == (0.0 : Float) / 0.0) == false := by
  native_decide

def main : IO Unit := IO.println runCase
"#
    )
}

/// Family 2: `Array`, `ByteArray`, `String` (UTF-8), nested structs, & monomorphic flat
/// `Array Struct` (`opt/flat_layout` Parts 3A & 3B, COW aliasing, OOB defaults).
fn gen_array_flat_string_case(rng: &mut Random, idx: usize) -> String {
    let n = 8 + rng.below(24);
    let swap_i = rng.below(n);
    let swap_j = rng.below(n);
    let oob_idx = n + 3 + rng.below(10);
    let set_idx = rng.below(n);
    let keep_shared = rng.chance(1, 2);
    let utf8 = *rng.pick(&[
        "hello-world",
        "café-naïve-résumé",
        "αβγδε-λΠΣ",
        "rust🚀lean4-slean",
        "",
    ]);

    let shared_line = if keep_shared {
        "let snap := arr"
    } else {
        "let snap : Array Particle := #[]"
    };

    format!(
        r#"import IrFuzzHelper

open IrFuzzHelper

@[noinline] def buildParticles_{idx} (n : Nat) : Array Particle := Id.run do
  let mut arr : Array Particle := Array.mkEmpty n
  for i in [0:n] do
    let fi := Float.ofNat i
    let p : Particle := ⟨⟨fi, fi + 1.0, fi * 0.5⟩, ⟨0.25, -0.5, 1.0⟩, UInt8.ofNat (i % 251), UInt64.ofNat (i * 13 + 7)⟩
    arr := arr.push p
  return arr

@[noinline] def stepParticles_{idx} (arr : Array Particle) (dt : Float) : Array Particle := Id.run do
  let mut a := arr
  for i in [0:a.size] do
    let p := a[i]!
    let npos := stepVec3 p.pos p.vel dt
    a := a.set! i ⟨npos, p.vel, p.tag + 1, p.id ^^^ UInt64.ofNat i⟩
  return a

@[noinline] def sumParticles_{idx} (arr : Array Particle) : UInt64 × UInt64 := Id.run do
  let mut accId : UInt64 := 0
  let mut accBits : UInt64 := 0
  for i in [0:arr.size] do
    let p := arr[i]!
    accId := accId + p.id + p.tag.toUInt64
    accBits := accBits ^^^ p.pos.x.toBits ^^^ p.pos.y.toBits ^^^ p.pos.z.toBits
  return (accId, accBits)

@[noinline] def testByteAndString_{idx} (s : String) : String := Id.run do
  let mut ba := ByteArray.empty
  for i in [0:20] do
    ba := ba.push (UInt8.ofNat ((i * 31 + {idx}) % 256))
  let mut bsum : Nat := ba.size
  for i in [0:25] do
    bsum := bsum + (ba.get! i).toNat
  let eq1 := s == s
  let eq2 := s == (s ++ "!")
  let mut csum : Nat := 0
  for c in s.toList do
    csum := csum + c.toNat
  return s!"{{bsum}} {{s.length}} {{s.utf8ByteSize}} {{eq1}} {{eq2}} {{csum}}"

def runCase : String :=
  let arr := buildParticles_{idx} {n}
  {shared_line}
  let arr2 := stepParticles_{idx} arr 0.5
  let arr3 := arr2.swapIfInBounds {swap_i} {swap_j}
  let arr4 := arr3.set! {set_idx} ⟨⟨9.0, 8.0, 7.0⟩, ⟨1.0, 2.0, 3.0⟩, 42, 123456789⟩
  let defP : Particle := ⟨⟨0.0, 0.0, 0.0⟩, ⟨0.0, 0.0, 0.0⟩, 0, 0⟩
  let oob := arr4.getD {oob_idx} defP
  let s1 := sumParticles_{idx} arr4
  let s0 := sumParticles_{idx} snap
  let bs := testByteAndString_{idx} "{utf8}"
  s!"arr_{idx}: {{s1}} {{s0}} {{oob.id}} {{bs}}"

def main : IO Unit := IO.println runCase
"#
    )
}

/// Family 3: FBIP RC reuse, aliasing, shared vs exclusive inductive trees, `Box`/`Unbox` scalar
/// reuse, stack allocation (`jit/escape` + `jit/stack_alloc`), and deep call chains (`opt/rc_opt`).
fn gen_rc_reuse_chain_case(rng: &mut Random, idx: usize) -> String {
    let depth = 3 + rng.below(3);
    let chain_len = 6 + rng.below(16); // spans both <= 8 and > 16!
    let keep_parent = rng.chance(1, 2);
    let keep_child = rng.chance(1, 2);
    let seed_val = 10 + rng.below(900);

    let mut chain = String::new();
    chain.push_str("mutual\n");
    for i in 1..chain_len {
        let nxt = i + 1;
        chain.push_str(&format!(
            "def hop_{idx}_{i:02} (k : Nat) (t : Tree_{idx}) : Tree_{idx} :=\n"
        ));
        for b in 1..=6 {
            let cond = b * 100 + i;
            chain.push_str(&format!("  if k == {cond} then .leaf (k + {b}) {i} else\n"));
        }
        chain.push_str(&format!("  hop_{idx}_{nxt:02} k t\n"));
    }
    chain.push_str(&format!(
        "def hop_{idx}_{chain_len:02} (k : Nat) (t : Tree_{idx}) : Tree_{idx} :=\n"
    ));
    for b in 1..=6 {
        let cond = b * 100 + chain_len;
        chain.push_str(&format!(
            "  if k == {cond} then .leaf (k + {b}) {chain_len} else\n"
        ));
    }
    chain.push_str("  t\nend\n");

    let parent_use = if keep_parent {
        "let origSum := treeSum t"
    } else {
        "let origSum : Nat := 0"
    };
    let child_branch = if keep_child {
        format!(
            r#"  match t with
  | .node a b =>
    let a' := mutateTree a
    (t, Tree_{idx}.node a' b)
  | other => (other, .nil)"#
        )
    } else {
        format!(
            r#"  match t with
  | .node a b =>
    let a' := mutateTree a
    (Tree_{idx}.node b a', a')
  | other => (other, .nil)"#
        )
    };

    format!(
        r#"import IrFuzzHelper

inductive Tree_{idx} where
  | nil
  | leaf (a : Nat) (b : UInt64)
  | node (l : Tree_{idx}) (r : Tree_{idx})

@[noinline] def mkTree (d : Nat) (v : Nat) : Tree_{idx} :=
  match d with
  | 0 => .leaf v (UInt64.ofNat (v * 17 + 3))
  | k + 1 => .node (mkTree k (v + 1)) (mkTree k (v + 7))

@[noinline] def treeSum : Tree_{idx} → Nat
  | .nil => 0
  | .leaf a b => a + b.toNat % 1000003
  | .node l r => (treeSum l * 3 + treeSum r * 5 + 1) % 1000000007

@[noinline] def mutateTree : Tree_{idx} → Tree_{idx}
  | .nil => .nil
  | .leaf a b => .leaf (a + 999) (b ^^^ 0x55AA)
  | .node l r => .node (mutateTree r) l

{chain}

@[noinline] def touchBoth (t : Tree_{idx}) : Tree_{idx} × Tree_{idx} :=
{child_branch}

@[noinline] def readBorrowed (p : Nat × Nat) : Nat :=
  p.1 * 3 + p.2 * 7

@[noinline] def stackPair (n : Nat) : Nat :=
  let p : Nat × Nat := (n + 1, n + 2)
  readBorrowed p + readBorrowed (n + 5, n + 9)

@[noinline] def runRc (n : Nat) : String :=
  let t := mkTree {depth} n
  let r := hop_{idx}_01 0 t
  let q := mutateTree r
  {parent_use}
  let (t1, t2) := touchBoth (mkTree {depth} (n + 3))
  let sp := stackPair n
  s!"rc_{idx}: {{origSum}} {{treeSum t}} {{treeSum q}} {{treeSum t1}} {{treeSum t2}} {{sp}}"

def main : IO Unit := do
  let n ← (pure {seed_val} : IO Nat)
  IO.println (runRc n)
"#
    )
}

/// Family 4: Higher-order closures, partial applications (`pap`/`ap`), `Array.foldl` & `forIn`,
/// multi-value constructor returns (`conv/mv`), and loop-state unpacking (`opt/cross_inline`).
fn gen_closures_mv_case(rng: &mut Random, idx: usize) -> String {
    let n = 15 + rng.below(40);
    let k1 = 1 + rng.below(50);
    let k2 = 1 + rng.below(50);
    let init_a = rng.below(100);
    let init_b = rng.below(100);

    format!(
        r#"import IrFuzzHelper

@[noinline] def addMul (k : Nat) (a b : Nat) : Nat :=
  (a * k + b) % 1000003

@[noinline] def hoFold (f : Nat → Nat → Nat) (xs : Array Nat) (init : Nat) : Nat :=
  xs.foldl f init

@[noinline] def unpackLoop (n : Nat) (st : Nat × Nat × UInt64) : Nat × Nat × UInt64 :=
  match n with
  | 0 => st
  | k + 1 =>
    let (a, b, u) := st
    unpackLoop k ((a + b + 1) % 1000003, (a * 3 + k) % 1000003, u ^^^ UInt64.ofNat (a + k))

@[noinline] def mvRec (n : Nat) (acc : Nat) : Except Nat (Nat × Nat) :=
  match n with
  | 0 => .ok (acc, acc % 97)
  | k + 1 =>
    if k == 7 && acc % 11 == 0 then .error acc
    else mvRec k ((acc + k * 5 + 3) % 1000003)

def runCase : String :=
  let xs := Array.ofFn (n := {n}) (fun i => i.val * {k1} + {k2})
  let f1 := addMul {k1}
  let f2 := fun a b => (a ^^^ b) + {k2}
  let r1 := hoFold f1 xs {init_a}
  let r2 := hoFold f2 xs {init_b}
  let r3 := IrFuzzHelper.applyPair f1 r1 r2
  let (la, lb, lu) := unpackLoop {n} ({init_a}, {init_b}, 0x1234)
  let mv := match mvRec {n} {init_a} with
    | .ok (x, y) => s!"ok({{x}},{{y}})"
    | .error e => s!"err({{e}})"
  let opt := match IrFuzzHelper.optAdd la lb with
    | some (x, y) => s!"some({{x}},{{y}})"
    | none => "none"
  s!"ho_{idx}: {{r1}} {{r2}} {{r3}} {{la}} {{lb}} {{lu}} {{mv}} {{opt}}"

theorem check_ho_eq_{idx} :
    (hoFold (addMul {k1}) #[1, 2, 3] 0 == addMul {k1} (addMul {k1} (addMul {k1} 0 1) 2) 3) := by
  native_decide

def main : IO Unit := IO.println runCase
"#
    )
}

/// Family 5: an `Array` of a scalar structure nested in 1 to 14 pairs, each made by its own
/// function (too big to inline), read through the whole nest and updated while the nest is kept:
/// every function naming the array has to agree on its layout (spec 015 FR68).
fn gen_nested_flat_case(rng: &mut Random, idx: usize) -> String {
    let depth = 1 + rng.below(14);
    let (fields, mk, sum) = *rng.pick(&[
        ("  x : Float\n  y : Float", "⟨i.toFloat, 0.5⟩", "v.x + v.y"),
        ("  x : Float", "⟨i.toFloat * 0.25⟩", "v.x"),
        (
            "  x : UInt64\n  y : UInt8",
            "⟨i.toUInt64 * 3, i.toUInt8⟩",
            "(v.x + v.y.toUInt64).toFloat",
        ),
        (
            "  x : Float\n  k : UInt32\n  b : Bool",
            "⟨i.toFloat, i.toUInt32, i % 2 == 0⟩",
            "v.x + v.k.toFloat + (if v.b then 1.0 else 0.0)",
        ),
    ]);
    let left = rng.chance(1, 2);
    let ty = |n: usize| {
        (0..n).fold("Array V".to_string(), |t, _| {
            if left {
                format!("({t} × Nat)")
            } else {
                format!("(Nat × {t})")
            }
        })
    };
    let pair = |inner: &str, n: &str| {
        if left {
            format!("({inner}, {n})")
        } else {
            format!("({n}, {inner})")
        }
    };
    let proj = if left { ".1" } else { ".2" }.repeat(depth);
    let size = 2 + rng.below(9);
    let at = rng.below(size);
    let mut s = format!(
        "structure V where\n{fields}\n  deriving Inhabited\n\n\
         def val (v : V) : Float := {sum}\n\n\
         @[noinline] def build (n : Nat) : Array V := Id.run do\n\
         \x20 let mut a := Array.mkEmpty n\n\
         \x20 for i in [0:n] do a := a.push {mk}\n\
         \x20 return a\n\nmutual\n"
    );
    for i in 1..=depth {
        let inner = if i == depth {
            format!("build (k + {size})")
        } else {
            format!("w{:02} k", i + 1)
        };
        s += &format!("def w{i:02} (k : Nat) : {} :=\n", ty(depth + 1 - i));
        for b in 1..=10 {
            s += &format!(
                "  if k == {} then {} else\n",
                100 * b,
                pair(&inner, &b.to_string())
            );
        }
        s += &format!("  {}\n", pair(&inner, &format!("k + {i}")));
    }
    s += &format!(
        "end\n\n\
         @[noinline] def total (a : Array V) : Float := a.foldl (fun s v => s + val v) 0.0\n\n\
         @[noinline] def readNest (t : {t}) : Float × Float :=\n\
         \x20 (val t{proj}[{at}]!, total t{proj})\n\n\
         def main (args : List String) : IO Unit := do\n\
         \x20 let t := w01 args.length\n\
         \x20 let u := t{proj}.set! {at} default\n\
         \x20 IO.println s!\"nest_{idx}_{depth}: {{readNest t}} {{total u}} {{u.size}}\"\n",
        t = ty(depth),
    );
    s
}

/// Family 6: small loops that call nothing, which the AOT compiler runs inside their callers (spec
/// 046 FR15): over an array and a string the caller keeps and updates afterwards, one after the
/// other and one inside the other, with bounds at the edge of the small numbers.
fn gen_inlined_loop_case(rng: &mut Random, idx: usize) -> String {
    let n = 3 + rng.below(12);
    let needle = rng.below(n + 2);
    let at = rng.below(n);
    let from = rng.below(4);
    let edge = *rng.pick(&[
        "4611686018427387903",
        "9223372036854775806",
        "9223372036854775807",
        "9223372036854775808",
        "18446744073709551615",
        "36893488147419103232",
    ]);
    let below = 1 + rng.below(5);
    let text = *rng.pick(&["hello", "αβγδ", "a", "", "rust🚀lean"]);
    format!(
        r#"
partial def countEq (a : Array UInt64) (x : UInt64) (i : USize) (acc : UInt64) : UInt64 :=
  if h : i.toNat < a.size then
    countEq a x (i + 1) (if a[i] == x then acc + 1 else acc)
  else acc

partial def mix (i n acc : UInt64) : UInt64 :=
  if i < n then mix (i + 1) n (acc * 31 + i) else acc

partial def climb (i n steps : Nat) (acc : UInt64) : UInt64 :=
  if i < n then climb (i + 1) n steps (acc + 1) else acc

partial def nested (i n acc : UInt64) : UInt64 :=
  if i < n then nested (i + 1) n (acc ^^^ mix 0 i acc) else acc

@[noinline] def work (a : Array UInt64) (b : Array Nat) (s : String) : String :=
  let c1 := countEq a {needle} {from} 0
  let a2 := a.set! {at} {needle}
  let c2 := countEq a2 {needle} 0 c1
  let has := b.contains {needle}
  let b2 := b.push {needle}
  let has2 := b2.contains {needle}
  let l := s.any (· == 'l')
  let s2 := s.push 'l'
  let l2 := s2.any (· == 'l')
  let near := climb ({edge} - {below}) {edge} 0 0
  s!"{{c1}} {{c2}} {{a}} {{a2}} {{has}} {{has2}} {{b}} {{b2.size}} {{l}} {{l2}} {{s}} {{s2}} {{near}} {{mix 0 {n} 7}} {{nested 0 {n} 1}}"

def main (args : List String) : IO Unit := do
  let n := {n} + args.length
  let a := (Array.range n).map (·.toUInt64)
  IO.println s!"loop_{idx}: {{work a (Array.range n) "{text}"}}"
"#
    )
}

/// Family 7: a tail-recursive loop over a structure it reads only some fields of, building another
/// constructor of as many fields, and passing the whole structure on (a loop's state unpacked into
/// the fields it reads lost the others). Every field is checked at the end.
fn gen_partly_read_state_case(rng: &mut Random, idx: usize) -> String {
    let n = 2 + rng.below(7);
    let read = 1 + rng.below(n);
    let ty = |i: usize| ["Nat", "UInt64", "String", "Nat × Nat"][i % 4];
    let first = rng.below(4);
    let value = |i: usize| match (first + i) % 4 {
        0 => format!("(k * {} + {i})", 3 + i),
        1 => format!("(k.toUInt64 * {} + {i})", 5 + i),
        2 => format!("s!\"f{i}-{{k}}\""),
        _ => format!("(k + {i}, {i})"),
    };
    let fields: String = (0..n)
        .map(|i| format!("  f{i} : {}\n", ty(first + i)))
        .collect();
    let made: Vec<String> = (0..n).map(value).collect();
    // What the loop reads of the first `read` fields, as numbers.
    let seen: Vec<String> = (0..read)
        .map(|i| match (first + i) % 4 {
            0 => format!("p.f{i}"),
            1 => format!("p.f{i}.toNat"),
            2 => format!("p.f{i}.length"),
            _ => format!("p.f{i}.1"),
        })
        .collect();
    // A constructor of as many fields as the loop reads.
    let built = format!(
        "B.mk ({} + n){}",
        seen[0],
        seen[1..]
            .iter()
            .map(|s| format!(" ({s})"))
            .collect::<String>()
    );
    let update = if rng.chance(1, 2) {
        "p".to_string()
    } else {
        format!("{{ p with f0 := {} }}", made[0].replace("k ", "(k + n) "))
    };
    let update = update.replace("k.toUInt64", "(k + n).toUInt64");
    let steps = 1 + rng.below(6);
    let show: Vec<String> = (0..n)
        .map(|i| match (first + i) % 4 {
            3 => format!("{{p.f{i}.1}},{{p.f{i}.2}}"),
            _ => format!("{{p.f{i}}}"),
        })
        .collect();
    format!(
        "structure P where\n{fields}\n\
         inductive B where\n  | mk{ctor}\n\ndef B.sum : B → Nat\n  | .mk{vars} => {sum}\n\n\
         @[noinline] def make (k : Nat) : P := ⟨{made}⟩\n\n\
         @[noinline] def go (k : Nat) (p : P) (n : Nat) (acc : List B) : P × List B :=\n\
         \x20 match n with\n  | 0 => (p, acc)\n  | n + 1 => go k {update} n ({built} :: acc)\n\n\
         def main (args : List String) : IO Unit := do\n\
         \x20 for j in [0:5] do\n\
         \x20   let k := j + args.length\n\
         \x20   let (p, l) := go k (make k) {steps} []\n\
         \x20   IO.println s!\"state_{idx}: {show} {{l.length}} {{l.foldl (fun s b => s * 31 % 1000003 + b.sum) 7}}\"\n",
        ctor = (0..read)
            .map(|i| format!(" (a{i} : Nat)"))
            .collect::<String>(),
        vars = (0..read).map(|i| format!(" a{i}")).collect::<String>(),
        sum = (0..read)
            .map(|i| format!("a{i} * {}", i + 1))
            .collect::<Vec<_>>()
            .join(" + "),
        made = made.join(", "),
        update = if update == "p" {
            update.clone()
        } else {
            format!("({update})")
        },
        show = show.join(" "),
    )
}

/// Family 8: a loop whose state's type a flag picks, so that one branch unboxes or projects what
/// the other holds as another type.
fn gen_flag_typed_state_case(rng: &mut Random, idx: usize) -> String {
    let (ty, one, step, done) = *rng.pick(&[
        ("UInt64", "(7 + k.toUInt64)", "x * 3 + 1", "toString x"),
        ("UInt8", "(200 + k.toUInt8)", "x * 5 + 1", "toString x"),
        ("Float", "(k.toFloat + 0.5)", "x * 1.5", "toString x"),
        ("Nat × Nat", "(k, 5)", "(x.2, x.1 + 1)", "toString x"),
        ("Array Nat", "#[k, 2]", "x.push x.size", "toString x"),
    ]);
    let (other, two, done2) = *rng.pick(&[
        ("Nat", "(2 ^ 100 + k)", "toString (x + n)"),
        ("Nat", "(k + 5)", "toString (x + n)"),
        ("String", "s!\"s{k}\"", "x ++ toString n"),
        ("Option Nat", "(some k)", "toString x"),
        ("List Nat", "[k, n0]", "toString x"),
    ]);
    let steps = rng.below(5);
    format!(
        "def Ty : Bool → Type\n  | true => {ty}\n  | false => {other}\n\n\
         @[noinline] def go (f : Bool) (x : Ty f) (n : Nat) : String :=\n\
         \x20 match f, x with\n\
         \x20 | true, (x : {ty}) => match n with\n\
         \x20   | 0 => {done}\n\
         \x20   | n + 1 => go true (show {ty} from {step}) n\n\
         \x20 | false, (x : {other}) => {done2}\n\n\
         def main (args : List String) : IO Unit := do\n\
         \x20 let n0 := {steps}\n\
         \x20 for j in [0:4] do\n\
         \x20   let k := j + args.length\n\
         \x20   IO.println s!\"flag_{idx}: {{go true (show {ty} from {one}) n0}}\"\n\
         \x20   IO.println s!\"flag_{idx}: {{go false (show {other} from {two}) n0}}\"\n"
    )
}

/// Family 9: a loop that calls, on a branch it does not take, a function that would abort or run for
/// ever with the arguments it has: evaluated early, it does.
fn gen_guarded_call_case(rng: &mut Random, idx: usize) -> String {
    let (def, bad) = *rng.pick(&[
        ("2 ^ b.toNat % 3 == 0", "8589934592"),
        ("(1 <<< b.toNat) % 5 == 0", "8589934592"),
        ("spin b 1 % 2 == 0", "4611686018427387904"),
        ("(List.range b.toNat).length % 2 == 0", "1099511627776"),
    ]);
    let steps = rng.below(7);
    let branches: String = (1..=10)
        .map(|b| {
            format!(
                "  if b == {b} then {} else\n",
                if (b + idx) % 3 == 0 { "true" } else { "false" }
            )
        })
        .collect();
    let guard = *rng.pick(&["acc == 12345", "b < 1000", "n == 99"]);
    format!(
        "def spin (n h : UInt64) : UInt64 := if h0 : n = 0 then h else spin (n - 1) (h * 31 + n)\n\
         termination_by n.toNat\ndecreasing_by\n\
         \x20 have : n.toNat ≠ 0 := fun h => h0 (UInt64.toNat_inj.mp h)\n\
         \x20 have : (n - 1).toNat = n.toNat - 1 := UInt64.toNat_sub_of_le n 1 (by\n\
         \x20   rw [UInt64.le_iff_toNat_le]; show 1 ≤ n.toNat; omega)\n  omega\n\n\
         @[noinline] def costly (b : UInt64) : Bool :=\n{branches}  {def}\n\n\
         @[noinline] def go (b : UInt64) (acc : Nat) (n : Nat) : Nat :=\n\
         \x20 match n with\n  | 0 => acc\n\
         \x20 | n + 1 => if {guard} then (if costly b then 7 else go b (acc + 1) n) else go b (acc + 2) n\n\n\
         def main (args : List String) : IO Unit := do\n\
         \x20 let b : UInt64 := {bad} + args.length.toUInt64\n\
         \x20 IO.println s!\"guarded_{idx}: {{go b 0 0}} {{go b 0 {steps}}} {{go 12 1 {steps}}}\"\n"
    )
}

/// Family 10: self tail calls that swap, repeat or mix their parameters, the loop run twice in one
/// caller, in one branch only and inside another loop, and a loop that returns one of its own
/// objects: the jump back has to read every argument before it writes any.
fn gen_parameter_shuffle_case(rng: &mut Random, idx: usize) -> String {
    let ty = *rng.pick(&["UInt64", "UInt32", "UInt8", "Nat"]);
    let m = if ty == "Nat" { " % 1000003" } else { "" };
    let arg = |rng: &mut Random| {
        let e = *rng.pick(&["b", "a", "c", "a + b", "b * 3 + c", "c + 1", "a ^^^ b"]);
        if m.is_empty() || e.len() == 1 {
            format!("({e})")
        } else {
            format!("(({e}){m})")
        }
    };
    let (x, y, z) = (arg(rng), arg(rng), arg(rng));
    let (u, v, w) = (arg(rng), arg(rng), arg(rng));
    let odd = 2 + rng.below(4);
    let swap = if rng.chance(1, 2) { "q p" } else { "q q" };
    let steps = 1 + rng.below(20);
    format!(
        "@[noinline] def mix (n : Nat) (a b c : {ty}) : {ty} :=\n\
         \x20 match n with\n  | 0 => a * 31 + b * 7 + c\n\
         \x20 | n + 1 => if n % {odd} == 0 then mix n {x} {y} {z} else mix n {u} {v} {w}\n\n\
         partial def small (i n a b : UInt64) : UInt64 := if i < n then small (i + 1) n b (a + i) else a * 31 + b\n\n\
         partial def pick (i n : UInt64) (p q : Array Nat) : Array Nat := if i < n then pick (i + 1) n {swap} else p\n\n\
         @[noinline] def twice (n k : UInt64) (o : Option Nat) : UInt64 :=\n\
         \x20 let r := small 0 n 1 k\n  let s := small k n r 3\n\
         \x20 match o with\n  | none => r + s\n  | some t => small s.toUInt8.toUInt64 (300 + t.toUInt64) s r + r\n\n\
         partial def outer (i n acc : UInt64) : UInt64 := if i < n then outer (i + 1) n (acc ^^^ small 0 i acc n) else acc\n\n\
         def main (args : List String) : IO Unit := do\n\
         \x20 for j in [0:4] do\n    let k := j + args.length\n\
         \x20   let (a, b) := (#[k, 1], #[k, 2, 3])\n\
         \x20   let c := (pick 0 k.toUInt64 a b).push 9\n\
         \x20   IO.println s!\"shuffle_{idx}: {{mix {steps} (OfNat.ofNat 3) (OfNat.ofNat 5) (OfNat.ofNat 7)}} {{twice (k.toUInt64 + 5) 2 none}} {{twice 9 k.toUInt64 (some k)}} {{outer 0 (k.toUInt64 + 4) 1}} {{a}} {{b}} {{c}} {{pick 0 k.toUInt64 #[] a}}\"\n"
    )
}

/// Family 11: functions that call one another in a circle and hand on, by borrowing, a small
/// structure each turn makes and the next one reads: once one is inlined into the other the circle
/// is a loop, whose every turn may build its structure where the last turn's still is.
fn gen_borrowed_circle_case(rng: &mut Random, idx: usize) -> String {
    // A field's type, its value on turn `n` with the flag `k`, and its number.
    let fields = [
        ("Bool", "(n % 3 == 0)", "(if x.V then 11 else 7)"),
        ("Bool", "k", "(if x.V then 5 else 2)"),
        ("UInt8", "n.toUInt8", "x.V.toUInt64"),
        ("Fin 200", "(Fin.ofNat 200 n.toNat)", "x.V.val.toUInt64"),
        ("Nat", "(n.toNat % 9)", "x.V.toUInt64"),
        (
            "Option Bool",
            "(some (n % 2 == 0))",
            "(match x.V with | some true => 3 | some false => 4 | none => 9)",
        ),
        ("Nat", "(n.toNat * 1000003)", "x.V.toUInt64"),
        ("String", "(toString n)", "x.V.length.toUInt64"),
    ];
    // The fields are of types the structure takes as parameters, so each is an object, boxed when
    // it is small; half the time all are small, and nothing is left to release.
    let count = 2 + rng.below(3);
    let kinds = if rng.chance(1, 2) { 3 } else { fields.len() };
    let chosen: Vec<_> = (0..count).map(|_| fields[rng.below(kinds)]).collect();
    let letters: String = (0..count).map(|i| format!(" (t{i} : Type)")).collect();
    let decls: String = (0..count).map(|i| format!("  v{i} : t{i}\n")).collect();
    let types: String = chosen.iter().map(|f| format!(" ({})", f.0)).collect();
    let made: Vec<&str> = chosen.iter().map(|f| f.1).collect();
    let read: Vec<String> = (0..count)
        .map(|i| format!("{} * {}", chosen[i].2.replace('V', &format!("v{i}")), i + 3))
        .collect();
    // One, two or three functions in the circle, the structure handed on as it is or made in each.
    let circle = 1 + rng.below(3);
    let borrow = if rng.below(4) == 0 { "" } else { "@& " };
    let acc = if rng.below(4) == 0 { "Nat" } else { "UInt64" };
    let of = |e: &str| {
        if acc == "Nat" {
            format!("(({e}).toNat % 1000003)")
        } else {
            format!("({e})")
        }
    };
    let mut s = format!(
        "structure S{letters} where\n{decls}\n\
         abbrev R := S{types}\n\n\
         @[noinline] def val (x : {borrow}R) : UInt64 := {}\n\nmutual\n",
        read.join(" + ")
    );
    for c in 0..circle {
        let next = (c + 1) % circle;
        let (attr, step) = if c == 0 {
            ("@[noinline] ", "(n - 1)")
        } else {
            ("", "n")
        };
        // One that only hands on what it is given is small enough to be inlined.
        if c > 0 && rng.below(3) > 0 {
            s += &format!(
                "partial def c{c} (n : UInt64) (k : Bool) (x : {borrow}R) (acc : {acc}) : {acc} :=\n\
                 \x20 c{next} {step} k x acc\n"
            );
            continue;
        }
        let makes = c == 0 || rng.below(3) == 0;
        let body = if makes {
            format!(
                "    let y : R := ⟨{}⟩\n    c{next} {step} (!k) y (acc * 7 + {} * 5 + {})\n",
                made.join(", "),
                of("val y"),
                of("val x"),
            )
        } else {
            format!("    c{next} {step} k x (acc + {})\n", of("val x"))
        };
        s += &format!(
            "{attr}partial def c{c} (n : UInt64) (k : Bool) (x : {borrow}R) (acc : {acc}) : {acc} :=\n\
             \x20 if n == 0 then acc\n  else\n{body}"
        );
    }
    let turns = 1 + rng.below(9);
    s + &format!(
        "end\n\n\
         def main (args : List String) : IO Unit := do\n\
         \x20 for j in [0:3] do\n\
         \x20   let n := (args.length + j + {turns}).toUInt64\n\
         \x20   let k := j == 1\n\
         \x20   IO.println s!\"circle_{idx}: {{c0 n k ⟨{}⟩ 1}}\"\n",
        made.join(", ")
    )
}

/// The elements of the arrays [`foreign_makers`] makes: a type, its declaration, a value made from
/// the number `i`, and what a reader adds up of `a[n]!`, as a `UInt64`.
const FOREIGN: [(&str, &str, &str, &str); 4] = [
    (
        "FU",
        "structure FU where\n  x : UInt64\n  y : UInt64\n",
        "⟨i.toUInt64 * 3 + 7, 8⟩",
        "E.x * 5 + E.y",
    ),
    (
        "FF",
        "structure FF where\n  x : Float\n  k : UInt32\n",
        "⟨i.toFloat * 0.5, i.toUInt32 + 1⟩",
        "(E.x * 4).toUInt64 + E.k.toUInt64",
    ),
    (
        "FH",
        "structure FH where\n  v : FU\n  n : Nat\n",
        "⟨⟨i.toUInt64 + 7, 8⟩, i + 10⟩",
        "E.v.x * 5 + E.v.y + E.n.toUInt64",
    ),
    (
        "FB",
        "structure FB where\n  p : FF\n  q : FU\n",
        "⟨⟨i.toFloat * 0.25, 3⟩, ⟨9, i.toUInt64⟩⟩",
        "(E.p.x * 8).toUInt64 + E.p.k.toUInt64 + E.q.x * 3 + E.q.y",
    ),
];

/// The shared module's makers of arrays, one set for each type of [`FOREIGN`]: an array handed out
/// by itself, in a pair, in a structure's third field, in a holder and by a closure, by functions
/// too big to be inlined into the module that calls them.
fn foreign_makers() -> String {
    let big = |result: &str| {
        let branches: String = (1..=12)
            .map(|b| {
                format!(
                    "  if k == {} then {} else\n",
                    100 * b,
                    result.replace('K', "(k + 2)")
                )
            })
            .collect();
        format!("{branches}  {}\n", result.replace('K', "k"))
    };
    let mut s = String::new();
    for (t, decl, value, _) in FOREIGN {
        s += &format!(
            "\n{decl}\nstructure In{t} where\n  a : Nat\n  b : String\n  c : Array {t}\n\n\
             structure Of{t} where\n  c : Array {t}\n  a : Nat\n\n\
             def go{t} : Nat → Array {t} → Array {t}\n  | 0, a => a\n\
             \x20 | i + 1, a => go{t} i (a.push {value})\n\
             @[noinline] def arr{t} (k : Nat) : Array {t} := go{t} k #[]\n\
             @[noinline] def fst{t} (k : Nat) : Array {t} × Nat :=\n{}\
             @[noinline] def snd{t} (k : Nat) : Nat × Array {t} :=\n{}\
             @[noinline] def in{t} (k : Nat) : In{t} :=\n{}\
             @[noinline] def of{t} (k : Nat) : Of{t} :=\n{}\
             @[noinline] def fun{t} (k : Nat) : Nat → Array {t} :=\n{}",
            big(&format!("(arr{t} K, K)")),
            big(&format!("(K, arr{t} K)")),
            big(&format!("⟨K, \"b\", arr{t} K⟩")),
            big(&format!("⟨arr{t} K, K⟩")),
            big(&format!("(fun j => arr{t} (K + j))")),
        );
    }
    s
}

/// Family 12: an array another module made, taken directly or out of what that module returned, and
/// read by a function that also reads arrays made here, with a default made here: the layout of
/// such an array is Lean's, whatever this module's own have.
fn gen_foreign_value_case(rng: &mut Random, idx: usize) -> String {
    let (t, _, value, read) = *rng.pick(&FOREIGN);
    let taken = *rng.pick(&[
        "(arrT K)",
        "(fstT K).1",
        "(sndT K).2",
        "(inT K).c",
        "(ofT K).c",
        "(funT K 1)",
    ]);
    let taken = taken.replace('T', t);
    let of = |k: &str| taken.replace('K', k);
    let own = rng.below(3) > 0;
    let len = 2 + rng.below(5);
    let (d, w) = (rng.below(50), 1 + rng.below(3));
    // The array is made each turn, or once and handed on.
    let each = rng.chance(1, 2);
    let elem = read.replace('E', "(a[n]!)");
    let mut s = format!(
        "import IrFuzzHelper\nopen IrFuzzHelper\n\n\
         instance : Inhabited {t} := ⟨let i := {d}; {value}⟩\n\n\
         def own : Nat → Array {t} → Array {t}\n  | 0, a => a\n\
         \x20 | i + 1, a => own i (a.push {value})\n\n"
    );
    s += &if each {
        format!(
            "def rd (k n : Nat) (acc : UInt64) : UInt64 :=\n  match n with\n  | 0 => acc\n\
             \x20 | n + 1 => let a := {}; rd k n (acc * 31 + {elem})\n\n",
            of("k")
        )
    } else {
        format!(
            "def rd (a : Array {t}) (n : Nat) (acc : UInt64) : UInt64 :=\n  match n with\n  | 0 => acc\n\
             \x20 | n + 1 => rd a n (acc * 31 + {elem})\n\n"
        )
    };
    let mine = if each {
        "0".to_string()
    } else {
        "rd (own k #[]) (k + 1) 1".to_string()
    };
    let theirs = if each {
        format!("rd k (k + {w}) 2")
    } else {
        format!("rd {} (k + {w}) 2", of("k"))
    };
    let both = if own {
        format!("{{{mine}}} {{{theirs}}}")
    } else {
        format!("{{{theirs}}}")
    };
    s + &format!(
        "def main (args : List String) : IO Unit := do\n  for j in [0:3] do\n\
         \x20   let k := args.length + j + {len}\n\
         \x20   IO.println s!\"foreign_{idx}: {both} {{{}.size}}\"\n",
        of("k")
    )
}

/// Family 13: a function whose result's type a flag picks, with one caller taking a result apart at
/// once and another keeping one whole and reading all of it later: which constructor the function
/// returns, and how many fields it has, is known where the flag is and nowhere else.
fn gen_flag_result_case(rng: &mut Random, idx: usize) -> String {
    // A type, a value of it made from the number `n`, and a number made of all of a value `r`.
    let types = [
        ("Nat × Nat", "(n, n + 1)", "r.1 * 3 + r.2"),
        ("RThree", "⟨n, n + 1, n + 2⟩", "r.a * 5 + r.b * 3 + r.c"),
        (
            "RWord",
            "⟨n, n + 1, n.toUInt64 * 9⟩",
            "r.a * 5 + r.b * 3 + r.w.toNat",
        ),
        (
            "RFour",
            "⟨n, n + 1, n + 2, n * 4⟩",
            "r.a * 5 + r.b * 3 + r.c + r.d * 7",
        ),
        ("ROne", "⟨n, n.toUInt8⟩", "r.a * 5 + r.t.toNat"),
        (
            "Option Nat",
            "(if n % 2 == 0 then none else some n)",
            "r.getD 77",
        ),
        (
            "Except Nat (Nat × Nat)",
            "(if n % 3 == 0 then .error n else .ok (n, n + 4))",
            "(match r with | .error e => e | .ok p => p.1 * 3 + p.2)",
        ),
        (
            "String × Nat",
            "(toString n, n * 2)",
            "r.1.length * 3 + r.2",
        ),
        ("Nat", "(n * 11)", "r"),
    ];
    let count = 2 + rng.below(3);
    let chosen: Vec<_> = (0..count).map(|_| *rng.pick(&types)).collect();
    // Enough branches that the function is not inlined.
    let big = |value: &str, from: usize| {
        let branches: String = (1..=7)
            .map(|b| {
                format!(
                    "if n == {} then (fun n => {value}) (n + {b}) else ",
                    from + b
                )
            })
            .collect();
        format!("{branches}{value}")
    };
    let flags: Vec<String> = (0..count).map(|i| format!("| f{i}")).collect();
    let results: String = (0..count)
        .map(|i| format!("  | .f{i} => {}\n", chosen[i].0))
        .collect();
    let made: String = (0..count)
        .map(|i| {
            format!(
                "  | .f{i} => ({} : {})\n",
                big(chosen[i].1, 1000 * (i + 1)),
                chosen[i].0
            )
        })
        .collect();
    let mut s = format!(
        "structure RThree where\n  a : Nat\n  b : Nat\n  c : Nat\n\
         structure RWord where\n  a : Nat\n  b : Nat\n  w : UInt64\n\
         structure RFour where\n  a : Nat\n  b : Nat\n  c : Nat\n  d : Nat\n\
         structure ROne where\n  a : Nat\n  t : UInt8\n\n\
         inductive Fl where {}\n\n\
         abbrev Res : Fl → Type\n{results}\n\
         @[noinline] def make (k : Fl) (n : Nat) : Res k := match k with\n{made}\n\
         @[noinline] def pass (k : Fl) (n : Nat) : Res k := {}\n\n",
        flags.join(" "),
        big("(make k n)", 9000),
    );
    let mut prints = Vec::new();
    for (i, &(ty, _, read)) in chosen.iter().enumerate() {
        let f = if rng.chance(1, 2) { "make" } else { "pass" };
        // Both kinds of caller, or one of them.
        let which = rng.below(4);
        if which != 0 {
            s += &format!(
                "@[noinline] def apart{i} (n : Nat) : Nat := let r : {ty} := {f} .f{i} n; {read}\n"
            );
            prints.push(format!("{{apart{i} n}}"));
        }
        if which != 1 {
            s += &format!(
                "@[noinline] def whole{i} (n : Nat) : List ({ty}) := [{f} .f{i} n, {f} .f{i} (n + 1)]\n\
                 def sum{i} (l : List ({ty})) : Nat := l.foldl (fun s r => s * 7 + {read}) 0\n"
            );
            prints.push(format!("{{sum{i} (whole{i} n)}}"));
        }
    }
    s + &format!(
        "\ndef main (args : List String) : IO Unit := do\n  for j in [0:4] do\n\
         \x20   let n := args.length + j + {}\n    IO.println s!\"result_{idx}: {}\"\n",
        rng.below(100),
        prints.join(" ")
    )
}

/// Family 14: a type of up to 70 constructors whose last alternatives do the same (one `default`
/// alternative, which knows only what its value is not), holding a value the caller still uses and
/// a function updates in place where it may: whether it may is asked of the value, whatever is
/// known of the constructor that held it.
fn gen_wide_type_case(rng: &mut Random, idx: usize) -> String {
    let wide = *rng.pick(&[3usize, 7, 8, 9, 10, 12, 17, 33, 64, 66, 70]);
    let same = 2 + rng.below(2);
    // What it holds: its type, a value made from `k`, and `upd`'s alternatives.
    let (held, made, upd) = *rng.pick(&[
        (
            "List Nat",
            "[k, k + 1, 3]",
            "| [] => []\n    | x :: xs => (x + n) :: xs",
        ),
        (
            "Tree",
            "(.node (.node .leaf k .leaf) (k + 1) .leaf)",
            "| .leaf => .leaf\n    | .node l x r => .node l (x + n) r",
        ),
        (
            "Option (Nat × Nat)",
            "(some (k, 2))",
            "| none => none\n    | some (a, b) => some (a + n, b)",
        ),
        (
            "Except String (List Nat)",
            "(.ok [k, 1])",
            "| .error e => .error (e ++ \"!\")\n    | .ok xs => .ok (n :: xs)",
        ),
    ]);
    let ctors: String = (0..wide)
        .map(|c| format!("  | c{c} (a : {held}) (n : Nat)\n"))
        .collect();
    let own = wide - same;
    let alts: String = (0..wide)
        .map(|c| {
            let result = if c < own {
                format!("(a, n + {c})")
            } else {
                "(upd d a n, n)".to_string()
            };
            format!("  | .c{c} a n => {result}\n")
        })
        .collect();
    // Mostly the constructors of the `default` alternative.
    let used = if rng.below(4) == 0 {
        rng.below(wide)
    } else {
        own + rng.below(same)
    };
    let twice = rng.chance(1, 2);
    let (depth, add) = (1 + rng.below(3), 1 + rng.below(90));
    let second = if twice {
        format!("  let r := (f {depth} (.c{used} r.1 {add}))\n")
    } else {
        String::new()
    };
    format!(
        "inductive Tree where\n  | leaf\n  | node (l : Tree) (x : Nat) (r : Tree)\n  deriving Repr\n\n\
         inductive T where\n{ctors}\n\
         @[noinline] def upd (d : Nat) (a : {held}) (n : Nat) : {held} := match d with\n\
         \x20 | 0 => match a with\n    {upd}\n\
         \x20 | d + 1 => upd d a n\n\n\
         @[noinline] def f (d : Nat) (x : T) : ({held}) × Nat := match x with\n{alts}\n\
         @[noinline] def both (d : Nat) (p : {held}) (r : ({held}) × Nat) : String := match d with\n\
         \x20 | 0 => (repr p).pretty ++ \" \" ++ (repr r.1).pretty ++ \" \" ++ toString r.2\n\
         \x20 | d + 1 => both d p r\n\n\
         @[noinline] def go (k : Nat) : String :=\n\
         \x20 let p : {held} := {made}\n\
         \x20 let r := f {depth} (.c{used} p {add})\n{second}\
         \x20 both 2 p r\n\n\
         def main (args : List String) : IO Unit := do\n\
         \x20 for j in [0:3] do IO.println s!\"wide_{idx}: {{go (args.length + j)}}\"\n"
    )
}

/// Family 15: a value that is a type for one flag, which compiled code does not keep, and data for
/// the other, bound by a `let` and stored after the `match` that makes it, so that it crosses a
/// join point. Stock Lean loses the data there: it prints 0 for 5. slean's compiler keeps it (spec 023
/// FR120), so slean must print what the program means, which is worked out here ([`meant`]), and stock
/// Lean that or what it loses: anything else says that it has changed. A function given the type must
/// build too: the variable that held it is `◾` once inlined.
fn gen_type_or_data_case(rng: &mut Random, idx: usize) -> String {
    // The data's type, a value of it made from `n`, how to print `y`, and what that is, kept and lost. What
    // is left of a lost value is `box(0)`, which each of these types has (0, `[]`, `none`, `false`): read as
    // a pair or a machine word, it is a crash of stock Lean's.
    type Data = (
        &'static str,
        &'static str,
        &'static str,
        fn(usize) -> String,
        &'static str,
    );
    const DATA: [Data; 5] = [
        (
            "ULift.{1} Nat",
            "⟨n + 5⟩",
            "toString y.down",
            |n| (n + 5).to_string(),
            "0",
        ),
        (
            "ULift.{1} (List Nat)",
            "⟨[n, 7]⟩",
            "toString y.down.length",
            |_| "2".into(),
            "0",
        ),
        (
            "ULift.{1} (Option Nat)",
            "⟨some n⟩",
            "toString y.down",
            |n| format!("(some {n})"),
            "none",
        ),
        ("PUnit.{2}", "⟨⟩", "\"unit\"", |_| "unit".into(), "unit"),
        (
            "ULift.{1} Bool",
            "⟨n % 5 != 1⟩",
            "toString y.down",
            |n| (n % 5 != 1).to_string(),
            "false",
        ),
    ];
    let (data, made, shown, kept, lost) = *rng.pick(&DATA);
    let ty = *rng.pick(&["Nat", "String", "Bool"]);
    let (fields, stored) = *rng.pick(&[
        ("y : F b\n  n : Nat\n  m : Nat", "⟨y, k, k + n⟩"),
        ("n : Nat\n  y : F b\n  m : Nat", "⟨k, y, k + n⟩"),
        ("n : Nat\n  m : Nat\n  y : F b", "⟨k, k + n, y⟩"),
    ]);
    // `f`'s own `match` may be told its flag, once inlined, or not.
    let direct = rng.chance(1, 2);
    let make = if direct {
        format!("let y : F b := match b with | true => ({ty} : Type) | false => ({made} : {data})")
    } else {
        format!(
            "let y : F b := match b with\n    | true => if n % 2 == 0 then ({ty} : Type) else (Unit : Type)\n    | false => if n % 3 == 0 then ({made} : {data}) else (let n := n * 2; {made})"
        )
    };
    let (depth, rounds) = (1 + rng.below(3), 2 + rng.below(4));
    let prints = |keeps: bool| -> String {
        let line = |i: usize| {
            let n = if direct || i % 3 == 0 { i } else { 2 * i };
            let y = if keeps { kept(n) } else { lost.to_owned() };
            let (k, m, held) = (2 * i + 1, 3 * i + 1, i % 2 * 2);
            let all = vec![y.as_str(); held].join(", ");
            format!("typed_{idx}: {y} {k} {m} {k} {m} {k} {held} [{all}] {held}\n")
        };
        (0..rounds).map(line).collect()
    };
    let (means, loses) = (prints(true), prints(false));
    format!(
        "/- means:\n{means}-/\n/- loses:\n{loses}-/\n\
         set_option linter.unusedVariables false\n\
         abbrev F (b : Bool) : Type 1 := match b with\n  | true => Type\n  | false => {data}\n\n\
         structure P (b : Bool) where\n  {fields}\n\n\
         @[noinline] def use (d n : Nat) : Nat := match d with\n  | 0 => n * 2 + 1\n  | d + 1 => use d n\n\n\
         @[noinline] def f (b : Bool) (n : Nat) : P b :=\n  {make}\n  let k := use {depth} n\n  {stored}\n\n\
         @[noinline] def hold (b : Bool) (y : F b) (n : Nat) : Nat × List (F b) :=\n\
         \x20 if n % 2 == 0 then (use 1 n, []) else (use 2 n, [y, y])\n\n\
         def shown (y : F false) : String := {shown}\n\n\
         def main (args : List String) : IO Unit := do\n\
         \x20 for i in [0:{rounds}] do\n\
         \x20   let p := f false (i + args.length)\n\
         \x20   let q := f true (i + args.length)\n\
         \x20   let r := hold true q.y i\n\
         \x20   let s := hold false p.y i\n\
         \x20   let t := hold true {ty} i\n\
         \x20   IO.println s!\"typed_{idx}: {{shown p.y}} {{p.n}} {{p.m}} {{q.n}} {{q.m}} {{r.1}} {{r.2.length}} {{s.2.map shown}} {{t.2.length}}\"\n"
    )
}

/// What a program of [`gen_type_or_data_case`] prints by what it means, and what it prints where the data is lost. `None` for
/// every other program, whose measure is what stock Lean's compiled code prints.
fn meant(program: &str) -> Option<[String; 2]> {
    let told = |of: &str| {
        let (_, rest) = program.split_once(&format!("/- {of}:\n"))?;
        Some(rest.split_once("-/")?.0.to_owned())
    };
    Some([told("means")?, told("loses")?])
}

/// Family 16: a value one thread hands another and uses again after, updated and read once its
/// first cells may have been freed and taken. No thread is reached from `main`, which prints what
/// `inLean` must: `lean` runs that one from the library, and it compares each result with the one
/// computed without a thread.
fn gen_threads_case(rng: &mut Random, idx: usize) -> String {
    // The value's type, one made from `n`, `upd`'s alternatives and a number read from it all.
    let (held, made, upd, sum) = *rng.pick(&[
        (
            "List Nat",
            "[n, n + 1, n + 2]",
            "| [] => []\n    | x :: xs => (x + k) :: xs",
            "a.foldl (· * 3 + ·) 0",
        ),
        (
            "Tree",
            "(.node (.node .leaf n .leaf) (n + 1) (.node .leaf (n + 2) .leaf))",
            "| .leaf => .leaf\n    | .node l x r => .node r (x + k) l",
            "a.sum",
        ),
        (
            "Array Nat",
            "#[n, n + 1, n + 2, n + 3]",
            "| a => a.map (· + k)",
            "a.foldl (· * 3 + ·) 0",
        ),
        (
            "Nat × List Nat",
            "(n, [n + 1, n + 2])",
            "| (x, y :: ys) => (x + 1, (y + k) :: ys)\n    | (x, []) => (x, [])",
            "a.2.foldl (· * 3 + ·) a.1",
        ),
    ]);
    // What the thread does with it, and how many hold it at once.
    let work = *rng.pick(&[
        "sum 1 xs",
        "sum 1 (upd 1 xs 7)",
        "sum 0 (upd 0 (upd 0 xs 1) 2)",
    ]);
    let second = *rng.pick(&[
        "",
        "  let u := SPAWN (fun _ => sum 2 xs + 1)\n",
        "  let u := t.map (fun k => k + sum 1 xs)\n",
    ]);
    let second_read = if second.is_empty() { "0" } else { "u.get" };
    let (d, reuse) = (rng.below(3), 1 + rng.below(4));
    // `par` with threads, `seq` without: the same but for who computes.
    let body = |spawn: &str, map: &str| {
        format!(
            "  let xs := mk 1 n\n  let t := {spawn} (fun _ => {work})\n{}  let a := t.get\n\
             \x20 let k := sum 1 (upd {d} xs (a % 97))\n  let ws := (List.range {reuse}).map (fun j => mk 1 (k + j))\n\
             \x20 let b := {second_read}\n  let c := sum (k % 2) (upd 1 xs 3)\n\
             \x20 [a, k, b, c, sum 1 xs, (ws.map (sum 0)).foldl (· + ·) 0]\n",
            second.replace("SPAWN", spawn).replace("t.map", map)
        )
    };
    format!(
        "inductive Tree where\n  | leaf\n  | node (l : Tree) (x : Nat) (r : Tree)\n\n\
         def Tree.sum : Tree → Nat\n  | .leaf => 1\n  | .node l x r => l.sum * 5 + x * 3 + r.sum\n\n\
         /-- What a task is without a thread. -/\nstructure Now where\n  get : Nat\n\
         def now (f : Unit → Nat) : Now := ⟨f ()⟩\n\
         def Now.map (f : Nat → Nat) (t : Now) : Now := ⟨f t.get⟩\n\n\
         @[noinline] def mk (d n : Nat) : {held} := match d with\n  | 0 => {made}\n  | d + 1 => mk d n\n\n\
         @[noinline] def upd (d : Nat) (a : {held}) (k : Nat) : {held} := match d with\n\
         \x20 | 0 => match a with\n    {upd}\n  | d + 1 => upd d a k\n\n\
         @[noinline] def sum (d : Nat) (a : {held}) : Nat := match d with\n  | 0 => {sum}\n  | d + 1 => sum d a\n\n\
         @[noinline] def par (n : Nat) : List Nat :=\n{}\n\
         @[noinline] def seq (n : Nat) : List Nat :=\n{}\n\
         def inLean : IO Unit := do\n  for n in [0:4] do\n\
         \x20   let (a, b) := (par n, seq n)\n\
         \x20   IO.println s!\"threads_{idx}: {{if a == b then \"same\" else s!\"{{a}} for {{b}}\"}}\"\n\n\
         def main : IO Unit := do\n  for _ in [0:4] do IO.println \"threads_{idx}: same\"\n",
        body("Task.spawn", "t.map"),
        body("now", "t.map"),
    )
}

/// A library whose modules `lean` loads as native code, linked with an argument (which makes Lake
/// link it from the executables' object files).
const PRECOMPILED: &str = "precompileModules = true\nmoreLinkArgs = [\"-lm\"]\n";

/// How long a program has: one that evaluates early what it never needs may not end.
const RUN_TIMEOUT: std::time::Duration = std::time::Duration::from_secs(60);

/// How long a build of all the programs has: a few minutes on a machine of its own.
const BUILD_TIMEOUT: std::time::Duration = std::time::Duration::from_secs(1800);

/// `LEAN_BACKTRACE` for every run: a panic's trace is each side's own, so nothing compares it, and official Lean takes some 45 ms to write one. (Dec 28:
/// a program with 1,298 panics took it 57 s and slean 2, so it was over [`RUN_TIMEOUT`] beside other work; without traces both take under one.)
const NO_TRACES: &str = "0";

/// What `SLEAN_TUNE` says for the engine that compiles just in time: each function at its first call, and what the command's own says besides
/// (`jit-tier2=0`: thoroughly at once).
fn just_in_time(own: Option<&str>) -> String {
    let own = own.map(str::trim).filter(|own| !own.is_empty());
    std::iter::once("jit-threshold=1")
        .chain(own)
        .collect::<Vec<_>>()
        .join(",")
}

fn run_lean_file(
    lean_bin: &Path,
    cwd: &Path,
    file: &Path,
    lean_path: &Path,
    extra_env: &[(&str, &str)],
    xdg: &Path,
) -> Result<(i32, String, String), String> {
    let arg = std::ffi::OsString::from("--run");
    run_lean(lean_bin, arg, cwd, file, lean_path, extra_env, xdg)
}

fn run_lean(
    lean_bin: &Path,
    arg: std::ffi::OsString,
    cwd: &Path,
    file: &Path,
    lean_path: &Path,
    extra_env: &[(&str, &str)],
    xdg: &Path,
) -> Result<(i32, String, String), String> {
    let mut cmd = Command::new(lean_bin);
    cmd.arg(arg)
        .arg(file)
        .current_dir(cwd)
        .env("LEAN_PATH", lean_path)
        .env("LEAN_BACKTRACE", NO_TRACES)
        .env("XDG_CACHE_HOME", xdg);
    for &(k, v) in extra_env {
        cmd.env(k, v);
    }
    let out = crate::ide_smoke::output_within(cmd, RUN_TIMEOUT)?;
    Ok((
        out.status.code().unwrap_or(-1),
        String::from_utf8_lossy(&out.stdout).into_owned(),
        String::from_utf8_lossy(&out.stderr).into_owned(),
    ))
}

/// Family 17: functions of more parameters than their caller has variables, called with an argument
/// repeated, permuted or a literal, with and without a branch: put into the caller, the function's own
/// variables have to be told from its parameters.
fn gen_few_variables_case(rng: &mut Random, idx: usize) -> String {
    let ty = *rng.pick(&["Nat", "UInt64", "UInt16"]);
    let m = if ty == "Nat" { " % 1000003" } else { "" };
    let mut src = String::new();
    // Called through a closure: called from `main`, they would be part of it, which has many variables.
    let mut callers = [Vec::new(), Vec::new()];
    for f in 0..4 {
        let params: Vec<String> = (0..2 + rng.below(6)).map(|k| format!("p{k}")).collect();
        let last = params.len() - 1;
        let mut known = params.clone();
        let mut body = String::new();
        // Two in four are one line: `(a + b) * c`, the smallest functions, put into their callers first.
        let short = f % 2 == 1;
        for t in 0..if short { 0 } else { 1 + rng.below(4) } {
            let (a, b) = (rng.pick(&known).clone(), rng.pick(&known).clone());
            let op = *rng.pick(&["+", "*", "-", "^^^"]);
            body.push_str(&format!("  let t{t} := ({a} {op} {b}){m}\n"));
            known.push(format!("t{t}"));
        }
        let sum = |rng: &mut Random, known: &[String]| {
            let (a, b) = (rng.pick(known).clone(), known[known.len() - 1].clone());
            format!("{b} * 7 + {a} * 5 + p{last} * 3 + p0")
        };
        let result = if short {
            let part = |rng: &mut Random| rng.pick(&known).clone();
            let (a, b, c) = (part(rng), part(rng), part(rng));
            let (o, p) = (*rng.pick(&["+", "*", "-"]), *rng.pick(&["+", "*"]));
            format!("(({a} {o} {b}) {p} {c}){m}")
        } else if rng.chance(1, 2) {
            let (yes, no) = (sum(rng, &known), sum(rng, &known));
            format!("if p{last} < {} then {yes} else {no}", rng.pick(&known))
        } else {
            sum(rng, &known)
        };
        src.push_str(&format!(
            "@[noinline] def f{f} ({} : {ty}) : {ty} :=\n{body}  {result}\n",
            params.join(" ")
        ));
        for (g, vars) in ["x", "x y"].into_iter().enumerate() {
            let names: Vec<&str> = vars.split(' ').collect();
            let args: Vec<&str> = params
                .iter()
                .map(|_| {
                    if rng.below(5) == 0 {
                        *rng.pick(&["2", "11"])
                    } else {
                        *rng.pick(&names)
                    }
                })
                .collect();
            src.push_str(&format!(
                "@[noinline] def g{f}{g} ({vars} : {ty}) : {ty} := f{f} {}\n",
                args.join(" ")
            ));
            callers[g].push(format!("g{f}{g}"));
        }
    }
    let [one, two] = callers.map(|c| c.join(", "));
    let (a, b) = if rng.chance(1, 2) {
        ("a", "b")
    } else {
        ("b", "a")
    };
    let conv = if ty == "Nat" {
        "n".to_string()
    } else {
        format!("n.to{ty}")
    };
    format!(
        "set_option linter.unusedVariables false\n\
         {src}\
         @[noinline] def put (a b c : Nat) (xs ys : List Nat) : List Nat := match xs with\n\
         \x20 | [] => ({a} + c) :: {b} :: ys\n\
         \x20 | x :: xs => (x + {a}) :: c :: {b} :: (ys ++ xs)\n\
         @[noinline] def puts (xs : List Nat) : List Nat := put xs.length xs.length 5 xs xs\n\
         @[noinline] def putAll (xs : List Nat) : List Nat := put 1 2 3 xs xs\n\
         def main (args : List String) : IO Unit := do\n\
         \x20 for j in [0:4] do\n\
         \x20   let n := j + args.length\n\
         \x20   let k : {ty} := {conv}\n\
         \x20   let xs := List.range n\n\
         \x20   let one : List ({ty} → {ty}) := [{one}]\n\
         \x20   let two : List ({ty} → {ty} → {ty}) := [{two}]\n\
         \x20   let more := two.map fun g => g (OfNat.ofNat 3 + k) (OfNat.ofNat 9 * k)\n\
         \x20   IO.println s!\"few_{idx}: {{one.map (· (OfNat.ofNat 3 + k))}} {{more}} {{puts xs}} {{putAll xs}} {{xs}}\"\n"
    )
}

/// Family 18: cells freed and written again. A type whose constructors have many layouts (objects,
/// `USize`s and other numbers in every mix, some of them equal in size alone), rewritten by functions
/// that take a value apart and build others on some paths only, before and after paths join, with a call
/// in between; with the old values held by nobody else, or read again at the end.
fn gen_freed_cells_case(rng: &mut Random, idx: usize) -> String {
    const SCALARS: [&str; 5] = ["UInt8", "UInt16", "UInt32", "UInt64", "USize"];
    // Each constructor's fields: `T`, `Nat` or a scalar.
    let mut ctors: Vec<Vec<&str>> = Vec::new();
    for _ in 0..3 + rng.below(3) {
        // (half of them laid out as another one: its cells can be used again)
        if !ctors.is_empty() && rng.chance(1, 2) {
            let as_another = rng.pick(&ctors).clone();
            ctors.push(as_another);
            continue;
        }
        let mut fields = vec!["T"; 1 + rng.below(3)];
        fields.extend(vec!["Nat"; rng.below(2)]);
        for _ in 0..rng.below(4) {
            fields.push(*rng.pick(&SCALARS));
        }
        ctors.push(fields);
    }
    // Two that differ in what a cell of one size holds: an object or a number.
    ctors.push(vec!["T", "Nat"]);
    ctors.push(vec!["T", "UInt64"]);
    let mut src = String::from(
        "set_option linter.unusedVariables false\nset_option match.ignoreUnusedAlts true\ninductive T where\n  | nil (n : Nat)\n",
    );
    for (c, fields) in ctors.iter().enumerate() {
        let fields = fields.iter().enumerate();
        let fields: Vec<String> = fields.map(|(i, t)| format!(" (x{i} : {t})")).collect();
        src.push_str(&format!("  | c{c}{}\n", fields.concat()));
    }
    src.push_str(
        "  deriving Inhabited\ndef T.text : Nat → T → String\n  | 0, _ => \"…\"\n  | _, .nil n => s!\"{n}\"\n",
    );
    let binders = |fields: &[&str], p: &str| -> Vec<String> {
        (0..fields.len()).map(|i| format!("{p}{i}")).collect()
    };
    for (c, fields) in ctors.iter().enumerate() {
        let xs = binders(fields, "x");
        let shown = xs.iter().zip(fields).map(|(x, t)| {
            if *t == "T" {
                format!("{{{x}.text d}}")
            } else {
                format!("{{{x}}}")
            }
        });
        let shown: Vec<String> = shown.collect();
        src.push_str(&format!(
            "  | d + 1, .c{c} {} => s!\"({c} {})\"\n",
            xs.join(" "),
            shown.join(" ")
        ));
    }
    // What is at hand on a path: the values of the type, and the numbers.
    #[derive(Clone)]
    struct Known {
        trees: Vec<String>,
        numbers: Vec<(String, &'static str)>,
    }
    let number = |rng: &mut Random, k: &Known, ty: &str| -> String {
        let (x, t) = rng.pick(&k.numbers).clone();
        let n = if t == "Nat" { x } else { format!("{x}.toNat") };
        let e = format!("({n} * 3 + {})", rng.below(9));
        if ty == "Nat" {
            format!("({e} % 1000003)")
        } else {
            format!("({e}.to{ty})")
        }
    };
    let functions = 3 + rng.below(3);
    let make = |rng: &mut Random, k: &Known, me: Option<usize>| -> String {
        let c = rng.below(ctors.len() + 1);
        let Some(fields) = ctors.get(c) else {
            return format!("(T.nil {})", number(rng, k, "Nat"));
        };
        // (one call for each value built: a value's depth bounds how many there are)
        let mut call = me;
        let args = fields.iter().map(|t| {
            if *t != "T" {
                return number(rng, k, t);
            }
            let x = rng.pick(&k.trees).clone();
            match (call.take(), rng.below(3)) {
                // (itself of a part of its argument only: it ends)
                (Some(f), 0) => format!("(f{f} {} (k + 1))", k.trees[0]),
                (Some(f), 1) if f > 0 => format!("(f{} {x} (k + 2))", rng.below(f)),
                _ => x,
            }
        });
        let args: Vec<String> = args.collect();
        format!("(T.c{c} {})", args.join(" "))
    };
    for f in 0..functions {
        src.push_str(&format!(
            "@[noinline] partial def f{f} (t : T) (k : Nat) : T :=\n  match t with\n  | .nil n => .nil (n + k % 7)\n"
        ));
        for (c, fields) in ctors.iter().enumerate() {
            let xs = binders(fields, "x");
            let mut k = Known {
                trees: Vec::new(),
                numbers: vec![("k".into(), "Nat")],
            };
            for (x, t) in xs.iter().zip(fields) {
                match *t {
                    "T" => k.trees.push(x.clone()),
                    "Nat" => k.numbers.push((x.clone(), "Nat")),
                    _ => k.numbers.push((x.clone(), "scalar")),
                }
            }
            let mut body = String::new();
            // Values made on one path of several, or the same number on each, before the last.
            for y in 0..rng.below(3) {
                let on = number(rng, &k, "Nat");
                let (yes, no) = (make(rng, &k, None), make(rng, &k, None));
                let no = if rng.chance(1, 2) {
                    no
                } else {
                    rng.pick(&k.trees).clone()
                };
                match rng.below(3) {
                    0 => body.push_str(&format!(
                        "    let y{y} := if {on} % 2 == 0 then {yes} else {no}\n"
                    )),
                    1 => {
                        let of = rng.pick(&k.trees).clone();
                        let d = rng.below(ctors.len());
                        let zs = binders(&ctors[d], "z");
                        let mut inner = k.clone();
                        for (z, t) in zs.iter().zip(&ctors[d]) {
                            match *t {
                                "T" => inner.trees.push(z.clone()),
                                "Nat" => inner.numbers.push((z.clone(), "Nat")),
                                _ => inner.numbers.push((z.clone(), "scalar")),
                            }
                        }
                        let made = make(rng, &inner, None);
                        body.push_str(&format!(
                            "    let y{y} := match {of} with\n      | .c{d} {} => {made}\n      | _ => {no}\n",
                            zs.join(" ")
                        ));
                    }
                    _ => {
                        let n = number(rng, &k, "Nat");
                        body.push_str(&format!(
                            "    let m{y} := if {on} % 3 == 0 then {n} else k\n"
                        ));
                        k.numbers.push((format!("m{y}"), "Nat"));
                        continue;
                    }
                }
                k.trees.push(format!("y{y}"));
            }
            // `k` with what an alternative on `zs` of constructor `d` binds.
            let with = |k: &Known, d: usize, zs: &[String]| -> Known {
                let mut k = k.clone();
                for (z, t) in zs.iter().zip(&ctors[d]) {
                    match *t {
                        "T" => k.trees.push(z.clone()),
                        "Nat" => k.numbers.push((z.clone(), "Nat")),
                        _ => k.numbers.push((z.clone(), "scalar")),
                    }
                }
                k
            };
            let last = match rng.below(7) {
                // Several cells at hand, and paths that join between their patterns, as where a tree is
                // balanced.
                4..=6 => {
                    let (l, r) = (rng.pick(&k.trees).clone(), rng.pick(&k.trees).clone());
                    let mut arms = String::new();
                    for a in 0..2 + rng.below(2) {
                        let (d, e) = (rng.below(ctors.len()), rng.below(ctors.len()));
                        let (zs, ws) = (binders(&ctors[d], "z"), binders(&ctors[e], "w"));
                        let outer = with(&k, d, &zs);
                        let part = format!("(.c{e} {})", ws.join(" "));
                        let (left, right, known) = if rng.chance(1, 2) {
                            // (the first field of every constructor is a value of the type)
                            let deep = format!(".c{d} {part} {}", zs[1..].join(" "));
                            let mut inner = with(&k, e, &ws);
                            let rest = with(&k, d, &zs);
                            inner.trees.extend(
                                rest.trees
                                    .iter()
                                    .filter(|t| **t != zs[0] && t.starts_with('z'))
                                    .cloned(),
                            );
                            inner.numbers.extend(
                                rest.numbers
                                    .iter()
                                    .filter(|n| n.0.starts_with('z'))
                                    .cloned(),
                            );
                            (deep, "_".to_string(), inner)
                        } else {
                            let known = with(&outer, e, &ws);
                            (format!(".c{d} {}", zs.join(" ")), part, known)
                        };
                        let (left, right) = if a % 2 == 0 {
                            (left, right)
                        } else {
                            (right, left)
                        };
                        let made = make(rng, &known, Some(f));
                        arms.push_str(&format!("      | {left}, {right} => {made}\n"));
                    }
                    let made = make(rng, &k, Some(f));
                    format!("match {l}, {r} with\n{arms}      | _, _ => {made}")
                }
                0 => {
                    let on = number(rng, &k, "Nat");
                    let (yes, no) = (make(rng, &k, Some(f)), make(rng, &k, Some(f)));
                    format!("if {on} % 2 == 0 then {yes} else {no}")
                }
                // (in place of its caller: a loop)
                1 => format!("f{f} {} (k + 1)", k.trees[0]),
                _ => make(rng, &k, Some(f)),
            };
            src.push_str(&format!(
                "  | .c{c} {} =>\n{body}    {last}\n",
                xs.join(" ")
            ));
        }
    }
    // A value of a given depth, of every constructor by turns.
    src.push_str(
        "partial def make (d s : Nat) : T :=\n  if d == 0 then .nil s else\n  match s % 7 with\n",
    );
    for (c, fields) in ctors.iter().enumerate().take(6) {
        let args = fields.iter().enumerate().map(|(i, t)| match *t {
            "T" if i < 2 => format!("(make (d - 1) (s * 5 + {i} + d))"),
            "T" => "(.nil d)".into(),
            "Nat" => format!("(s + {i})"),
            t => format!("(s + {i}).to{t}"),
        });
        let args: Vec<String> = args.collect();
        src.push_str(&format!("  | {c} => .c{c} {}\n", args.join(" ")));
    }
    src.push_str(&format!(
        "  | _ => .c{} (make (d - 1) (s + 1)) (s * 3)\n",
        ctors.len() - 2
    ));
    let steps: Vec<String> = (0..functions).map(|f| format!("f{f}")).collect();
    format!(
        "{src}\
         @[noinline] def sum (s : String) : UInt64 := s.foldl (fun h c => h * 31 + c.toNat.toUInt64) 7\n\
         def main (args : List String) : IO Unit := do\n\
         \x20 for s in [0:6] do\n\
         \x20   let mut t := make 5 (s * 11 + args.length)\n\
         \x20   let kept := make 4 (s * 7 + args.length)\n\
         \x20   for i in [0:3] do\n\
         \x20     for f in [{}] do\n\
         \x20       t := f t (i + s)\n\
         \x20   let shared := [{}].map fun f => sum ((f kept s).text 7)\n\
         \x20   IO.println s!\"cells_{idx}: {{sum (t.text 9)}} {{shared}} {{sum (kept.text 7)}}\"\n",
        steps.join(", "),
        steps.join(", ")
    )
}

/// Family 19: natural numbers behind the types that bound them (`Fin`, `BitVec`, the `UInt`s, `Char`,
/// subtypes) at the edges of the small numbers, some past the bound by a false proof: compiled code
/// must compute with the number that is there, whatever its type says of it.
fn gen_bounds_of_types_case(rng: &mut Random, idx: usize) -> String {
    const BOUNDS: [&str; 8] = [
        "10",
        "256",
        "(2 ^ 31)",
        "(2 ^ 62)",
        "(2 ^ 63)",
        "(2 ^ 63 + 1)",
        "(2 ^ 64)",
        "(2 ^ 65)",
    ];
    const WIDTHS: [&str; 7] = ["1", "8", "32", "62", "63", "64", "65"];
    /// A type, what makes one of the number `x` (or of one like it), and what gives the number back.
    fn pick(rng: &mut Random) -> (String, String, &'static str) {
        let lie = rng.below(3) != 0;
        let c = *rng.pick(&BOUNDS);
        let make = |good: String| if lie { "⟨x, lie⟩".into() } else { good };
        match rng.below(6) {
            0 => (format!("Fin {c}"), make(format!("Fin.ofNat {c} x")), ".val"),
            1 => {
                let w = *rng.pick(&WIDTHS);
                let good = format!("BitVec.ofNat {w} x");
                let make = if lie {
                    "⟨⟨x, lie⟩⟩".into()
                } else {
                    good
                };
                (format!("BitVec {w}"), make, ".toNat")
            }
            2 => (
                format!("{{ n : Nat // n < {c} }}"),
                make(format!("⟨x % {c}, lie⟩")),
                ".val",
            ),
            3 => (
                format!("{{ n : Nat // n ≤ {c} ∧ n ≠ 0 }}"),
                make(format!("⟨x % {c} + 1, lie⟩")),
                ".val",
            ),
            4 => ("Char".into(), "⟨x.toUInt32, lie⟩".into(), ".toNat"),
            _ => {
                let t = *rng.pick(&["UInt8", "UInt16", "UInt32", "UInt64", "USize"]);
                (t.into(), format!("x.to{t}"), ".toNat")
            }
        }
    }
    fn term(rng: &mut Random, vars: &[String], depth: usize) -> String {
        if depth == 0 || rng.below(5) == 0 {
            return match rng.below(4) {
                0 => rng
                    .pick(&["1", "2", "3", "7", "1000", "(2 ^ 62)", "(2 ^ 64)"])
                    .to_string(),
                _ => rng.pick(vars).clone(),
            };
        }
        let (a, b) = (term(rng, vars, depth - 1), term(rng, vars, depth - 1));
        let op = *rng.pick(&["+", "-", "*", "/", "%", "+", "*", "&&&", "|||", "^^^"]);
        match rng.below(6) {
            0 => format!("({a} >>> {})", rng.pick(&["1", "10", "62", "63", "64"])),
            1 => format!("(if {a} < {b} then {a} else {b} + 1)"),
            _ => format!("({a} {op} {b})"),
        }
    }
    let mut src =
        String::from("set_option linter.unusedVariables false\naxiom lie {p : Prop} : p\n");
    let mut row = Vec::new();
    for f in 0..3 {
        let ((ta, ma, va), (tb, mb, vb)) = (pick(rng), pick(rng));
        let vars = [format!("a{va}"), format!("b{vb}"), "k".into()];
        let (once, bound) = (term(rng, &vars, 3), *rng.pick(&BOUNDS));
        let (next, acc) = (term(rng, &vars, 2), term(rng, &vars, 2));
        src.push_str(&format!(
            "@[noinline] def a{f} (x : Nat) : {ta} := {ma}\n\
             @[noinline] def b{f} (x : Nat) : {tb} := {mb}\n\
             @[noinline] def once{f} (a : {ta}) (b : {tb}) (k : Nat) : Nat := {once}\n\
             @[noinline] def loop{f} (n : Nat) (a : {ta}) (b : {tb}) (k : Nat) : Nat :=\n\
             \x20 match n with\n  | 0 => {}\n  | n + 1 => loop{f} n (a{f} {next}) b ({acc} % {bound})\n\n",
            term(rng, &vars, 1)
        ));
        row.push(format!("once{f} (a{f} x) (b{f} y) z"));
        row.push(format!("loop{f} 5 (a{f} x) (b{f} y) z"));
    }
    let edges = "0, 1, 9, 10, 255, 256, 2 ^ 31, 2 ^ 32, 2 ^ 62, 2 ^ 63 - 1, 2 ^ 63, 2 ^ 63 + 1, 2 ^ 64 - 1, \
                 2 ^ 64, 2 ^ 70, 2 ^ 130";
    format!(
        "{src}@[noinline] def edges (k : Nat) : Array Nat := #[{edges}].map (· + k)\n\
         def main (args : List String) : IO Unit := do\n\
         \x20 let xs := edges args.length\n\
         \x20 for i in [0:xs.size] do\n\
         \x20   let mut hs := #[0, 0, 0, 0, 0, 0]\n\
         \x20   for j in [0:xs.size] do\n\
         \x20     let (x, y, z) := (xs[i]!, xs[j]!, xs[(i * 5 + j * 3) % xs.size]!)\n\
         \x20     hs := (hs.zip #[{}]).map fun (h, v) => (h * 31 + v) % (2 ^ 61 - 1)\n\
         \x20   IO.println s!\"bounds_{idx}: {{i}} {{hs}}\"\n",
        row.join(", ")
    )
}

/// A parameter's type, an argument of it made of `k` and the position `#`, and what is shown of it.
const PARAMETERS: [(&str, &str, &str); 9] = [
    ("Nat", "(k * 3 + #)", "{x#}"),
    ("@& List Nat", "[k, #]", "{x#}"),
    (
        "List Nat",
        "(List.range (k % 5 + #))",
        "{x#.foldl (· + ·) 0}",
    ),
    ("Bool", "(k % 3 == # % 3)", "{x#}"),
    ("UInt64", "(k.toUInt64 * 0x100000001 + #)", "{x#}"),
    ("Float", "(k.toFloat / 2 + #)", "{x#}"),
    ("UInt8", "(k.toUInt8 * 50 + #)", "{x#}"),
    ("Type", "(Fin #)", ""),
    ("G", "@", "{x# [#] [7]}"),
];

/// Functions for a parameter that is one (`G`).
const KNOWN: [&str; 4] = ["owned", "borrowed", "(fun a b => a ++ b)", "List.append"];

/// `G`, and those of [`KNOWN`] that are the program's own.
const KNOWN_SOURCE: &str = "set_option linter.unusedVariables false\n\
    abbrev G := List Nat → List Nat → List Nat\n\
    @[noinline] def owned (a b : List Nat) : List Nat := (1 :: a).reverseAux b\n\
    @[noinline] def borrowed (a : @& List Nat) (b : List Nat) : List Nat := a.length :: b\n";

/// A function's parameters `x0`, `x1`, … after its first, `g : G`, and an argument for each.
struct Parameters {
    kinds: Vec<(&'static str, &'static str, &'static str)>,
    args: Vec<String>,
}

impl Parameters {
    fn new(rng: &mut Random, n: usize) -> Self {
        let kinds: Vec<_> = (0..n).map(|_| *rng.pick(&PARAMETERS)).collect();
        let arg = |(i, k): (usize, &(_, &str, _))| match k.1 {
            "@" => (*rng.pick(&KNOWN)).to_string(),
            a => a.replace('#', &i.to_string()),
        };
        let args = kinds.iter().enumerate().map(arg).collect();
        Parameters { kinds, args }
    }

    /// The function `name`, which shows all its arguments.
    fn function(&self, name: &str) -> String {
        let all = |of: &dyn Fn(usize) -> String| -> String {
            let each: Vec<String> = (0..self.kinds.len()).map(of).collect();
            each.join(" ")
        };
        format!(
            "@[noinline] def {name} (g : G) {} : String :=\n  s!\"{{g [7] [8]}} {}\"\n",
            all(&|i| format!("(x{i} : {})", self.kinds[i].0)),
            all(&|i| self.kinds[i].2.replace('#', &i.to_string())),
        )
    }

    /// The type of the function given its first `from` arguments.
    fn rest(&self, from: usize) -> String {
        let types = self.kinds[from..]
            .iter()
            .map(|k| k.0.trim_start_matches("@& "));
        types.chain(["String"]).collect::<Vec<_>>().join(" → ")
    }
}

/// Family 20: functions of 10 to 20 parameters, owned, borrowed, numbers of several sizes, erased or functions,
/// called by name, as a closure with none, some or all but one of them given, handed on by another function, by a
/// task and by a list. More than 16 arguments go to a closure as one array.
fn gen_many_parameters_case(rng: &mut Random, idx: usize) -> String {
    let mut src = String::from(KNOWN_SOURCE);
    let mut main = String::new();
    for f in 0..4 {
        let n = 10 + rng.below(11);
        let ps = Parameters::new(rng, n);
        // How many of them are given where the closure is made.
        let given = [0, 1, rng.below(n - 1), n - 1][f];
        let (rest, first, later) = (
            ps.rest(given),
            ps.args[..given].join(" "),
            ps.args[given..].join(" "),
        );
        src.push_str(&ps.function(&format!("f{f}")));
        src.push_str(&format!(
            "@[noinline] def calls{f} (k : Nat) (l : List ({rest})) : List String := l.map fun h => h {later}\n\
             @[noinline] def on{f} (g : G) (k : Nat) : List String :=\n  calls{f} k [f{f} g {first}, f{f} borrowed {first}]\n\
             @[noinline] def once{f} (h : {rest}) (k : Nat) : String := h {later}\n",
        ));
        let g = *rng.pick(&KNOWN);
        main.push_str(&format!(
            "    IO.println s!\"many_{idx} f{f} {{k}}: {{f{f} {g} {}}}\"\n    \
             IO.println s!\"  {{on{f} owned k}} {{on{f} {g} (k + 1)}}\"\n    \
             IO.println s!\"  {{once{f} (f{f} {g} {first}) k}} {{(Task.spawn fun _ => once{f} (f{f} owned {first}) k).get}}\"\n",
            ps.args.join(" ")
        ));
    }
    format!(
        "{src}def main (args : List String) : IO Unit := do\n  for j in [0:4] do\n    let k := j + args.length\n{main}"
    )
}

/// Family 21: a function of 15, 16, 17 or 33 parameters in all: 16 is the most that go to a closure's code one by
/// one. It is called by name, through a closure made with each number of its arguments, and given them one at a
/// time, by code that knows nothing of what it calls.
fn gen_arities_case(rng: &mut Random, idx: usize) -> String {
    let n = *rng.pick(&[15, 16, 17, 33]);
    let ps = Parameters::new(rng, n - 1);
    let g = *rng.pick(&KNOWN);
    let mut src = format!(
        "{KNOWN_SOURCE}{}@[noinline] def hold {{α : Type _}} (h : α) : α := h\n",
        ps.function("f")
    );
    let mut main = format!(
        "    let all := f {g} {}\n    IO.println s!\"arity_{idx} of {n}, {{k}}: {{all}}\"\n",
        ps.args.join(" ")
    );
    for given in 0..n - 1 {
        src.push_str(&format!(
            "@[noinline] def rest{given} (h : {}) (k : Nat) : String := h {}\n",
            ps.rest(given),
            ps.args[given..].join(" ")
        ));
        main.push_str(&format!(
            "    IO.println s!\"  {} given: {{rest{given} (f {g} {}) k == all}}\"\n",
            given + 1,
            ps.args[..given].join(" ")
        ));
    }
    let one_by_one = (ps.args.iter()).fold(format!("hold (hold f {g})"), |h, a| {
        format!("hold ({h} {a})")
    });
    main.push_str(&format!(
        "    IO.println s!\"  one by one: {{{one_by_one} == all}}\"\n"
    ));
    format!(
        "{src}def main (args : List String) : IO Unit := do\n  for j in [0:3] do\n    let k := j + args.length\n{main}"
    )
}

/// Family 22: a function whose last instruction applies a closure it was given, of 2 to 8 parameters and holding from
/// one to all but one of them: to what it lacks, to less, which gives another closure, and to one more, which goes to
/// the function that the code gives. The closure ends with the call, or is used again after it.
fn gen_last_applications_case(rng: &mut Random, idx: usize) -> String {
    let mut src = format!("{KNOWN_SOURCE}@[noinline] def hold {{α : Type _}} (h : α) : α := h\n");
    let mut main = String::new();
    for f in 0..2 {
        let n = 2 + rng.below(7);
        let ps = Parameters::new(rng, n - 1);
        let g = *rng.pick(&KNOWN);
        src.push_str(&ps.function(&format!("f{f}")));
        let names: Vec<String> = (0..n - 1).map(|i| format!("x{i}")).collect();
        let binders: Vec<String> = (ps.kinds.iter().zip(&names))
            .map(|(k, x)| format!("({x} : {})", k.0))
            .collect();
        src.push_str(&format!(
            "@[noinline] def to{f} (g : G) {} : Nat → String :=\n  let s := f{f} g {}\n  hold fun y => s ++ toString y\n",
            binders.join(" "),
            names.join(" ")
        ));
        main.push_str(&format!(
            "    let all := f{f} {g} {}\n    IO.println s!\"last_{idx} of {n}, {{k}}: {{all}}\"\n",
            ps.args.join(" ")
        ));
        for given in 0..n - 1 {
            let (first, later) = (ps.args[..given].join(" "), ps.args[given..].join(" "));
            let less = ps.args[given..n - 2].join(" ");
            let last = ps.rest(n - 2);
            src.push_str(&format!(
                "@[noinline] def last{f}_{given} (h : {0}) (k : Nat) : String := h {later}\n\
                 @[noinline] def less{f}_{given} (h : {0}) (k : Nat) : {last} := h {less}\n\
                 @[noinline] def more{f}_{given} (h : {1}Nat → String) (k : Nat) : String := h {later} k\n",
                ps.rest(given),
                ps.rest(given).trim_end_matches("String"),
            ));
            main.push_str(&format!(
                "    let h := hold (f{f} {g} {first})\n    \
                 let t := hold (to{f} {g} {first})\n    \
                 IO.println s!\"  {0} held: {{last{f}_{given} (f{f} {g} {first}) k == all}} {{last{f}_{given} h k == last{f}_{given} h k}}\"\n    \
                 IO.println s!\"  less: {{less{f}_{given} (f{f} {g} {first}) k {1} == all}} {{less{f}_{given} h k {1} == last{f}_{given} h k}}\"\n    \
                 IO.println s!\"  more: {{more{f}_{given} (to{f} {g} {first}) k}} {{more{f}_{given} t k == more{f}_{given} t k}}\"\n",
                given + 1,
                ps.args[n - 2]
            ));
        }
    }
    format!(
        "{src}def main (args : List String) : IO Unit := do\n  for j in [0:3] do\n    let k := j + args.length\n{main}"
    )
}

/// The type of a part of the state in family 23.
#[derive(Clone, PartialEq)]
enum Part {
    Nat,
    Word,
    Pair(Box<Part>, Box<Part>),
    Rec,
    Opt(Box<Part>),
    List,
    Tree,
}

const CELLS: &str = r#"set_option linter.unusedVariables false
inductive Tree where
  | leaf (n : Nat)
  | one (n : UInt64) (a : Tree)
  | two (a b : Tree)
  deriving Inhabited
structure Rec where
  a : Nat
  w : UInt64
  t : Tree
  p : Nat × Nat
  deriving Inhabited
def Tree.look : Nat → Tree → String
  | 0, _ => "."
  | _ + 1, .leaf n => s!"{n}"
  | d + 1, .one n a => s!"{n}<{a.look d}>"
  | d + 1, .two a b => s!"[{a.look d} {b.look d}]"
@[noinline] def kept {α : Type} (a : α) : α := a
"#;

impl Part {
    fn random(rng: &mut Random, depth: usize) -> Part {
        match rng.below(if depth == 0 { 3 } else { 9 }) {
            0 => Part::Nat,
            1 => Part::Word,
            2 => Part::List,
            3 => Part::Tree,
            4 | 5 => Part::Rec,
            6 => Part::Opt(Box::new(Part::random(rng, depth - 1))),
            _ => {
                let (a, b) = (Part::random(rng, depth - 1), Part::random(rng, depth - 1));
                Part::Pair(Box::new(a), Box::new(b))
            }
        }
    }

    fn lean(&self) -> String {
        match self {
            Part::Nat => "Nat".into(),
            Part::Word => "UInt64".into(),
            Part::Pair(a, b) => format!("({} × {})", a.lean(), b.lean()),
            Part::Rec => "Rec".into(),
            Part::Opt(a) => format!("(Option {})", a.lean()),
            Part::List => "(List Nat)".into(),
            Part::Tree => "Tree".into(),
        }
    }

    /// A `String` of what `x` holds, not all of it where that may be large.
    fn show(&self, x: &str) -> String {
        match self {
            Part::Nat | Part::Word => format!("toString {x}"),
            Part::Pair(a, b) => {
                let (a, b) = (a.show(&format!("{x}.1")), b.show(&format!("{x}.2")));
                format!("(\"(\" ++ {a} ++ \",\" ++ {b} ++ \")\")")
            }
            Part::Rec => format!(
                "(toString {x}.a ++ \";\" ++ toString {x}.w ++ \";\" ++ {x}.t.look 4 ++ toString {x}.p)"
            ),
            Part::Opt(a) => format!(
                "(match {x} with | none => \"-\" | some v => \"+\" ++ {})",
                a.show("v")
            ),
            Part::List => format!("(toString {x}.length ++ toString ({x}.take 6))"),
            Part::Tree => format!("{x}.look 6"),
        }
    }

    /// `x`, which is of this type, and what can be read out of it, for `env`.
    fn known(&self, x: &str, env: &mut Vec<(String, Part)>) {
        env.push((x.to_string(), self.clone()));
        match self {
            Part::Pair(a, b) => {
                a.known(&format!("{x}.1"), env);
                b.known(&format!("{x}.2"), env);
            }
            Part::Rec => {
                let both = Part::Pair(Box::new(Part::Nat), Box::new(Part::Nat));
                for (f, t) in [
                    ("a", Part::Nat),
                    ("w", Part::Word),
                    ("t", Part::Tree),
                    ("p", both),
                ] {
                    t.known(&format!("{x}.{f}"), env);
                }
            }
            _ => {}
        }
    }

    /// A value of this type, of what `env` has.
    fn value(&self, rng: &mut Random, env: &[(String, Part)], depth: usize) -> String {
        let have: Vec<&String> = env.iter().filter(|e| e.1 == *self).map(|e| &e.0).collect();
        if !have.is_empty() && (depth == 0 || rng.below(5) < 2) {
            return (*rng.pick(&have)).clone();
        }
        let less = depth.saturating_sub(1);
        if depth > 1 && rng.below(9) == 0 {
            let (c, a) = (condition(rng, env), self.value(rng, env, less));
            return format!("(if {c} then {a} else {})", self.value(rng, env, less));
        }
        if depth > 0 && rng.below(20) == 0 {
            return format!("(kept {})", self.value(rng, env, less));
        }
        let mut part = |t: &Part| t.value(rng, env, less);
        match self {
            Part::Nat => match part_number(depth) {
                0 => "3".into(),
                _ => {
                    let (a, b) = (part(&Part::Nat), part(&Part::Nat));
                    format!("(({a} + {b} * 3 + 1) % 1000003)")
                }
            },
            Part::Word if depth == 0 => "5".into(),
            Part::Word => format!(
                "({} * 7 + {}.toUInt64)",
                part(&Part::Word),
                part(&Part::Nat)
            ),
            Part::Pair(a, b) => format!("({}, {})", part(a), part(b)),
            Part::Rec => {
                let both = Part::Pair(Box::new(Part::Nat), Box::new(Part::Nat));
                let all = [
                    ("a", part(&Part::Nat)),
                    ("w", part(&Part::Word)),
                    ("t", part(&Part::Tree)),
                    ("p", part(&both)),
                ];
                if have.is_empty() || rng.chance(1, 2) {
                    let all = all.map(|(f, v)| format!("{f} := {v}"));
                    return format!("({{ {} }} : Rec)", all.join(", "));
                }
                let new: Vec<String> = (all.iter().filter(|_| rng.chance(1, 2)))
                    .map(|(f, v)| format!("{f} := {v}"))
                    .collect();
                match new.is_empty() {
                    true => (*rng.pick(&have)).clone(),
                    false => format!("{{ {} with {} }}", rng.pick(&have), new.join(", ")),
                }
            }
            Part::Opt(a) => {
                let v = part(a);
                match rng.below(4) {
                    0 => format!("(none : {})", self.lean()),
                    _ => format!("(some {v})"),
                }
            }
            Part::List => match part_number(depth) {
                0 => "([] : List Nat)".into(),
                _ => format!("({} :: {})", part(&Part::Nat), part(&Part::List)),
            },
            Part::Tree => {
                let (n, w) = (part(&Part::Nat), part(&Part::Word));
                match (depth, rng.below(4)) {
                    (0, _) | (_, 0) => format!("(Tree.leaf {n})"),
                    (_, 1) => format!("(Tree.one {w} {})", self.value(rng, env, less)),
                    _ => {
                        let a = self.value(rng, env, less);
                        format!("(Tree.two {a} {})", self.value(rng, env, less))
                    }
                }
            }
        }
    }
}

/// Whether a value may still be made of others.
fn part_number(depth: usize) -> usize {
    depth.min(1)
}

fn condition(rng: &mut Random, env: &[(String, Part)]) -> String {
    let (a, b) = (Part::Nat.value(rng, env, 1), Part::Nat.value(rng, env, 0));
    match rng.below(3) {
        0 => format!("{a} < {b}"),
        1 => format!("n % {} == 0", 2 + rng.below(4)),
        _ => format!("{a} % {} == {}", 2 + rng.below(3), rng.below(2)),
    }
}

/// Family 23: loops whose state is cells in cells (spec 048 FR7): pairs, structures with numbers in them,
/// options, lists and trees, taken apart, mixed, held twice, handed on whole, given to another function, and
/// left and entered again on some ways. The states a loop was given are looked at again at the end.
fn gen_state_in_cells_case(rng: &mut Random, idx: usize) -> String {
    /// One round of the loop `me`, whose state is of the types `state`.
    fn round(
        rng: &mut Random,
        me: &str,
        state: &[Part],
        env: &mut Vec<(String, Part)>,
        depth: usize,
        fresh: &mut usize,
        pad: &str,
    ) -> String {
        let deeper = format!("{pad}  ");
        let mut new = || {
            *fresh += 1;
            format!("v{fresh}")
        };
        let kind = if depth == 0 { 9 } else { rng.below(10) };
        match kind {
            0..2 => {
                let t = rng.pick(state).clone();
                let (v, x) = (t.value(rng, env, 2), new());
                t.known(&x, env);
                let rest = round(rng, me, state, env, depth - 1, fresh, pad);
                // (with its type: `some 5` alone would be of `Nat`)
                format!("{pad}let {x} : {} := {v}\n{rest}", t.lean())
            }
            2..5 => {
                let c = condition(rng, env);
                let mut other = env.clone();
                let a = round(rng, me, state, env, depth - 1, fresh, &deeper);
                let b = round(rng, me, state, &mut other, depth - 1, fresh, &deeper);
                format!("{pad}if {c} then\n{a}{pad}else\n{b}")
            }
            5..8 => {
                let apart = |t: &Part| matches!(t, Part::Opt(_) | Part::List | Part::Tree);
                let have: Vec<_> = env.iter().filter(|e| apart(&e.1)).cloned().collect();
                if have.is_empty() {
                    return round(rng, me, state, env, depth - 1, fresh, pad);
                }
                let (x, t) = rng.pick(&have).clone();
                let (a, b) = (new(), new());
                let ways: Vec<(String, Vec<(String, Part)>)> = match t {
                    Part::Opt(t) => vec![
                        ("none".into(), vec![]),
                        (format!("some {a}"), vec![(a, *t)]),
                    ],
                    Part::List => {
                        let of = vec![(a.clone(), Part::Nat), (b.clone(), Part::List)];
                        vec![("[]".into(), vec![]), (format!("{a} :: {b}"), of)]
                    }
                    _ => vec![
                        (format!(".leaf {a}"), vec![(a.clone(), Part::Nat)]),
                        (
                            format!(".one {a} {b}"),
                            vec![(a.clone(), Part::Word), (b.clone(), Part::Tree)],
                        ),
                        (
                            format!(".two {a} {b}"),
                            vec![(a, Part::Tree), (b, Part::Tree)],
                        ),
                    ],
                };
                let mut text = format!("{pad}match {x} with\n");
                for (way, of) in ways {
                    let mut env = env.clone();
                    of.iter().for_each(|(x, t)| t.known(x, &mut env));
                    let rest = round(rng, me, state, &mut env, depth - 1, fresh, &deeper);
                    text += &format!("{pad}| {way} =>\n{rest}");
                }
                text
            }
            _ => {
                let next: Vec<String> = state.iter().map(|t| t.value(rng, env, 2)).collect();
                match rng.below(14) {
                    0 => format!("{pad}({})\n", next.join(", ")),
                    1 => {
                        let (all, first) = (next.join(" "), &next[0]);
                        let rest = match state.len() {
                            1 => first.clone(),
                            _ => format!("({first}, r.2)"),
                        };
                        format!("{pad}let r := {me} (n - 1) {all}\n{pad}{rest}\n")
                    }
                    _ => format!("{pad}{me} (n - 1) {}\n", next.join(" ")),
                }
            }
        }
    }
    let mut src = String::from(CELLS);
    let mut main = String::new();
    for f in 0..3 {
        let mut state: Vec<Part> = (0..rng.below(2)).map(|_| Part::random(rng, 1)).collect();
        let (a, b) = (Part::random(rng, 2), Part::random(rng, 1));
        state.insert(0, Part::Pair(Box::new(a), Box::new(b)));
        let all = |sep: &str, of: &dyn Fn(usize, &Part) -> String| {
            let parts: Vec<String> = state.iter().enumerate().map(|(k, t)| of(k, t)).collect();
            parts.join(sep)
        };
        let result = all(" × ", &|_, t| t.lean());
        let mut env = vec![("n".to_string(), Part::Nat)];
        for (k, t) in state.iter().enumerate() {
            t.known(&format!("s{k}"), &mut env);
        }
        let depth = 1 + rng.below(5);
        src += &format!(
            "@[noinline] partial def go{f} (n : Nat) {} : {result} :=\n  if n == 0 then ({}) else\n{}\n",
            all(" ", &|k, t| format!("(s{k} : {})", t.lean())),
            all(", ", &|k, _| format!("s{k}")),
            round(
                rng,
                &format!("go{f}"),
                &state,
                &mut env,
                depth,
                &mut 0,
                "    "
            ),
        );
        for (k, t) in state.iter().enumerate() {
            let one = [("n".to_string(), Part::Nat)];
            let made = t.value(rng, &one, 3);
            src += &format!(
                "@[noinline] def mk{f}_{k} (n : Nat) : {} := {made}\n",
                t.lean()
            );
        }
        // (`x`, of the loop's result type, shown)
        let whole = |x: &str| match state.len() {
            1 => state[0].show(x),
            _ => format!(
                "{} ++ \" \" ++ {}",
                state[0].show(&format!("{x}.1")),
                state[1].show(&format!("{x}.2"))
            ),
        };
        let again = match state.len() {
            1 => "r".to_string(),
            _ => "r.1 r.2".into(),
        };
        main += &format!(
            "  for n in [0, 1, 2, 3, 9, 26] do\n    {}\n    let r := go{f} n {}\n    \
             IO.println (s!\"cells_{idx} go{f} {{n}}: \" ++ {})\n    \
             let r := go{f} (n + 1) {again}\n    IO.println (\"  again: \" ++ {})\n    \
             IO.println (\"  given: \" ++ {})\n",
            all("; ", &|k, _| format!(
                "let a{k} := mk{f}_{k} (n + args.length)"
            )),
            all(" ", &|k, _| format!("a{k}")),
            whole("r"),
            whole("r"),
            all(" ++ \" \" ++ ", &|k, t| t.show(&format!("a{k}"))),
        );
    }
    format!("{src}def main (args : List String) : IO Unit := do\n{main}")
}

/// Family 24: natural numbers compared, and what is done with them where the comparison holds and where it doesn't: sums
/// that have just room, or not, a number that a join point gets from several sides, numbers kept and counted on both, loops
/// from one to the other. They lie around the largest small number, 2^63 - 1, and around 2^64.
fn gen_compared_numbers_case(rng: &mut Random, idx: usize) -> String {
    const STEPS: [&str; 7] = ["1", "2", "3", "4", "100", "(2 ^ 62)", "(2 ^ 63 - 1)"];
    fn compare(rng: &mut Random, vars: &[String]) -> String {
        let side = |rng: &mut Random| match rng.below(4) {
            0 => format!("{} + {}", rng.pick(vars), rng.pick(&STEPS)),
            1 if rng.chance(1, 3) => rng
                .pick(&["0", "7", "(2 ^ 63 - 1)", "(2 ^ 64)"])
                .to_string(),
            _ => rng.pick(vars).clone(),
        };
        let (a, b) = (side(rng), side(rng));
        format!("{a} {} {b}", rng.pick(&["<", "<", "≤", "=", ">", "≥", "≠"]))
    }
    /// A number made of `vars`.
    fn number(rng: &mut Random, vars: &[String]) -> String {
        let (a, b) = (rng.pick(vars).clone(), rng.pick(vars).clone());
        match rng.below(9) {
            4 => format!("({a} - {})", rng.pick(&STEPS)),
            5 => format!("({a} {} {b})", rng.pick(&["+", "-", "*", "/", "%"])),
            6 => format!("(xs.getD {a} {b})"),
            7 => format!("({a} * {})", rng.pick(&["2", "3", "1000"])),
            8 => a,
            _ => format!("({a} + {})", rng.pick(&STEPS)),
        }
    }
    /// A list made of `vars`, by comparisons.
    fn list(rng: &mut Random, vars: &mut Vec<String>, depth: usize) -> String {
        if depth == 0 || rng.chance(1, 6) {
            let items: Vec<String> = (0..1 + rng.below(4)).map(|_| number(rng, vars)).collect();
            return format!("[{}]", items.join(", "));
        }
        let known = vars.len();
        let is = compare(rng, vars);
        let v = format!("v{known}");
        let s = match rng.below(4) {
            // a join point's number, from two or three sides
            0 | 1 => {
                let (yes, mut no) = (number(rng, vars), number(rng, vars));
                if rng.chance(1, 2) {
                    let (is, yes) = (compare(rng, vars), number(rng, vars));
                    no = format!("if {is} then {yes} else {no}");
                }
                vars.push(v.clone());
                let rest = list(rng, vars, depth - 1);
                format!("let {v} := if {is} then {yes} else {no}\n  {rest}")
            }
            2 => {
                let n = number(rng, vars);
                vars.push(v.clone());
                let rest = list(rng, vars, depth - 1);
                format!("let {v} := {n}\n  {rest}")
            }
            _ => {
                let yes = list(rng, vars, depth - 1);
                vars.truncate(known);
                let no = list(rng, vars, depth - 1);
                format!("(if {is} then\n  {yes}\n  else\n  {no})")
            }
        };
        vars.truncate(known);
        s
    }
    let mut src = String::new();
    let mut row = Vec::new();
    for f in 0..3 {
        let mut vars = ["x", "y", "z"].map(String::from).to_vec();
        let once = list(rng, &mut vars, 4);
        let vars = ["i", "n", "z"].map(String::from);
        let (is, step) = (compare(rng, &vars[..2]), number(rng, &vars[..2]));
        let (sum, last) = (number(rng, &vars), number(rng, &vars));
        src.push_str(&format!(
            "@[noinline] def once{f} (xs : Array Nat) (x y z : Nat) : List Nat :=\n  {once}\n\
             @[noinline] def loop{f} (xs : Array Nat) (n i z : Nat) : Nat → Nat\n  | 0 => {last}\n\
             \x20 | fuel + 1 => if {is} then loop{f} xs n {step} (z + {sum}) fuel else {last}\n\n"
        ));
        row.push(format!("once{f} xs x y z"));
        row.push(format!("[loop{f} xs y x z 6]"));
    }
    let edges = "0, 1, 3, 7, 2 ^ 62, 2 ^ 63 - 3, 2 ^ 63 - 2, 2 ^ 63 - 1, 2 ^ 63, 2 ^ 63 + 1, 2 ^ 64 - 1, 2 ^ 64, 2 ^ 64 + 2, \
                 2 ^ 130, 5000000001, 5000000004";
    format!(
        "set_option linter.unusedVariables false\n\
         {src}@[noinline] def edges (k : Nat) : Array Nat := #[{edges}].map fun x => if k = 0 then x else x + k\n\
         def main (args : List String) : IO Unit := do\n\
         \x20 let ns := edges args.length\n\
         \x20 for i in [0:ns.size] do\n\
         \x20   let mut h : UInt64 := 7\n\
         \x20   for j in [0:ns.size] do\n\
         \x20     let (x, y, z, xs) := (ns[i]!, ns[j]!, ns[(i * 5 + j * 3) % ns.size]!, #[4, ns[(i + j) % 4]!, 2 ^ 63 - 1, ns[j]!])\n\
         \x20     let row := [{}]\n\
         \x20     h := mixHash h (hash (toString row))\n\
         \x20     if j = (i * 7 + {idx}) % ns.size then IO.println s!\"compared_{idx}: {{x}} {{y}} {{z}} {{row}}\"\n\
         \x20   IO.println s!\"compared_{idx}: {{i}} {{h}}\"\n",
        row.join(", ")
    )
}

/// Family 25: arrays that are changed again and again, read before each change, with somebody else holding the array at some point (a copy
/// that is kept, one in a pair or in a closure, an argument), so that a change behind that may not be made in place (spec 015 FR116): straight
/// on, on both sides of a comparison and in loops that one or two ways lead into. Of objects, bytes and floating-point numbers, at indices
/// in the array and past its end, numbers and words. In arrays of arrays a row is changed and written back (spec 015 FR126), and somebody may hold a row, too. Now and then
/// the array is asked behind a change how long it was before (spec 015 FR127).
fn gen_changed_arrays_case(rng: &mut Random, idx: usize) -> String {
    struct Kind {
        ty: &'static str,
        /// The functions that make an element of a number and a number of an element, and an element.
        of: &'static str,
        to: &'static str,
        zero: &'static str,
    }
    const KINDS: [Kind; 8] = [
        Kind {
            ty: "Array Nat",
            of: "id",
            to: "id",
            zero: "0",
        },
        Kind {
            ty: "Array String",
            of: "text",
            to: "len",
            zero: "\"\"",
        },
        Kind {
            ty: "Array UInt64",
            of: "Nat.toUInt64",
            to: "UInt64.toNat",
            zero: "0",
        },
        Kind {
            ty: "Array (List Nat)",
            of: "pair",
            to: "List.sum",
            zero: "[]",
        },
        Kind {
            ty: "Array (Array Nat)",
            of: "row",
            to: "Array.sum",
            zero: "#[]",
        },
        Kind {
            ty: "Array (Array String)",
            of: "words",
            to: "letters",
            zero: "#[]",
        },
        Kind {
            ty: "ByteArray",
            of: "Nat.toUInt8",
            to: "UInt8.toNat",
            zero: "0",
        },
        Kind {
            ty: "FloatArray",
            of: "Nat.toFloat",
            to: "floor",
            zero: "0.0",
        },
    ];
    fn index(rng: &mut Random) -> String {
        let at = rng.below(7);
        match rng.below(4) {
            0 => format!("(k + {at})"),
            1 => "k".into(),
            2 => format!("((k * 5 + {at}) % 6)"),
            _ => at.to_string(),
        }
    }
    /// One change of `a`.
    fn change(rng: &mut Random, kind: &Kind) -> String {
        let of = kind.of;
        let (i, j, n) = (index(rng), index(rng), rng.below(1000));
        let get = |i: &str| match kind.ty {
            "ByteArray" | "FloatArray" => format!("(a.get! {i})"),
            _ => format!("(a.getD {i} {})", kind.zero),
        };
        let v = format!("({of} (({} {} + {n}) % 1009))", kind.to, get(&j));
        let scalars = matches!(kind.ty, "ByteArray" | "FloatArray");
        if let Some(cell) = kind.ty.strip_prefix("Array (Array ") {
            // (the row at that index, changed and written back; now and then into another slot, or with the array read meanwhile)
            let cell = match cell {
                "Nat)" => format!("({n} + k)"),
                _ => format!("(text ({n} + k))"),
            };
            let of_row = |rng: &mut Random, r: String| match rng.below(5) {
                0 => format!("({r}.push {cell})"),
                1 => format!("({r}.setAt {} {cell})", rng.below(4)),
                2 => format!("(turned {r} {})", rng.below(4)),
                3 => format!("({r}.pop.push {cell})"),
                _ => format!("({r}.set! (k % 3) {cell})"),
            };
            let row = if rng.chance(1, 3) {
                format!("a[{i}]!")
            } else {
                get(&i)
            };
            let new = of_row(rng, row);
            match rng.below(9) {
                0..=2 => return format!("a.set! {i} {new}"),
                3 => return format!("a.setAt {i} {new}"),
                4 => {
                    let again = of_row(rng, new);
                    return format!("a.set! {i} {again}");
                }
                5 => {
                    let to = index(rng);
                    return format!("a.set! {to} {new}");
                }
                6 => {
                    let other = get(&index(rng));
                    return format!("a.set! {i} (if look a == 1 then {new} else {other})");
                }
                _ => {}
            }
        }
        match rng.below(8) {
            0 => format!("a.push {v}"),
            1 if !scalars => format!("a.swapIfInBounds {i} {j}"),
            2 if !scalars => "a.pop".into(),
            3 => format!("a.setAt {i} {v}"),
            4 => format!("a.usetAt {i} {v}"),
            5 if !scalars => format!("a.modify {i} fun e => {of} (({} e + {n}) % 1009)", kind.to),
            _ => format!("a.set! {i} {v}"),
        }
    }
    /// `a` changed `n` times, what holds it besides noted in `held`: lines that end with both, `(a, held)`.
    fn body(rng: &mut Random, kind: &Kind, n: usize, depth: usize) -> String {
        let mut s = String::new();
        for _ in 0..n {
            match rng.below(9) {
                0 => s.push_str("  let held := held ++ [a]\n"),
                1 => s.push_str("  let (a, b) := both a\n  let held := held ++ [b]\n"),
                2 => s.push_str("  let held := held ++ [keep a k ()]\n"),
                3 => s.push_str("  let k := k + look a\n"),
                5 if kind.zero == "#[]" => s.push_str(&format!(
                    "  let held := held ++ [#[a.getD {} #[]]]\n",
                    index(rng)
                )),
                4 if depth > 0 => {
                    let (yes, no) = (body(rng, kind, 3, depth - 1), body(rng, kind, 2, depth - 1));
                    let (yes, no) = (yes.replace('\n', "\n  "), no.replace('\n', "\n  "));
                    let m = 2 + rng.below(3);
                    s.push_str(&format!(
                        "  let (a, held) := if k % {m} == 0 then\n  {yes}\n  else\n  {no}\n"
                    ));
                }
                _ => {
                    let new = change(rng, kind);
                    s.push_str(&match rng.below(8) {
                        0 => format!("  let b := {new}\n  let k := k + a.size\n  let a := b\n"),
                        1 => format!(
                            "  let b := {new}\n  let k := if look b == 1 then k + a.size else k + 1\n  let a := b\n"
                        ),
                        2 => format!(
                            "  let b := {new}\n  let held := held ++ [(both b).2]\n  let k := k + a.size * 2 + b.size\n  let a := b\n"
                        ),
                        _ => format!("  let a := {new}\n"),
                    });
                }
            }
        }
        s + "  (a, held)"
    }
    let mut src = String::from(
        "set_option linter.unusedVariables false\n\
         @[noinline] def text (n : Nat) : String := \"\".pushn 'x' (n % 40)\n\
         @[noinline] def len (s : String) : Nat := s.length\n\
         @[noinline] def pair (n : Nat) : List Nat := [n % 7, n / 7]\n\
         @[noinline] def row (n : Nat) : Array Nat := (Array.range (n % 4)).push (n / 4)\n\
         @[noinline] def words (n : Nat) : Array String := (Array.range (n % 4)).map fun i => text (n / 4 + i)\n\
         @[noinline] def letters (r : Array String) : Nat := r.foldl (fun n s => n * 3 + s.length) r.size\n\
         @[noinline] def turned {A : Type} (r : Array A) (k : Nat) : Array A :=\n\
         \x20 if k == 0 then r else if k == 1 then r.reverse else if k == 2 then r ++ r.extract 0 1 else r.pop\n\
         @[noinline] def floor (x : Float) : Nat := x.toUInt64.toNat\n\
         @[noinline] def both {A : Type} (a : A) : A × A := (a, a)\n\
         @[noinline] def keep {A : Type} (a : A) (_ : Nat) : Unit → A := fun _ => a\n\n",
    );
    for (ty, params, of) in [
        ("Array", " {A : Type}", "A"),
        ("ByteArray", "", "UInt8"),
        ("FloatArray", "", "Float"),
    ] {
        let all = if ty == "Array" { "Array A" } else { ty };
        src.push_str(&format!(
            "@[inline] def {ty}.setAt{params} (a : {all}) (i : Nat) (v : {of}) : {all} :=\n\
             \x20 if h : i < a.size then a.set i v h else a\n\
             @[inline] def {ty}.usetAt{params} (a : {all}) (i : Nat) (v : {of}) : {all} :=\n\
             \x20 if h : i.toUSize.toNat < a.size then a.uset i.toUSize v h else a\n"
        ));
    }
    let mut main = String::new();
    for f in 0..3 {
        let kind = rng.pick(&KINDS);
        let (ty, of, to) = (kind.ty, kind.of, kind.to);
        let once = body(rng, kind, 9, 2);
        let turn = body(rng, kind, 4, 1);
        let turn = turn.strip_suffix("(a, held)").expect("its last line");
        let turn = format!("{turn}turns{f} fuel (k + 1) a held");
        let (first, second) = (change(rng, kind), change(rng, kind));
        src.push_str(&format!(
            "abbrev A{f} := {ty}\n\
             @[noinline] def look{f} (a : A{f}) : Nat := a.size % 3\n\
             @[noinline] def once{f} (k : Nat) (a : A{f}) (held : List A{f}) : A{f} × List A{f} :=\n{once}\n\
             @[noinline] def turns{f} : Nat → Nat → A{f} → List A{f} → A{f} × List A{f}\n  | 0, _, a, held => (a, held)\n\
             \x20 | fuel + 1, k, a, held =>\n{turn}\n\
             @[noinline] def ways{f} (k : Nat) (mine : A{f}) (yours : A{f}) : A{f} × List A{f} :=\n\
             \x20 let a := if k % 2 == 0 then mine else yours\n  let a := {first}\n  let a := if k % 3 == 0 then a else yours\n\
             \x20 let a := {second}\n  turns{f} (k % 4) k a [yours]\n\
             @[noinline] def show{f} (r : A{f} × List A{f}) : List (List Nat) :=\n\
             \x20 (r.1 :: r.2).map fun a => a.toList.map {to}\n\n",
        ).replace("look ", &format!("look{f} ")));
        let make = match ty {
            "ByteArray" => {
                format!("((List.range n).foldl (fun a i => a.push ({of} (i * 3))) ByteArray.empty)")
            }
            "FloatArray" => format!(
                "((List.range n).foldl (fun a i => a.push ({of} (i * 3))) FloatArray.empty)"
            ),
            _ => format!("((Array.range n).map fun i => {of} (i * 3))"),
        };
        main.push_str(&format!(
            "  for n in [0, 1, 5, 9] do\n    for k in [0:7] do\n      let made (n : Nat) : A{f} := {make}\n\
             \x20     let shared := made n\n\
             \x20     let rows := [show{f} (once{f} k (made n) []), show{f} (once{f} k shared [shared]), show{f} (turns{f} 5 k (made n) []),\n\
             \x20       show{f} (turns{f} 3 k shared []), show{f} (ways{f} k (made n) shared), show{f} (shared, [])]\n\
             \x20     if k == {} then IO.println s!\"arrays_{idx}_{f}: {{n}} {{rows}}\"\n\
             \x20     IO.println s!\"arrays_{idx}_{f}: {{n}} {{k}} {{hash (toString rows)}}\"\n",
            rng.below(7)
        ));
    }
    format!("{src}def main : IO Unit := do\n{main}")
}

/// The families, by number.
const FAMILIES: [fn(&mut Random, usize) -> String; 26] = [
    gen_nat_facts_case,
    gen_int_uint_float_case,
    gen_array_flat_string_case,
    gen_rc_reuse_chain_case,
    gen_closures_mv_case,
    gen_nested_flat_case,
    gen_inlined_loop_case,
    gen_partly_read_state_case,
    gen_flag_typed_state_case,
    gen_guarded_call_case,
    gen_parameter_shuffle_case,
    gen_borrowed_circle_case,
    gen_foreign_value_case,
    gen_flag_result_case,
    gen_wide_type_case,
    gen_type_or_data_case,
    gen_threads_case,
    gen_few_variables_case,
    gen_freed_cells_case,
    gen_bounds_of_types_case,
    gen_many_parameters_case,
    gen_arities_case,
    gen_last_applications_case,
    gen_state_in_cells_case,
    gen_compared_numbers_case,
    gen_changed_arrays_case,
];

/// How many families there are: [`FAMILIES`], and the last one, the calls of every C function that slean knows
/// ([`crate::c_calls`]), whose programs aren't random: a run goes through them one by one.
const ALL_FAMILIES: usize = FAMILIES.len() + 1;

/// Program `idx` of a run: of the family `only`, else of each by turns; its shape from `rng`.
fn generate(rng: &mut Random, idx: usize, only: Option<usize>) -> String {
    let (family, nth) = match only {
        Some(family) => (family % ALL_FAMILIES, idx),
        None => (idx % ALL_FAMILIES, idx / ALL_FAMILIES),
    };
    match FAMILIES.get(family) {
        Some(program) => program(rng, idx),
        None => crate::c_calls::program(nth),
    }
}

/// What begins what a program can import from a module with all that's above it: a function or a type, whose first line says it.
const DECLARES: [&str; 8] = [
    "def ",
    "@[noinline] def ",
    "@[noinline] partial def ",
    "@[inline] def ",
    "partial def ",
    "structure ",
    "inductive ",
    "abbrev ",
];

/// `src` as two modules, `import` being the first one's name: that one has the declarations above one that's taken at random, and the program the rest. `None` where it has less than two above its
/// `main`, or where something in it isn't there for another module, or stands between what belongs together.
fn divided(rng: &mut Random, src: &str, import: &str) -> Option<[String; 2]> {
    let is_head = |l: &str| {
        ["import ", "open ", "set_option "]
            .iter()
            .any(|h| l.starts_with(h))
    };
    let apart = |l: &str| {
        [
            "private",
            "mutual",
            "namespace ",
            "section",
            "variable",
            "instance",
            "attribute",
            "theorem",
            "class ",
            "axiom",
            "/-",
            "local ",
            "initialize",
        ]
        .iter()
        .any(|w| l.starts_with(w))
    };
    let lines: Vec<&str> = src.split_inclusive('\n').collect();
    let begins = lines
        .iter()
        .position(|l| !is_head(l) && !l.trim().is_empty())?;
    let main = lines.iter().position(|l| l.starts_with("def main"))?;
    let (head, above) = (&lines[..begins], &lines[begins..main]);
    let places: Vec<usize> = (1..above.len())
        .filter(|i| DECLARES.iter().any(|d| above[*i].starts_with(d)))
        // (what's between a declaration and the line before it may be its own: a comment, or an attribute)
        .filter(|i| above[i - 1].trim().is_empty() || !above[i - 1].starts_with(['@', '/']))
        .collect();
    if places.is_empty() || above.iter().any(|l| apart(l)) {
        return None;
    }
    let at = begins + *rng.pick(&places);
    let of = |lines: &[&str]| lines.concat();
    Some([
        of(&lines[..at]),
        format!("import {import}\n{}{}", of(head), of(&lines[at..])),
    ])
}

/// Entry point for `cargo xtask oracle ir-fuzz`.
pub fn run_ir_fuzz(
    slean_arg: Option<&Path>,
    stock_arg: Option<&Path>,
    allow_other_reference: bool,
    jobs: Option<usize>,
    seed: Option<u64>,
    cases: Option<usize>,
    family: Option<usize>,
) -> Result<(), String> {
    let own = std::env::var("SLEAN_TUNE").ok();
    println!(
        "ir-fuzz: just in time with SLEAN_TUNE={}",
        just_in_time(own.as_deref())
    );
    let t0 = Instant::now();
    let (slean, stock, _stock_ver) = resolve_pair(slean_arg, stock_arg, allow_other_reference)?;
    let num_cases = cases.unwrap_or(20).max(1);
    let active_seed = seed.unwrap_or(0x51ea_1a00_2026_1221u64 ^ (num_cases as u64));
    let mut rng = Random::new(active_seed);
    let mut failures = 0;
    let mut key = slean_oracle::hash::KeyBuilder::new("ir-fuzz");
    let mut its_wrong = std::collections::BTreeSet::new();
    for round in rounds(num_cases) {
        let of = format!("programs {}..{}", round.start, round.end);
        let dir = std::env::temp_dir().join(format!(
            "slean-ir-fuzz-{}-{active_seed}-{}",
            std::process::id(),
            round.start
        ));
        // What keeps a whole package from running is a finding too, and the others run all the same.
        let first = round.start;
        let found = run_round(
            &slean, &stock, jobs, &mut rng, round, family, &dir, &mut key,
        );
        let found = found.unwrap_or_else(|e| vec![e]);
        its_wrong.extend(
            found
                .iter()
                .map(|f| program_of(f, first).unwrap_or(of.clone())),
        );
        if found.is_empty() {
            let _ = std::fs::remove_dir_all(&dir);
        } else {
            eprintln!("ir-fuzz: {of}, kept in {}:", dir.display());
        }
        for f in &found {
            eprintln!("  FAIL {f}");
        }
        failures += found.len();
        if num_cases > ROUND {
            println!("ir-fuzz: {of} of {num_cases} run, {failures} failure(s) so far");
        }
    }

    let mut said = slean_oracle::asked::Cases::new(key.finish());
    said.wrong = its_wrong;
    println!("{}", said.line());
    let elapsed = t0.elapsed().as_secs_f64();
    if failures > 0 {
        return Err(format!(
            "ir-fuzz (seed={active_seed}): {failures} failure(s) in {num_cases} programs, in {elapsed:.1}s"
        ));
    }
    println!(
        "ir-fuzz: OK (seed={active_seed}) — {num_cases}/{num_cases} random programs print what stock Lean's do, in slean's interpreter, just-in-time compiler, executables and libraries, in {elapsed:.1}s"
    );
    Ok(())
}

/// What `found`, a line about a program of a round whose first one is `first`, calls that program: by its number in the whole run.
fn program_of(found: &str, first: usize) -> Option<String> {
    let idx = found.strip_prefix("Case")?.split([' ', ':']).next()?;
    Some(format!("program {}", first + idx.parse::<usize>().ok()?))
}

/// How many programs a package holds: Lake reads it whole, and builds it in one directory.
const ROUND: usize = 600;

/// Programs 0 to `cases`, in packages of [`ROUND`].
fn rounds(cases: usize) -> impl Iterator<Item = std::ops::Range<usize>> {
    (0..cases)
        .step_by(ROUND)
        .map(move |k| k..cases.min(k + ROUND))
}

/// Runs the programs `round` of a run, in a package of their own in `tmp_root`: what is wrong with each
/// that does not do as stock Lean's. Every other one's library is compiled so that it holds some of its objects once more than it
/// has to (spec 048 FR22).
fn run_round(
    slean: &ToolchainBins,
    stock: &ToolchainBins,
    jobs: Option<usize>,
    rng: &mut Random,
    round: std::ops::Range<usize>,
    family: Option<usize>,
    tmp_root: &Path,
    key: &mut slean_oracle::hash::KeyBuilder,
) -> Result<Vec<String>, String> {
    let (first, num_cases) = (round.start, round.len());
    let _ = std::fs::remove_dir_all(tmp_root);
    std::fs::create_dir_all(tmp_root).map_err(|e| e.to_string())?;

    // The programs, the module of helpers of each that imports it (its own copy: `lean` loads the
    // libraries of all a module imports, and one program's defines `main` as another's does), and
    // the lakefile. Two more packages hold them again as libraries, each run by a module of its own, every
    // other one in the second, which is compiled with `held-more`:
    // Lake builds no executable of a module that a precompiled library also holds.
    let library_roots = ["library", "library-held-more"].map(|d| tmp_root.join(d));
    for dir in &library_roots {
        std::fs::create_dir_all(dir).map_err(|e| e.to_string())?;
    }
    let library_root = |idx: usize| &library_roots[idx % 2];
    let write = |idx: usize, name: &str, text: &str| -> Result<(), String> {
        for dir in [tmp_root, library_root(idx)] {
            std::fs::write(dir.join(format!("{name}.lean")), text).map_err(|e| e.to_string())?;
        }
        Ok(())
    };
    let mut case_names = Vec::with_capacity(num_cases);
    let mut exe_names = Vec::with_capacity(num_cases);
    let mut sources = Vec::with_capacity(num_cases);
    let mut lakefile = String::from("name = \"irfuzz\"\n");
    let mut library_targets = [vec![], vec![]];
    let mut libraries = [String::new(), String::new()];
    let mut helpers = Vec::new();
    let mut default_targets = Vec::with_capacity(num_cases);
    for idx in 0..num_cases {
        let mod_name = format!("Case{idx:03}");
        let exe_name = format!("case{idx:03}");
        let mut src = generate(rng, first + idx, family);
        let mut roots = format!("\"{mod_name}\"");
        let mut imports = Vec::new();
        if src.contains("import IrFuzzHelper\n") {
            let helper = format!("Help{idx:03}");
            src = src.replace("import IrFuzzHelper\n", &format!("import {helper}\n"));
            imports.push((helper, helper_module_source()));
        }
        let part = format!("Part{idx:03}");
        if (first + idx) % 3 == 2
            && let Some([above, rest]) = divided(rng, &src, &part)
        {
            src = rest;
            key.str(&above);
            imports.push((part, above));
        }
        for (name, text) in &imports {
            write(idx, name, text)?;
            roots.push_str(&format!(", \"{name}\""));
            helpers.push(format!("\"{name}\""));
        }
        libraries[idx % 2].push_str(&format!(
            "\n[[lean_lib]]\nname = \"Lib{mod_name}\"\nroots = [{roots}]\n{PRECOMPILED}"
        ));
        write(idx, &mod_name, &src)?;
        key.str(&src);
        default_targets.push(format!("\"{exe_name}\""));
        // What `lean` runs of the program's library (engine 5): its `main`, but for a program that has
        // something else for `lean`.
        let entry = if src.contains("def inLean ") {
            "inLean"
        } else if src.contains("def main (args") {
            "main []"
        } else {
            "main"
        };
        std::fs::write(
            library_root(idx).join(format!("Run{idx:03}.lean")),
            format!("import {mod_name}\n#eval ({entry} : IO Unit)\n"),
        )
        .map_err(|e| e.to_string())?;
        library_targets[idx % 2].push(format!("Lib{mod_name}:shared"));
        case_names.push(mod_name);
        exe_names.push(exe_name);
        sources.push(src);
    }
    lakefile.push_str(&format!(
        "defaultTargets = [{}]\n\n[[lean_lib]]\nname = \"Helpers\"\nroots = [{}]\n",
        default_targets.join(", "),
        helpers.join(", ")
    ));
    for (mod_name, exe_name) in case_names.iter().zip(&exe_names) {
        lakefile.push_str(&format!(
            "\n[[lean_exe]]\nname = \"{exe_name}\"\nroot = \"{mod_name}\"\n"
        ));
    }
    std::fs::write(tmp_root.join("lakefile.toml"), &lakefile).map_err(|e| e.to_string())?;
    for (dir, libraries) in library_roots.iter().zip(&libraries) {
        let lakefile = format!("name = \"irfuzz\"\n{libraries}");
        std::fs::write(dir.join("lakefile.toml"), lakefile).map_err(|e| e.to_string())?;
    }

    // 1. Build ALL cases as slean Cranelift AOT executables in one parallel `lake build -v`,
    //    verifying every Case module was compiled from its IR (`: compiled from its IR`)!
    let slean_dir = slean
        .lean
        .parent()
        .and_then(|p| p.parent())
        .ok_or_else(|| {
            format!(
                "cannot derive slean toolchain root from {}",
                slean.lean.display()
            )
        })?;
    let slean_lake = slean_dir
        .canonicalize()
        .map_err(|e| format!("{}: {e}", slean_dir.display()))?
        .join("bin")
        .join("lake");
    let path_env = format!(
        "{}:{}",
        slean_dir.join("bin").display(),
        std::env::var("PATH").unwrap_or_default()
    );
    let lake_build =
        |dir: &Path, targets: &[String], debug: &str| -> Result<(bool, String), String> {
            // (each package's own: what one finds that the other has compiled it doesn't say of its own)
            let cache = dir.join(".xdg-aot");
            std::fs::create_dir_all(&cache).map_err(|e| e.to_string())?;
            let mut cmd = Command::new(&slean_lake);
            cmd.args(["build", "-v"])
                .args(targets)
                .current_dir(dir)
                .env("PATH", &path_env)
                .env("XDG_CACHE_HOME", &cache)
                // An executable is linked for every program, and a library beside it: one linker for each core of
                // a big machine is more processes and threads than it may have.
                .env("LEAN_NUM_THREADS", "32")
                .env("SLEAN_DEBUG", debug)
                .env_remove("LEAN_SYSROOT")
                .env_remove("LEAN_PATH");
            let out = crate::ide_smoke::output_within(cmd, BUILD_TIMEOUT)?;
            let log = [&out.stdout, &out.stderr].map(|o| String::from_utf8_lossy(o).into_owned());
            Ok((out.status.success(), log.concat()))
        };
    // Builds `targets`: the log, and why of each target that cannot be built, by its index. A program
    // slean cannot build is a finding as much as a wrong answer, and hides no other: found by building
    // half of them at a time (a panic of the compiler ends the build of them all, its log lost: the
    // others are built again, for theirs).
    let build_each = |dir: &Path, targets: &[String], debug: &str| -> Result<_, String> {
        let mut log = String::new();
        let mut unbuilt = std::collections::BTreeMap::new();
        let all = 0..targets.len();
        let mut todo = vec![all];
        while let Some(range) = todo.pop() {
            let Some(some) = targets.get(range.clone()).filter(|t| !t.is_empty()) else {
                continue;
            };
            let (built, text) = lake_build(dir, some, debug)?;
            if built {
                log.push_str(&text);
                continue;
            }
            if some.len() > 1 {
                let middle = range.start + some.len() / 2;
                todo.extend([middle..range.end, range.start..middle]);
                continue;
            }
            let why: Vec<&str> = text
                .lines()
                .skip_while(|l| !l.contains("panicked at") && !l.contains("error"))
                .take(2)
                .collect();
            unbuilt.insert(range.start, why.join(" "));
        }
        if !unbuilt.is_empty() {
            let left = targets.iter().enumerate();
            let left = left.filter(|(i, _)| !unbuilt.contains_key(i));
            let left: Vec<String> = left.map(|(_, t)| t.clone()).collect();
            std::fs::remove_dir_all(dir.join(".lake/build")).map_err(|e| e.to_string())?;
            if !left.is_empty() {
                log = lake_build(dir, &left, debug)?.1;
            }
        }
        Ok((log, unbuilt))
    };
    // (The programs' libraries beside them, in a package and a directory of their own: linking takes the longest of all this.)
    let (programs, libraries) = slean_base::sync::scope(|s| {
        let libraries = s.spawn(|| {
            let mut unbuilt = std::collections::BTreeMap::new();
            for (which, debug) in ["", "held-more"].into_iter().enumerate() {
                let (_, not) = build_each(&library_roots[which], &library_targets[which], debug)?;
                unbuilt.extend(not.into_iter().map(|(k, why)| (which + 2 * k, why)));
            }
            Ok::<_, String>(unbuilt)
        });
        (build_each(tmp_root, &exe_names, ""), libraries.join())
    });
    let (lake_log, mut unbuilt) = programs?;
    let no_library = libraries.map_err(|_| "the libraries' build panicked")??;
    for (idx, mod_name) in case_names.iter().enumerate() {
        if unbuilt.contains_key(&idx) {
            continue;
        }
        if !lake_log.contains(&format!("{mod_name}: compiled from its IR")) {
            let how = format!("{mod_name}: compiled from its C");
            let how = lake_log.lines().find(|l| l.contains(&how));
            unbuilt.insert(idx, how.unwrap_or("not from its IR").to_string());
        }
    }

    for (idx, why) in no_library {
        let why = format!("its library: {why}");
        unbuilt.entry(idx).or_insert(why);
    }
    let library_dir = |idx: usize| library_root(idx).join(".lake/build/lib");

    // 2. Where stock Lean compiles the modules each program imports, for its `lean --run`.
    let stock_lib = tmp_root.join(".stock-lib");
    std::fs::create_dir_all(&stock_lib).map_err(|e| e.to_string())?;
    let stock_imports = |idx: usize| -> Result<(), String> {
        for name in ["Help", "Part"].map(|n| format!("{n}{idx:03}")) {
            let file = tmp_root.join(format!("{name}.lean"));
            if !file.exists() {
                continue;
            }
            let mut cmd = Command::new(&stock.lean);
            cmd.arg("-R")
                .arg(tmp_root)
                .arg("-o")
                .arg(stock_lib.join(format!("{name}.olean")))
                .arg(&file)
                .env("LEAN_PATH", &stock_lib);
            let out = crate::ide_smoke::output_within(cmd, RUN_TIMEOUT)?;
            if !out.status.success() {
                let said = [out.stdout, out.stderr].concat();
                return Err(format!("{name}: {}", String::from_utf8_lossy(&said)));
            }
        }
        Ok(())
    };

    let slean_lib = tmp_root.join(".lake/build/lib/lean");
    let aot_bin_dir = tmp_root.join(".lake/build/bin");

    // 3. Every engine's output, against stock Lean's.
    let room = || slean_oracle::room::at_once(512 * slean_oracle::room::MIB, 8);
    let threads = jobs.unwrap_or_else(room);
    let pool = rayon::ThreadPoolBuilder::new()
        .num_threads(threads)
        .build()
        .map_err(|e| e.to_string())?;

    Ok(pool.install(|| {
        (0..num_cases)
            .into_par_iter()
            .filter_map(|idx| {
                let mod_name = &case_names[idx];
                if let Some(why) = unbuilt.get(&idx) {
                    return Some(format!("{mod_name} [NOT BUILT]: {why}"));
                }
                let exe_name = &exe_names[idx];
                let file = tmp_root.join(format!("{mod_name}.lean"));
                let xdg_i = tmp_root.join(format!(".xdg-i-{idx}"));
                let xdg_j = tmp_root.join(format!(".xdg-j-{idx}"));
                let _ = std::fs::create_dir_all(&xdg_i);
                let _ = std::fs::create_dir_all(&xdg_j);
                if let Err(e) = stock_imports(idx) {
                    return Some(format!("{mod_name}: stock error in what it imports: {e}"));
                }

                let (sc, sout, serr) = match run_lean_file(
                    &stock.lean,
                    tmp_root,
                    &file,
                    &stock_lib,
                    &[],
                    &xdg_i,
                ) {
                    Ok(v) => v,
                    Err(e) => return Some(format!("{mod_name}: stock error: {e}")),
                };
                if sc != 0 {
                    return Some(format!(
                        "{mod_name}: stock exited {sc}:\nstdout: {sout}\nstderr: {serr}"
                    ));
                }
                // A warning is printed where only an interpreter prints: every other engine would differ.
                if sout.contains(&format!("{mod_name}.lean:")) {
                    return Some(format!(
                        "{mod_name}: stock Lean has something to say of the program itself:\n{sout}"
                    ));
                }

                let sout = match meant(&sources[idx]) {
                    None => sout,
                    Some([means, loses]) if sout == means || sout == loses => means,
                    Some([means, loses]) => {
                        return Some(format!(
                            "{mod_name}: stock Lean prints neither what the program means nor what it was known to lose:\n  \
                             stock: {sout:?}\n  means: {means:?}\n  loses: {loses:?}"
                        ));
                    }
                };

                // Engine 1: slean interpreter (`SLEAN_JIT=0`)
                let (ic, iout, ierr) = match run_lean_file(
                    &slean.lean,
                    tmp_root,
                    &file,
                    &slean_lib,
                    &[("SLEAN_JIT", "0")],
                    &xdg_i,
                ) {
                    Ok(v) => v,
                    Err(e) => return Some(format!("{mod_name}: slean interp error: {e}")),
                };
                if ic != 0 || iout != sout {
                    return Some(format!(
                        "{mod_name} [INTERP MISMATCH]: exit={ic} (want 0)\n  wanted: {sout:?}\n  interp: {iout:?}\n  stderr: {ierr}"
                    ));
                }

                // Engine 2: slean Cranelift JIT ([`just_in_time`])
                let tune = just_in_time(std::env::var("SLEAN_TUNE").ok().as_deref());
                let (jc, jout, jerr) = match run_lean_file(
                    &slean.lean,
                    tmp_root,
                    &file,
                    &slean_lib,
                    &[("SLEAN_TUNE", &tune)],
                    &xdg_j,
                ) {
                    Ok(v) => v,
                    Err(e) => return Some(format!("{mod_name}: slean JIT error: {e}")),
                };
                if jc != 0 || jout != sout {
                    return Some(format!(
                        "{mod_name} [JIT MISMATCH]: exit={jc} (want 0)\n  wanted: {sout:?}\n  jit   : {jout:?}\n  stderr: {jerr}"
                    ));
                }

                // Engine 3: slean Cranelift AOT executable
                let mut program = Command::new(aot_bin_dir.join(exe_name));
                program.env("LEAN_BACKTRACE", NO_TRACES);
                let aot_out = match crate::ide_smoke::output_within(program, RUN_TIMEOUT) {
                    Ok(v) => v,
                    Err(e) => return Some(format!("{mod_name}: slean AOT exec error: {e}")),
                };
                let ac = aot_out.status.code().unwrap_or(-1);
                let aout = String::from_utf8_lossy(&aot_out.stdout).into_owned();
                let aerr = String::from_utf8_lossy(&aot_out.stderr).into_owned();
                if ac != 0 || aout != sout {
                    return Some(format!(
                        "{mod_name} [AOT MISMATCH]: exit={ac} (want 0)\n  wanted: {sout:?}\n  aot   : {aout:?}\n  stderr: {aerr}"
                    ));
                }

                // Engine 4: slean's `lean`, from the program's library. (`#eval` prints what a panic
                // writes to the error output, too.)
                let library = library_dir(idx).join(format!(
                    "{}irfuzz_Lib{mod_name}{}",
                    std::env::consts::DLL_PREFIX,
                    std::env::consts::DLL_SUFFIX
                ));
                let mut load = std::ffi::OsString::from("--load-dynlib=");
                load.push(library);
                let (lc, lout, lerr) = match run_lean(
                    &slean.lean,
                    load,
                    library_root(idx),
                    &library_root(idx).join(format!("Run{idx:03}.lean")),
                    &library_dir(idx).join("lean"),
                    &[],
                    &xdg_i,
                ) {
                    Ok(v) => v,
                    Err(e) => {
                        return Some(format!("{mod_name} [LIBRARY]: `lean` with its library: {e}"));
                    }
                };
                let panics = |l: &&str| !serr.lines().any(|e| e == *l);
                let lout = lout.lines().filter(panics).collect::<Vec<_>>().join("\n");
                if lc != 0 || lout.trim_end() != sout.trim_end() {
                    return Some(format!(
                        "{mod_name} [LIBRARY MISMATCH]: exit={lc} (want 0)\n  wanted : {sout:?}\n  library: {lout:?}\n  stderr: {lerr}"
                    ));
                }

                None
            })
            .collect()
    }))
}

#[cfg(test)]
mod tests {
    use super::*;

    /// A program is divided above a declaration: the first module has what's above it with the head, the second imports that one and has the head again. One with something that another module can't
    /// see, or whose lines belong together, stays whole.
    #[test]
    fn a_program_is_divided_above_a_declaration() {
        let head = "import A\nset_option x true\n";
        let (a, b) = ("def a := 1\n  + 2\n", "@[noinline] def b := a\n");
        let main = "def main : IO Unit := do\n  pure ()\n";
        let whole = format!("{head}{a}{b}{main}");
        let halves = divided(&mut Random::new(1), &whole, "P").unwrap();
        assert_eq!(
            halves,
            [format!("{head}{a}"), format!("import P\n{head}{b}{main}")]
        );
        for with in ["private def c := 1\n", "mutual\n", "instance : X := ⟨⟩\n"] {
            let whole = format!("{head}{a}{with}{b}{main}");
            assert_eq!(divided(&mut Random::new(1), &whole, "P"), None);
        }
        // (the attribute is the declaration's below it)
        let whole = format!("{head}{a}@[export c]\ndef c := 1\n{main}");
        assert_eq!(divided(&mut Random::new(1), &whole, "P"), None);
        let mut rng = Random::new(5);
        let all = (0..ALL_FAMILIES * 2).map(|i| generate(&mut rng, i, None));
        let all: Vec<String> = all.collect();
        let n = all
            .iter()
            .filter(|p| divided(&mut rng, p, "P").is_some())
            .count();
        assert!(n * 2 > all.len(), "{n} of {}", all.len());
    }

    /// spec 004 FR93: a program is called by its number in the run, whichever package it's in; what's said of a whole package is no program's.
    #[test]
    fn a_program_is_called_by_its_number_in_the_run() {
        let of = |found: &str| program_of(found, 600);
        assert_eq!(
            of("Case012: stock exited 1").as_deref(),
            Some("program 612")
        );
        assert_eq!(
            of("Case012 [LIBRARY MISMATCH]: x").as_deref(),
            Some("program 612")
        );
        assert_eq!(of("lake build: no space"), None);
    }

    /// spec 040 FR98: what the command is told of the just-in-time compiler is what that gets, behind the driver's own.
    #[test]
    fn what_is_asked_of_the_just_in_time_engine_reaches_it() {
        assert_eq!(just_in_time(None), "jit-threshold=1");
        assert_eq!(just_in_time(Some(" ")), "jit-threshold=1");
        let both = just_in_time(Some("jit-tier2=0"));
        assert_eq!(both, "jit-threshold=1,jit-tier2=0");
        let gets = |key| slean_base::env::tune_in::<u32>(Some(both.as_ref()), key);
        assert_eq!(
            [gets("jit-threshold"), gets("jit-tier2")],
            [Some(1), Some(0)]
        );
    }

    /// spec 040 FR98: a seed names its programs: the same ones each time, other ones for another
    /// seed, each a file with a `main`.
    #[test]
    fn a_seed_names_its_programs() {
        let programs = |seed: u64| -> Vec<String> {
            let mut rng = Random::new(seed);
            (0..44).map(|idx| generate(&mut rng, idx, None)).collect()
        };
        let first = programs(7);
        assert_eq!(first, programs(7));
        assert_ne!(first, programs(8));
        assert!(first.iter().all(|p| p.contains("def main")));
    }

    /// spec 040 FR98, spec 023 FR120: what a program means that stock Lean's compiled code loses a value of (each of these is what
    /// slean's four engines print of it, and `#reduce` of its parts).
    #[test]
    fn what_a_program_means_is_told_beside_what_is_lost() {
        let mut rng = Random::new(3);
        let mut seen = std::collections::BTreeSet::new();
        for idx in 0..200 {
            let [means, loses] = meant(&gen_type_or_data_case(&mut rng, idx)).unwrap();
            assert_eq!(means.lines().count(), loses.lines().count());
            assert!((2..6).contains(&means.lines().count()));
            let y = |of: &str, line: usize| -> String {
                let all = of.lines().nth(line).unwrap().split_once(": ").unwrap().1;
                let end = if all.starts_with('(') {
                    all.find(')').unwrap() + 1
                } else {
                    all.find(' ').unwrap()
                };
                all[..end].to_owned()
            };
            for (line, rest) in [
                (0, " 1 1 1 1 1 0 [] 0".to_owned()),
                (1, format!(" 3 4 3 4 3 2 [{0}, {0}] 2", y(&means, 1))),
            ] {
                let all = means.lines().nth(line).unwrap();
                assert_eq!(all, format!("typed_{idx}: {}{rest}", y(&means, line)));
            }
            seen.insert((y(&means, 0), y(&means, 1), y(&loses, 0)));
        }
        let of = |a: &str, b: &str, c: &str| (a.to_owned(), b.to_owned(), c.to_owned());
        let all = [
            of("(some 0)", "(some 1)", "none"),
            of("(some 0)", "(some 2)", "none"),
            of("2", "2", "0"),
            of("5", "6", "0"),
            of("5", "7", "0"),
            of("true", "false", "false"),
            of("true", "true", "false"),
            of("unit", "unit", "unit"),
        ];
        assert_eq!(seen, all.into());
        assert_eq!(meant("def main : IO Unit := pure ()"), None);
    }

    /// spec 040 FR98: a long run is every program once, in packages of a size Lake can read.
    #[test]
    fn a_long_run_is_every_program_once() {
        for n in [1, ROUND - 1, ROUND, ROUND + 1, 3 * ROUND + 7] {
            let all: Vec<_> = rounds(n).collect();
            assert!(all.iter().all(|r| !r.is_empty() && r.len() <= ROUND));
            let programs: Vec<usize> = all.into_iter().flatten().collect();
            assert_eq!(programs, (0..n).collect::<Vec<_>>());
        }
    }
}
