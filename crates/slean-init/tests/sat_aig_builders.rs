//! spec 002 FR29, spec 028 FR9: slean-init's ports of Std.Sat.AIG's cached builders
//! (Std/Sat/AIG/Cached.lean, CachedGates.lean, If.lean: `mkAtomCached`, `mkConstCached`,
//! `mkGateCached`, `mkNotCached`, `mkAndCached`, `mkOrCached`, `mkXorCached`, `mkBEqCached`,
//! `mkImpCached`, `mkIfCached`, `RefVec.ite`) build the same AIGs as stock Lean v4.36.0's: the same
//! nodes in the same order (hash-consing hits, constant and duplicate folding, input order) and the
//! same references, on random programs of builder calls over earlier results. Stock Lean
//! (`$LEAN_SYSROOT`, skipped without it) runs every program in one `lean --run`;
//! `SLEAN_INIT_CASES=N` runs N programs.
//!
//! The AIG's cache map hashes and compares nodes through `Decl`'s derived instances, which stay
//! compiled (spec 002 FR17) and are not linked into this test: it defines them over `Decl Nat`
//! (a hash of its own: hash-consing finds the same nodes under any hash).
// spec 036 FR4: the sat ports are built for Lean v4.36 only (src/sat/mod.rs).
#![cfg(not(slean_non_default_abi))]

use lean_obj::{LArray, Nat, Obj, Value};
use lean_types::init::prelude::Hashable;
use lean_types::lean_std::sat::aig::basic::{
    AIG, AIGApi, BinaryInput, BinaryInputApi, Decl, DeclApi, DeclView, Entrypoint, EntrypointApi,
    Fanin, Ref, RefApi, RefVec, RefVecEntryApi, TernaryInput, TernaryInputApi,
};
use lean_types::lean_std::sat::aig::r#if::{IfInput, IfInputApi};
use slean_init::sat::lean_std::sat::aig::{cached, cached_gates, r#if};
use std::path::PathBuf;

/// Runs each input line's program with Lean's builders and prints the AIG's nodes and every
/// reference the program made. Operands `k:i` are entry `k`'s reference (0: the constant false),
/// inverted when `i` is 1. `v w d`: `RefVec.ite` of width `w` under entry `d`, its vectors the last
/// `w` entries and every second one back from the last; it adds `w` entries.
const DRIVER: &str = r#"import Std.Sat.AIG
open Std.Sat Std.Sat.AIG

def mkRef (aig : AIG Nat) (g : Nat) (inv : Bool) : Ref aig := ⟨g, inv, sorry⟩

def parseRef (aig : AIG Nat) (refs : Array (Nat × Bool)) (s : String) : Ref aig :=
  match s.splitOn ":" with
  | [k, i] =>
    let (g, inv) := refs[k.toNat! % refs.size]!
    mkRef aig g (inv ^^ (i == "1"))
  | _ => mkRef aig 0 false

def showDecls (aig : AIG Nat) : String :=
  " ".intercalate (aig.decls.toList.map fun
    | .false => "F"
    | .atom v => s!"A{v}"
    | .gate l r => s!"G{l.val}:{r.val}")

def run (line : String) : Option String := Id.run do
  let mut aig : AIG Nat := AIG.empty
  let mut refs : Array (Nat × Bool) := #[(0, false)]
  for op in line.splitOn ";" do
    let ws := op.splitOn " "
    if let ["v", w, d] := ws then
      let w := w.toNat!
      let n := refs.size
      let fan (k : Nat) : Fanin := let (g, i) := refs[k % n]!; .mk g i
      let lhs : RefVec aig w := ⟨⟨(Array.range w).map fun k => fan (n - 1 - k), sorry⟩, sorry⟩
      let rhs : RefVec aig w := ⟨⟨(Array.range w).map fun k => fan (n - 1 - 2 * k), sorry⟩, sorry⟩
      let res := RefVec.ite aig ⟨parseRef aig refs d, lhs, rhs⟩
      aig := res.aig
      for k in [0:w] do
        let f := res.vec.refs[k]!
        refs := refs.push (f.gate, f.invert)
      continue
    let e : Entrypoint Nat ← match ws with
      | ["a", v] => pure (aig.mkAtomCached v.toNat!)
      | ["c", v] => pure ⟨aig, aig.mkConstCached (v == "1")⟩
      | ["n", x] => pure (aig.mkNotCached (parseRef aig refs x))
      | ["g", x, y] => pure (aig.mkGateCached ⟨parseRef aig refs x, parseRef aig refs y⟩)
      | ["&", x, y] => pure (aig.mkAndCached ⟨parseRef aig refs x, parseRef aig refs y⟩)
      | ["o", x, y] => pure (aig.mkOrCached ⟨parseRef aig refs x, parseRef aig refs y⟩)
      | ["x", x, y] => pure (aig.mkXorCached ⟨parseRef aig refs x, parseRef aig refs y⟩)
      | ["b", x, y] => pure (aig.mkBEqCached ⟨parseRef aig refs x, parseRef aig refs y⟩)
      | ["m", x, y] => pure (aig.mkImpCached ⟨parseRef aig refs x, parseRef aig refs y⟩)
      | ["i", c, t, f] => pure (aig.mkIfCached ⟨parseRef aig refs c, parseRef aig refs t, parseRef aig refs f⟩)
      | _ => return none
    aig := e.aig
    refs := refs.push (e.ref.gate, e.ref.invert)
  let shown := " ".intercalate (refs.toList.map fun (g, i) => s!"{g}:{i}")
  return some s!"{showDecls aig}|{shown}"

def main (args : List String) : IO Unit := do
  let input ← IO.FS.readFile args[0]!
  let out ← IO.getStdout
  for line in input.splitOn "\n" do
    if line.isEmpty then continue
    out.putStrLn ((run line).getD "bad")
"#;

use slean_rt::lean::{
    lean_ctor_get, lean_dec, lean_is_scalar, lean_obj_tag, lean_object, lean_unbox,
};

/// A `Decl Nat` of this test as (constructor, fields): its atoms and fanins are small numbers.
///
/// # Safety
/// `d` is a live `Decl Nat`.
unsafe fn decl_key(d: *mut lean_object) -> (u32, usize, usize) {
    if lean_is_scalar(d) {
        return (0, 0, 0);
    }
    // SAFETY: a constructor object of `Decl` (atom: one field, gate: two).
    unsafe {
        match lean_obj_tag(d) {
            1 => (1, lean_unbox(lean_ctor_get(d, 0)), 0),
            tag => (
                tag,
                lean_unbox(lean_ctor_get(d, 0)),
                lean_unbox(lean_ctor_get(d, 1)),
            ),
        }
    }
}

/// The compiled `instHashableDecl.hash` the export glue forwards to, for this test's `Decl Nat`s (any
/// hash finds the same nodes), its
/// arguments owned as compiled code passes them.
#[unsafe(no_mangle)]
pub extern "C" fn slean_lean_l_Std_Sat_AIG_instHashableDecl_hash(
    _erased: *mut lean_object,
    inst: *mut lean_object,
    decl: *mut lean_object,
) -> u64 {
    // SAFETY: owned, live arguments.
    unsafe {
        let (tag, a, b) = decl_key(decl);
        lean_dec(inst);
        lean_dec(decl);
        (u64::from(tag) << 56)
            ^ (a as u64).wrapping_mul(0x9e37_79b9_7f4a_7c15)
            ^ (b as u64).wrapping_mul(0xbf58_476d_1ce4_e5b9)
    }
}

/// The compiled `instDecidableEqDecl.decEq` the export glue forwards to, for this test's `Decl Nat`s.
#[unsafe(no_mangle)]
pub extern "C" fn slean_lean_l_Std_Sat_AIG_instDecidableEqDecl_decEq(
    _erased: *mut lean_object,
    inst: *mut lean_object,
    a: *mut lean_object,
    b: *mut lean_object,
) -> u8 {
    // SAFETY: owned, live arguments.
    unsafe {
        let eq = decl_key(a) == decl_key(b);
        lean_dec(inst);
        lean_dec(a);
        lean_dec(b);
        u8::from(eq)
    }
}

fn sysroot() -> Option<PathBuf> {
    let Some(root) = std::env::var_os("LEAN_SYSROOT").map(PathBuf::from) else {
        eprintln!("skipped: no LEAN_SYSROOT (Lean v4.36.0's toolchain)");
        return None;
    };
    let out = std::process::Command::new(root.join("bin/lean"))
        .arg("--version")
        .output()
        .ok()?;
    if !String::from_utf8_lossy(&out.stdout).contains("version 4.36.0,") {
        eprintln!("skipped: LEAN_SYSROOT is not Lean v4.36.0");
        return None;
    }
    Some(root)
}

/// SplitMix64.
struct Rng(u64);

impl Rng {
    fn next(&mut self) -> u64 {
        self.0 = self.0.wrapping_add(0x9e37_79b9_7f4a_7c15);
        let mut z = self.0;
        z = (z ^ (z >> 30)).wrapping_mul(0xbf58_476d_1ce4_e5b9);
        z = (z ^ (z >> 27)).wrapping_mul(0x94d0_49bb_1331_11eb);
        z ^ (z >> 31)
    }
    fn below(&mut self, n: u64) -> u64 {
        self.next() % n
    }
}

/// A random program: a few atoms, then builder calls over earlier entries (constants and the
/// same reference twice included, so that the folding rules fire).
fn program(rng: &mut Rng) -> String {
    let atoms = 1 + rng.below(4);
    let mut ops: Vec<String> = (0..atoms).map(|v| format!("a {v}")).collect();
    let mut entries = atoms + 1;
    for _ in 0..rng.below(24) {
        let mut pick = |rng: &mut Rng| format!("{}:{}", rng.below(entries), rng.below(2));
        let (op, added) = match rng.below(13) {
            0 => (format!("a {}", rng.below(6)), 1),
            1 => (format!("c {}", rng.below(2)), 1),
            2 => (format!("n {}", pick(rng)), 1),
            3 => (format!("g {} {}", pick(rng), pick(rng)), 1),
            4 => (format!("& {} {}", pick(rng), pick(rng)), 1),
            5 => (format!("o {} {}", pick(rng), pick(rng)), 1),
            6 => (format!("x {} {}", pick(rng), pick(rng)), 1),
            7 => (format!("b {} {}", pick(rng), pick(rng)), 1),
            8 => (format!("m {} {}", pick(rng), pick(rng)), 1),
            9 => {
                let p = pick(rng);
                (format!("g {p} {p}"), 1)
            }
            10 => {
                let w = 1 + rng.below(4);
                (format!("v {w} {}", pick(rng)), w)
            }
            _ => (format!("i {} {} {}", pick(rng), pick(rng), pick(rng)), 1),
        };
        ops.push(op);
        entries += added;
    }
    ops.join(";")
}

/// `AIG.empty`: the constant node and an empty cache.
fn empty_aig() -> AIG<Obj> {
    AIG::mk(
        LArray::from_vec(vec![Decl::r#false()]),
        lean_containers::hash_map::raw::empty(8),
    )
}

fn show_decls(aig: &AIG<Obj>) -> String {
    aig.decls()
        .iter()
        .map(|d| match d.view() {
            DeclView::False => "F".to_owned(),
            DeclView::Atom { idx } => format!("A{}", Nat::cast_ref(idx)),
            DeclView::Gate { l, r } => format!("G{}:{}", l.view(), r.view()),
            DeclView::_Phantom(never, _) => match never {},
        })
        .collect::<Vec<_>>()
        .join(" ")
}

/// The program run with slean-init's ports, printed as the driver prints Lean's.
fn port(prog: &str) -> String {
    let hash = Hashable::<Obj>::from_obj(Obj::boxed(0));
    let deq = Obj::boxed(0);
    let mut aig = empty_aig();
    let mut refs: Vec<(u64, bool)> = vec![(0, false)];
    let operand = |refs: &[(u64, bool)], s: &str| {
        let (k, i) = s.split_once(':').unwrap();
        let (g, inv) = refs[k.parse::<usize>().unwrap() % refs.len()];
        Ref::mk(Nat::from_u64(g), inv ^ (i == "1"))
    };
    for op in prog.split(';') {
        let ws: Vec<&str> = op.split(' ').collect();
        let (h, d) = (hash.clone(), deq.clone());
        let bin =
            |refs: &[(u64, bool)]| BinaryInput::mk(operand(refs, ws[1]), operand(refs, ws[2]));
        if ws[0] == "v" {
            let w: usize = ws[1].parse().unwrap();
            let n = refs.len();
            let fan = |k: usize| {
                let (g, i) = refs[k % n];
                Fanin::from_obj(Nat::from_u64(g * 2 + u64::from(i)).into_obj())
            };
            let lhs: Vec<Fanin> = (0..w).map(|k| fan((n - 1).saturating_sub(k))).collect();
            let rhs: Vec<Fanin> = (0..w).map(|k| fan((n - 1).saturating_sub(2 * k))).collect();
            let input = IfInput::mk(
                operand(&refs, ws[2]),
                RefVec::from_obj(LArray::from_vec(lhs).into_obj()),
                RefVec::from_obj(LArray::from_vec(rhs).into_obj()),
            );
            let res = r#if::ref_vec_ite(h, d, &Nat::from_u64(w as u64), aig, input);
            for k in 0..w {
                let f = LArray::<Fanin>::cast_ref(res.vec().as_obj())
                    .get(k)
                    .unwrap()
                    .view()
                    .to_u64()
                    .unwrap();
                refs.push((f >> 1, f & 1 != 0));
            }
            aig = res.aig().clone();
            continue;
        }
        let e: Entrypoint<Obj> = match ws[0] {
            "a" => {
                cached::mk_atom_cached(h, d, aig, Nat::from_u64(ws[1].parse().unwrap()).into_obj())
            }
            "c" => {
                let r = cached::mk_const_cached(&h, &d, &aig, ws[1] == "1");
                Entrypoint::mk(aig, r)
            }
            "n" => cached_gates::mk_not_cached(&h, &d, aig, operand(&refs, ws[1])),
            "g" => cached::mk_gate_cached(h, d, aig, bin(&refs)),
            "&" => cached_gates::mk_and_cached(h, d, aig, bin(&refs)),
            "o" => cached_gates::mk_or_cached(h, d, aig, bin(&refs)),
            "x" => cached_gates::mk_xor_cached(h, d, aig, bin(&refs)),
            "b" => cached_gates::mk_beq_cached(h, d, aig, bin(&refs)),
            "m" => cached_gates::mk_imp_cached(h, d, aig, bin(&refs)),
            "i" => r#if::mk_if_cached(
                h,
                d,
                aig,
                TernaryInput::mk(
                    operand(&refs, ws[1]),
                    operand(&refs, ws[2]),
                    operand(&refs, ws[3]),
                ),
            ),
            other => panic!("unknown operation {other}"),
        };
        let r = e.r#ref();
        refs.push((r.gate().to_u64().unwrap(), r.invert()));
        aig = e.aig().clone();
    }
    let refs = refs
        .iter()
        .map(|(g, i)| format!("{g}:{i}"))
        .collect::<Vec<_>>()
        .join(" ");
    format!("{}|{refs}", show_decls(&aig))
}

#[test]
fn aig_builder_ports_match_lean() {
    let Some(root) = sysroot() else { return };
    let cases: u64 = std::env::var("SLEAN_INIT_CASES")
        .ok()
        .and_then(|s| s.parse().ok())
        .unwrap_or(400);
    let mut rng = Rng(0xb01d_e125);
    let programs: Vec<String> = (0..cases).map(|_| program(&mut rng)).collect();
    let dir = std::env::temp_dir().join(format!("slean-init-builders-{}", std::process::id()));
    std::fs::create_dir_all(&dir).unwrap();
    std::fs::write(dir.join("programs"), programs.join("\n") + "\n").unwrap();
    std::fs::write(dir.join("Driver.lean"), DRIVER).unwrap();
    let out = std::process::Command::new(root.join("bin/lean"))
        .args(["--run", "Driver.lean", "programs"])
        .current_dir(&dir)
        .output()
        .unwrap();
    assert!(
        out.status.success(),
        "lean --run: {}{}",
        String::from_utf8_lossy(&out.stdout),
        String::from_utf8_lossy(&out.stderr)
    );
    let stdout = String::from_utf8(out.stdout).unwrap();
    // `lean --run` warns about `mkRef`'s `sorry` (a proof, erased at run time) on stdout first.
    let lines: Vec<&str> = stdout
        .lines()
        .filter(|l| !l.starts_with("Driver.lean:"))
        .collect();
    assert_eq!(lines.len(), programs.len(), "one answer per program");
    let mut differ = 0;
    for (i, line) in lines.iter().enumerate() {
        assert_ne!(*line, "bad", "program {i} did not parse: {}", programs[i]);
        let ours = port(&programs[i]);
        if ours != *line {
            differ += 1;
            if differ <= 5 {
                eprintln!(
                    "program {i}: {}\n  stock: {line}\n  port:  {ours}",
                    programs[i]
                );
            }
        }
    }
    eprintln!("{} programs, {differ} built differently", lines.len());
    assert_eq!(differ, 0);
    let _ = std::fs::remove_dir_all(&dir);
}
