//! spec 002 FR29, spec 028 FR6: slean-init's port of Std/Tactic/BVDecide/LRAT/Parser.lean answers
//! as stock Lean v4.36.0's compiled module does: `parseLRATProof` on text and binary proofs and on
//! their mutations gives the same actions (every field, pivots included) or the same error text
//! (offset included), and `lratProofToString` and `lratProofToBinary` print the actions it gives
//! the same way. Stock Lean (`$LEAN_SYSROOT`, the test skipped without it) reads every input in one
//! `lean --run`; `SLEAN_INIT_CASES=N` compares N generated inputs instead of the default.

use lean_obj::{Int, LArray, LByteArray, Nat, Obj, Value};
use lean_types::init::prelude::ExceptView;
use lean_types::lean_std::tactic::bv_decide::lrat::actions::ActionView;
use lean_types::{ByteArray, Prod, ProdApi};
use slean_init::sat::lean_std::tactic::bv_decide::lrat::parser::{
    IntAction, lrat_proof_to_binary, lrat_proof_to_string, parse_lrat_proof,
};
use std::path::PathBuf;

/// Lean's compiled `mkPanicMessageWithDecl`, which this test is linked without: `lratProofToBinary`
/// panics on a literal past 64 bits (as the generator makes some) and an empty message serves, the
/// panic's result (`ByteArray`'s default) being what the test compares.
#[unsafe(no_mangle)]
pub extern "C" fn l_mkPanicMessageWithDecl(
    _module: *mut slean_rt::lean::lean_object,
    _decl: *mut slean_rt::lean::lean_object,
    _line: *mut slean_rt::lean::lean_object,
    _col: *mut slean_rt::lean::lean_object,
    _msg: *mut slean_rt::lean::lean_object,
) -> *mut slean_rt::lean::lean_object {
    // SAFETY: zero bytes of text, and the runtime's allocator needs no setup in this process.
    unsafe { slean_rt::lean::lean_mk_string_from_bytes(c"".as_ptr(), 0) }
}

const DRIVER: &str = r#"import Std.Tactic.BVDecide.LRAT.Parser
open Std.Tactic.BVDecide.LRAT

partial def records (b : ByteArray) (i : Nat) (acc : Array ByteArray) : Array ByteArray :=
  if i ≥ b.size then acc else
  let rec len (j n : Nat) : Nat × Nat :=
    if b[j]! == 10 then (n, j + 1) else len (j + 1) (n * 10 + (b[j]!.toNat - 48))
  let (n, start) := len i 0
  records b (start + n) (acc.push (b.extract start (start + n)))

def hex (b : ByteArray) : String :=
  b.foldl (fun s x => s ++ (if x < 16 then "0" else "") ++ String.ofList (Nat.toDigits 16 x.toNat)) ""

def showAction (a : IntAction) : String :=
  match a with
  | .addEmpty id h => s!"E{id}:{h}"
  | .addRup id c h => s!"U{id}:{c}:{h}"
  | .addRat id c p h r => s!"A{id}:{c}:{p}:{h}:{r}"
  | .del ids => s!"D{ids}"

def main (args : List String) : IO Unit := do
  let b ← IO.FS.readBinFile args[0]!
  let out ← IO.getStdout
  for input in records b 0 #[] do
    let r := match parseLRATProof input with
      | .ok p => "ok " ++ ";".intercalate (p.map showAction).toList ++ "|" ++ lratProofToString p ++ "|" ++ hex (lratProofToBinary p)
      | .error e => "err " ++ e
    out.putStr s!"{r.utf8ByteSize}\n{r}"
"#;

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

/// A random text proof: add steps (with literals, RUP and RAT hints, or none), deletions, comment
/// lines, `\n` or `\r\n` line ends; sometimes numbers past 64 bits.
fn text_proof(rng: &mut Rng) -> Vec<u8> {
    let mut s = String::new();
    let num = |rng: &mut Rng| -> String {
        if rng.below(40) == 0 {
            format!(
                "{}{:019}",
                1 + rng.below(99),
                rng.next() % 10_000_000_000_000_000_000
            )
        } else {
            (1 + rng.below(60)).to_string()
        }
    };
    for _ in 0..1 + rng.below(6) {
        let nl = if rng.below(5) == 0 { "\r\n" } else { "\n" };
        match rng.below(6) {
            0 => s.push_str(&format!("c a comment {}{nl}", rng.below(100))),
            1 => {
                s.push_str(&format!("{} d ", num(rng)));
                for _ in 0..rng.below(4) {
                    s.push_str(&format!("{} ", num(rng)));
                }
                s.push_str(&format!("0{nl}"));
            }
            _ => {
                s.push_str(&format!("{} ", num(rng)));
                for _ in 0..rng.below(4) {
                    let neg = if rng.below(2) == 0 { "-" } else { "" };
                    s.push_str(&format!("{neg}{} ", num(rng)));
                }
                s.push_str("0 ");
                for _ in 0..rng.below(4) {
                    s.push_str(&format!("{} ", num(rng)));
                }
                for _ in 0..rng.below(3) {
                    s.push_str(&format!("-{} ", num(rng)));
                    for _ in 0..rng.below(3) {
                        s.push_str(&format!("{} ", num(rng)));
                    }
                }
                s.push_str(&format!("0{nl}"));
            }
        }
    }
    s.into_bytes()
}

/// `n`'s variable-length encoding (seven bits a byte, low first).
fn varint(out: &mut Vec<u8>, mut n: u64) {
    while n != 0 {
        let low = (n as u8) & 127;
        out.push(if n > 127 { low | 128 } else { low });
        n >>= 7;
    }
}

/// A random binary proof (drat-trim's format as Lean reads it).
fn binary_proof(rng: &mut Rng) -> Vec<u8> {
    let mut v = Vec::new();
    for _ in 0..1 + rng.below(6) {
        if rng.below(4) == 0 {
            v.push(b'd');
            for _ in 0..rng.below(4) {
                varint(&mut v, 2 * (1 + rng.below(60)));
            }
            v.push(0);
        } else {
            v.push(b'a');
            varint(&mut v, 2 * (1 + rng.below(60)));
            for _ in 0..rng.below(4) {
                varint(&mut v, 2 * (1 + rng.below(60)) + rng.below(2));
            }
            v.push(0);
            for _ in 0..rng.below(4) {
                varint(&mut v, 2 * (1 + rng.below(60)));
            }
            for _ in 0..rng.below(3) {
                varint(&mut v, 2 * (1 + rng.below(60)) + 1);
                for _ in 0..rng.below(3) {
                    varint(&mut v, 2 * (1 + rng.below(60)));
                }
            }
            v.push(0);
        }
    }
    v
}

/// `seed` with up to three edits: bytes set (to ones the grammars give meaning to), inserted,
/// deleted, or the input cut.
fn mutate(rng: &mut Rng, seed: &[u8]) -> Vec<u8> {
    const BYTES: &[u8] = b"0123456789 -dac\n\r\x00\x01\x02\x80\x81\xff\x7f\x10";
    let mut v = seed.to_vec();
    for _ in 0..1 + rng.below(3) {
        let at = rng.below(v.len() as u64 + 1) as usize;
        let b = BYTES[rng.below(BYTES.len() as u64) as usize];
        match rng.below(4) {
            0 if at < v.len() => v[at] = b,
            1 => v.insert(at, b),
            2 if at < v.len() => {
                v.remove(at);
            }
            _ => v.truncate(at),
        }
    }
    v
}

fn show_nats(xs: &LArray<Nat>) -> String {
    let items: Vec<String> = xs.iter().map(|n| n.to_string()).collect();
    format!("#[{}]", items.join(", "))
}

fn show_ints(xs: &LArray<Int>) -> String {
    let items: Vec<String> = xs.iter().map(|n| n.to_string()).collect();
    format!("#[{}]", items.join(", "))
}

/// The driver's `showAction`.
fn show(a: &IntAction) -> String {
    match a.view() {
        ActionView::AddEmpty { id, rup_hints } => format!("E{id}:{}", show_nats(rup_hints)),
        ActionView::AddRup { id, c, rup_hints } => {
            format!("U{id}:{}:{}", show_ints(c), show_nats(rup_hints))
        }
        ActionView::AddRat {
            id,
            c,
            pivot,
            rup_hints,
            rat_hints,
        } => {
            let p = Prod::<Nat, Obj>::cast_ref(pivot);
            let b = if p.snd().unbox() == Some(1) {
                "true"
            } else {
                "false"
            };
            let rat: Vec<String> = rat_hints
                .iter()
                .map(|h| format!("({}, {})", h.fst(), show_nats(h.snd())))
                .collect();
            format!(
                "A{id}:{}:({}, {b}):{}:#[{}]",
                show_ints(c),
                p.fst(),
                show_nats(rup_hints),
                rat.join(", ")
            )
        }
        ActionView::Del { ids } => format!("D{}", show_nats(ids)),
        ActionView::_Phantom(never, _) => match never {},
    }
}

/// The port's answer to `input`, as the driver prints stock Lean's.
fn port(input: &[u8]) -> String {
    let proof = ByteArray::from_obj(LByteArray::from_slice(input).into_obj());
    match parse_lrat_proof(proof).view() {
        ExceptView::Ok { a0 } => {
            let shown: Vec<String> = a0.iter().map(show).collect();
            let bin = lrat_proof_to_binary(a0);
            let hex: String = LByteArray::cast_ref(bin.as_obj())
                .as_slice()
                .iter()
                .map(|b| format!("{b:02x}"))
                .collect();
            format!(
                "ok {}|{}|{hex}",
                shown.join(";"),
                lrat_proof_to_string(a0).as_str()
            )
        }
        ExceptView::Error { a0 } => format!("err {}", a0.as_str()),
    }
}

#[test]
fn lrat_parser_port_matches_lean() {
    let Some(root) = sysroot() else { return };
    // The generator makes literals past 64 bits, which `lratProofToBinary` panics on (both sides).
    slean_rt::lean::lean_set_panic_messages(false);
    let cases: u64 = std::env::var("SLEAN_INIT_CASES")
        .ok()
        .and_then(|s| s.parse().ok())
        .unwrap_or(2000);
    let mut rng = Rng(0x5eed_1a7);
    let mut inputs: Vec<Vec<u8>> = vec![
        Vec::new(),
        b"\n".to_vec(),
        b"c\n".to_vec(),
        b"1 0 0\n".to_vec(),
        b"1 2 0 0\n".to_vec(),
        b"0 0 0\n".to_vec(),
        b"a".to_vec(),
        b"d\x00".to_vec(),
        b"a\x02\x00\x00".to_vec(),
        b"a\x02\x80\x80\x80\x80\x10\x00\x00".to_vec(),
        b"x".to_vec(),
    ];
    for i in 0..cases {
        let seed = if i % 2 == 0 {
            text_proof(&mut rng)
        } else {
            binary_proof(&mut rng)
        };
        inputs.push(if i % 3 == 0 {
            seed
        } else {
            mutate(&mut rng, &seed)
        });
    }
    let dir = std::env::temp_dir().join(format!("slean-init-lrat-{}", std::process::id()));
    std::fs::create_dir_all(&dir).unwrap();
    let mut file = Vec::new();
    for s in &inputs {
        file.extend_from_slice(format!("{}\n", s.len()).as_bytes());
        file.extend_from_slice(s);
    }
    std::fs::write(dir.join("inputs"), &file).unwrap();
    std::fs::write(dir.join("Driver.lean"), DRIVER).unwrap();
    let out = std::process::Command::new(root.join("bin/lean"))
        .args(["--run", "Driver.lean", "inputs"])
        .current_dir(&dir)
        .output()
        .unwrap();
    assert!(
        out.status.success(),
        "lean --run: {}{}",
        String::from_utf8_lossy(&out.stdout),
        String::from_utf8_lossy(&out.stderr)
    );
    let mut answers = Vec::new();
    let mut rest = out.stdout.as_slice();
    while !rest.is_empty() {
        let nl = rest.iter().position(|&b| b == b'\n').unwrap();
        let n: usize = std::str::from_utf8(&rest[..nl]).unwrap().parse().unwrap();
        answers.push(String::from_utf8(rest[nl + 1..nl + 1 + n].to_vec()).unwrap());
        rest = &rest[nl + 1 + n..];
    }
    assert_eq!(answers.len(), inputs.len(), "one answer per input");
    let (mut differ, mut ok) = (0, 0);
    for (i, (input, stock)) in inputs.iter().zip(&answers).enumerate() {
        let ours = port(input);
        ok += usize::from(stock.starts_with("ok "));
        if ours != *stock {
            differ += 1;
            if differ <= 10 {
                eprintln!(
                    "input {i} {:?}\n  stock: {stock}\n  port:  {ours}",
                    String::from_utf8_lossy(input)
                );
            }
        }
    }
    eprintln!(
        "{} inputs ({ok} parsed), {differ} answered differently",
        inputs.len()
    );
    assert_eq!(differ, 0);
    let _ = std::fs::remove_dir_all(&dir);
}
