//! spec 002 FR29, spec 028 FR9: slean-init's ports of Std/Sat/AIG/CNF.lean (`toCNF`, `toCNF'`,
//! `toCNF.State.empty`) and of `AIG.toGraphviz` (Std/Sat/AIG/Basic.lean) answer as stock Lean
//! v4.37.0's compiled code does on AIGs that Lean's own cached builders make (atoms, and gates,
//! XORs, equivalences, ors and if-then-elses of earlier nodes, so that `detectIte` meets its four
//! shapes and misses): the same clauses in the same order, the same marks after a second entry
//! (`toCNF'` from a state that already holds the first), and the same Graphviz text (the visited
//! set's order included). Stock Lean (spec 004 FR71) builds every AIG and
//! prints its nodes and its answers in one `lean --run`; `SLEAN_INIT_CASES=N` builds N AIGs.

use lean_obj::closure::Closure;
use lean_obj::{LArray, LByteArray, LString, Nat, Obj, Value};
use lean_types::BoxedApi;
use lean_types::init::prelude::Hashable;
use lean_types::lean_std::sat::aig::basic::{
    AIG, AIGApi, Decl, DeclApi, Entrypoint, EntrypointApi, Fanin, Ref, RefApi,
};
use lean_types::lean_std::sat::aig::cnf::{CacheApi, StateApi};
use lean_types::lean_std::sat::cnf::basic::{CNF, CNFApi, ClauseApi};
use slean_init::sat::lean_std::sat::aig::{basic::to_graphviz, cnf};

/// Builds an AIG per input line with Lean's cached builders, from operations on earlier nodes'
/// references (`a v`: an atom; `g|x|b|o|i ...`: and, xor, beq, or, ite of references `node:inv`),
/// then prints, per AIG: its declarations, `toCNF` of the last two entries, the state's clauses and
/// marks after `toCNF'` of both (the second from the first's state), and `toGraphviz` of the last.
const DRIVER: &str = r#"import Std.Sat.AIG
open Std.Sat Std.Sat.AIG

def mkRef (aig : AIG Nat) (g : Nat) (inv : Bool) : Ref aig := ⟨g, inv, sorry⟩

def parseRef (aig : AIG Nat) (refs : Array (Nat × Bool)) (s : String) : Ref aig :=
  match s.splitOn ":" with
  | [k, i] =>
    let (g, inv) := refs[k.toNat! % refs.size]!
    mkRef aig g (inv ^^ (i == "1"))
  | _ => mkRef aig 0 false

def showClauses (c : CNF Nat) : String :=
  " ".intercalate (c.clauses.toList.map fun cl =>
    ",".intercalate ((List.range cl.atoms.size).map fun i =>
      s!"{cl.atoms[i]!}{if cl.polarities.get! i == 1 then "+" else "-"}"))

def showDecls (aig : AIG Nat) : String :=
  " ".intercalate (aig.decls.toList.map fun
    | .false => "F"
    | .atom v => s!"A{v}"
    | .gate l r => s!"G{l.val}:{r.val}")

def build (line : String) : Option (Σ aig : AIG Nat, Ref aig × Ref aig) := Id.run do
  let mut aig : AIG Nat := AIG.empty
  let mut refs : Array (Nat × Bool) := #[(0, false)]
  for op in line.splitOn ";" do
    let ws := op.splitOn " "
    let e : Entrypoint Nat ← match ws with
      | ["a", v] => pure (aig.mkAtomCached v.toNat!)
      | ["g", x, y] => pure (aig.mkGateCached ⟨parseRef aig refs x, parseRef aig refs y⟩)
      | ["x", x, y] => pure (aig.mkXorCached ⟨parseRef aig refs x, parseRef aig refs y⟩)
      | ["b", x, y] => pure (aig.mkBEqCached ⟨parseRef aig refs x, parseRef aig refs y⟩)
      | ["o", x, y] => pure (aig.mkOrCached ⟨parseRef aig refs x, parseRef aig refs y⟩)
      | ["i", c, t, f] => pure (aig.mkIfCached ⟨parseRef aig refs c, parseRef aig refs t, parseRef aig refs f⟩)
      | _ => return none
    aig := e.aig
    refs := refs.push (e.ref.gate, e.ref.invert)
  let (g1, i1) := refs[refs.size - 1]!
  let (g2, i2) := refs[refs.size / 2]!
  return some ⟨aig, mkRef aig g1 i1, mkRef aig g2 i2⟩

def main (args : List String) : IO Unit := do
  let input ← IO.FS.readFile args[0]!
  let out ← IO.getStdout
  for line in input.splitOn "\n" do
    if line.isEmpty then continue
    match build line with
    | none => out.putStrLn "bad"
    | some ⟨aig, r1, r2⟩ =>
      let e1 : Entrypoint Nat := ⟨aig, r1⟩
      let e2 : Entrypoint Nat := ⟨aig, r2⟩
      let s := toCNF' e1 (toCNF.State.empty aig)
      let s := toCNF' (⟨aig, r2⟩ : Entrypoint Nat) s
      let marks := String.ofList (s.cache.marks.toList.map fun b => if b then '1' else '0')
      out.putStrLn s!"{showDecls aig}|{r1.gate}:{r1.invert}|{r2.gate}:{r2.invert}|{showClauses (toCNF e1)}|{showClauses (toCNF e2)}|{showClauses s.cnf}|{marks}|{toGraphviz e1}"
"#;

<<<<<<< branch
fn sysroot() -> Option<PathBuf> {
    let Some(root) = std::env::var_os("LEAN_SYSROOT").map(PathBuf::from) else {
        eprintln!("skipped: no LEAN_SYSROOT (Lean v4.37.0's toolchain)");
        return None;
    };
    let out = std::process::Command::new(root.join("bin/lean"))
        .arg("--version")
        .output()
        .ok()?;
    if !String::from_utf8_lossy(&out.stdout).contains("version 4.37.0,") {
        eprintln!("skipped: LEAN_SYSROOT is not Lean v4.37.0");
        return None;
    }
    Some(root)
}

||||||| base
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

=======
>>>>>>> main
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

/// A random AIG program: atoms first, then gates of every kind over earlier entries' references.
fn program(rng: &mut Rng) -> String {
    let atoms = 1 + rng.below(5);
    let mut ops: Vec<String> = (0..atoms).map(|v| format!("a {v}")).collect();
    // An operand `k:i` is entry `k`'s reference (0: the constant false), inverted when `i` is 1;
    // the driver resolves it through the references Lean's builders returned.
    let n_ops = rng.below(12);
    let mut entries = atoms + 1;
    for _ in 0..n_ops {
        let pick = |rng: &mut Rng| format!("{}:{}", rng.below(entries), rng.below(2));
        let op = match rng.below(5) {
            0 => format!("g {} {}", pick(rng), pick(rng)),
            1 => format!("x {} {}", pick(rng), pick(rng)),
            2 => format!("b {} {}", pick(rng), pick(rng)),
            3 => format!("o {} {}", pick(rng), pick(rng)),
            _ => format!("i {} {} {}", pick(rng), pick(rng), pick(rng)),
        };
        ops.push(op);
        entries += 1;
    }
    ops.join(";")
}

/// An AIG of the driver's `showDecls` text, its cache an empty map (the ports never read it).
fn aig_of(decls: &str) -> AIG<Obj> {
    let ds: Vec<Decl<Obj>> = decls
        .split(' ')
        .map(|d| match d.as_bytes()[0] {
            b'F' => Decl::r#false(),
            b'A' => Decl::atom(Nat::from_u64(d[1..].parse().unwrap()).into_obj()),
            _ => {
                let (l, r) = d[1..].split_once(':').unwrap();
                Decl::gate(
                    Fanin::from_obj(Nat::from_u64(l.parse().unwrap()).into_obj()),
                    Fanin::from_obj(Nat::from_u64(r.parse().unwrap()).into_obj()),
                )
            }
        })
        .collect();
    AIG::mk(
        LArray::from_vec(ds),
        slean_rt::containers::hash_map::raw::empty(8),
    )
}

fn reference(s: &str) -> Ref<Obj> {
    let (g, inv) = s.split_once(':').unwrap();
    Ref::mk(Nat::from_u64(g.parse().unwrap()), inv == "true")
}

fn show_clauses(c: &CNF<Nat>) -> String {
    c.clauses()
        .iter()
        .map(|cl| {
            let pols = LByteArray::cast_ref(cl.polarities().as_obj())
                .as_slice()
                .to_vec();
            cl.atoms()
                .iter()
                .zip(pols)
                .map(|(a, p)| format!("{a}{}", if p == 1 { "+" } else { "-" }))
                .collect::<Vec<_>>()
                .join(",")
        })
        .collect::<Vec<_>>()
        .join(" ")
}

/// The ports' answers for the driver's AIG and entries, printed as the driver prints Lean's.
fn port(decls: &str, r1: &str, r2: &str) -> String {
    let hashable = Hashable::<Obj>::from_obj(Obj::boxed(0));
    let deq = Obj::boxed(0);
    let aig = aig_of(decls);
    let e1 = Entrypoint::mk(aig.clone(), reference(r1));
    let e2 = Entrypoint::mk(aig.clone(), reference(r2));
    let s = cnf::to_cnf_prime(
        &hashable,
        &deq,
        e1.clone(),
        cnf::empty(&hashable, &deq, &aig),
    );
    let s = cnf::to_cnf_prime(&hashable, &deq, e2.clone(), s);
    let marks: String = s
        .cache()
        .marks()
        .iter()
        .map(|b| if b.get() { '1' } else { '0' })
        .collect();
    let nat_to_string = Closure::from_fn(1, |args| {
        let n = Nat::from_obj(args.into_iter().next().unwrap());
        LString::new(&n.to_string()).into_obj()
    });
    let to_string =
        lean_types::init::data::to_string::basic::ToString::from_obj(nat_to_string.into_obj());
    let gv = to_graphviz(&deq, to_string, &hashable, e1.clone());
    format!(
        "{decls}|{r1}|{r2}|{}|{}|{}|{marks}|{}",
        show_clauses(&cnf::to_cnf(&hashable, &deq, e1)),
        show_clauses(&cnf::to_cnf(&hashable, &deq, e2)),
        show_clauses(s.cnf()),
        gv.as_str()
    )
}

#[test]
fn aig_cnf_and_graphviz_ports_match_lean() {
    let Some(root) = slean_test_env::stock_lean() else {
        return;
    };
    let cases: u64 = std::env::var("SLEAN_INIT_CASES")
        .ok()
        .and_then(|s| s.parse().ok())
        .unwrap_or(400);
    let mut rng = Rng(0xa16_c4f);
    let programs: Vec<String> = (0..cases).map(|_| program(&mut rng)).collect();
    let dir = std::env::temp_dir().join(format!("slean-init-aig-{}", std::process::id()));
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
    assert_eq!(lines.len(), programs.len(), "one answer per AIG");
    let (mut differ, mut ites) = (0, 0);
    for (i, line) in lines.iter().enumerate() {
        assert_ne!(*line, "bad", "program {i} did not parse: {}", programs[i]);
        let parts: Vec<&str> = line.splitn(8, '|').collect();
        let ours = port(parts[0], parts[1], parts[2]);
        ites += usize::from(
            parts[3]
                .split(' ')
                .filter(|c| c.split(',').count() == 3)
                .count()
                >= 4,
        );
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
    eprintln!(
        "{} AIGs ({ites} with 3-literal clause groups), {differ} answered differently",
        lines.len()
    );
    assert_eq!(differ, 0);
    let _ = std::fs::remove_dir_all(&dir);
}
