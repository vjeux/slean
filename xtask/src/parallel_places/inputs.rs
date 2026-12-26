//! The inputs of `cargo xtask parallel-places` (spec 010 FR105), written as they are asked for: the same on every machine, and none
//! from elsewhere.

use std::fmt::Write as _;
use std::path::Path;

/// Writes all inputs into `dir`: Lean's files, and packages in directories of their own.
pub fn write(dir: &Path) -> Result<(), String> {
    let put = |name: &str, text: &str| {
        let at = dir.join(name);
        let fail = |e: std::io::Error| format!("{}: {e}", at.display());
        // (one that's there already keeps its time: a build of it is up to date)
        if std::fs::read(&at).is_ok_and(|t| t == text.as_bytes()) {
            return Ok(());
        }
        std::fs::create_dir_all(at.parent().unwrap_or(dir)).map_err(fail)?;
        std::fs::write(&at, text).map_err(fail)
    };
    for (name, text) in files() {
        put(&format!("{name}.lean"), &text)?;
    }
    for (name, files) in packages() {
        for (file, text) in files {
            put(&format!("{name}/{file}"), &text)?;
        }
    }
    Ok(())
}

/// `n` lines, each made of its number.
fn lines(n: usize, line: impl Fn(usize) -> String) -> String {
    (0..n).map(|i| line(i) + "\n").collect()
}

fn files() -> Vec<(&'static str, String)> {
    let of = |s: &str| s.to_string();
    vec![
        ("empty", of("")),
        ("import_lean", of("import Lean\n")),
        ("import_mathlib", of("import Mathlib\n")),
        ("import_basic", of("import Mathlib.Order.Basic\n")),
        ("theorems", checks() + &separate()),
        ("one_check", checks() + &together()),
        ("small_theorems", small_theorems()),
        ("decided", decided(0, 1000)),
        ("small_checks", small_checks()),
        ("proofs", proofs()),
        ("definitions", definitions()),
        (
            "library_search",
            of("import Lean
example (a b c : Nat) (h : a ∣ b) (h' : b ∣ c) : a ∣ c := by exact?
example (a b : Nat) (h : a ≤ b) : a < b + 1 := by exact?
example (xs ys : List Nat) (h : xs.Perm ys) : xs.length = ys.length := by exact?
"),
        ),
        (
            "library_search_small",
            of("import Lean\nexample (p q : Prop) (h : p ∧ q) (h' : p) : p := by exact?\n"),
        ),
        ("tasks", tasks()),
        ("small_tasks", small_tasks()),
        ("one_loop", one_loop()),
        (
            "runs_once",
            lines(300, |i| format!("def f{i} (n : Nat) : Nat := n * {i} + 1"))
                + &format!(
                    "def main : IO Unit := IO.println s!\"{{[{}].sum}}\"\n",
                    (0..300)
                        .map(|i| format!("f{i} {i}"))
                        .collect::<Vec<_>>()
                        .join(", ")
                ),
        ),
        ("tables", tables()),
        (
            "sat",
            of(
                "import Std.Tactic.BVDecide\nset_option maxHeartbeats 0 in\n\
                theorem commutes (a b : BitVec 9) : a * b = b * a := by bv_decide (config := { timeout := 1200 })\n",
            ),
        ),
        (
            "small_sat",
            of("import Std.Tactic.BVDecide\n")
                + &lines(150, |i| {
                    let mask = i * 7919 % 65536;
                    format!(
                        "theorem masked{i} (a b : BitVec 32) (h : a &&& {mask}#32 = b) : b &&& ~~~{mask}#32 = 0#32 := by bv_decide"
                    )
                }),
        ),
    ]
}

/// A check that takes the kernel about 20 ms for each step: determinants of matrices of small integers (GitHub #37's).
fn checks() -> String {
    "def det2 (a b c d : Int) : Int := a * d - b * c
def det3 (a00 a01 a02 a10 a11 a12 a20 a21 a22 : Int) : Int :=
  a00 * det2 a11 a12 a21 a22 - a01 * det2 a10 a12 a20 a22 + a02 * det2 a10 a11 a20 a21
def det4 (g : Nat → Nat → Int) (r0 r1 r2 r3 c0 c1 c2 c3 : Nat) : Int :=
  g r0 c0 * det3 (g r1 c1) (g r1 c2) (g r1 c3) (g r2 c1) (g r2 c2) (g r2 c3) (g r3 c1) (g r3 c2) (g r3 c3)
  - g r0 c1 * det3 (g r1 c0) (g r1 c2) (g r1 c3) (g r2 c0) (g r2 c2) (g r2 c3) (g r3 c0) (g r3 c2) (g r3 c3)
  + g r0 c2 * det3 (g r1 c0) (g r1 c1) (g r1 c3) (g r2 c0) (g r2 c1) (g r2 c3) (g r3 c0) (g r3 c1) (g r3 c3)
  - g r0 c3 * det3 (g r1 c0) (g r1 c1) (g r1 c2) (g r2 c0) (g r2 c1) (g r2 c2) (g r3 c0) (g r3 c1) (g r3 c2)
def entry (seed : Int) (i j : Nat) : Int :=
  if i == j then 12 + (seed % 7) + (i : Int) else ((seed + (i : Int) + 2 * (j : Int)) % 3) - 1
def batch (seed : Int) : Nat → Bool
  | 0 => true
  | n + 1 => let g := entry (seed + (n : Int)); det4 g 0 1 2 3 0 1 2 3 > 0 && batch seed n
"
    .into()
}

fn separate() -> String {
    lines(24, |i| {
        format!(
            "theorem batch{i} : batch {} 60 = true := by decide",
            1 + 60 * i
        )
    })
}

fn together() -> String {
    let parts = (0..24).map(|i| format!("batch {} 60", 1 + 60 * i));
    let parts: Vec<String> = parts.collect();
    format!(
        "theorem batches : ({}) = true := by decide\n",
        parts.join(" && ")
    )
}

/// Theorems that one command adds, as programs that make their own lemmas do.
fn small_theorems() -> String {
    "import Lean
open Lean Meta Elab Command
run_cmd liftTermElabM do
  let yes := mkConst ``Bool.true
  for i in [0:20000] do
    let mut e := yes
    for k in [0:8] do
      let (n, m) := (1000 + i * 7 + k, 11 + k)
      let left := mkApp2 (mkConst ``Nat.mod) (mkRawNatLit n) (mkRawNatLit m)
      e := mkApp2 (mkConst ``and) (mkApp2 (mkConst ``Nat.beq) left (mkRawNatLit (n % m))) e
    addDecl (.thmDecl { name := .mkSimple s!\"parts{i}\", levelParams := [], type := mkApp3 (mkConst ``Eq [1]) (mkConst ``Bool) e yes,
                        value := mkApp2 (mkConst ``Eq.refl [1]) (mkConst ``Bool) yes })
"
    .into()
}

fn small_checks() -> String {
    lines(300, |i| {
        let part = |k: usize| {
            let (n, m) = (1000 + i * 7 + k, 11 + k);
            format!("({n} % {m} == {})", n % m)
        };
        let parts: Vec<String> = (0..8).map(part).collect();
        format!(
            "theorem parts{i} : ({}) = true := by decide",
            parts.join(" && ")
        )
    })
}

/// Theorems that tactics of four kinds find.
fn proofs() -> String {
    lines(400, |i| {
        let (a, b) = (3 + i % 7, 5 + i % 11);
        match i % 4 {
            0 => format!(
                "theorem found{i} (x y z : Int) (h : {a} * x + {b} * y < z) (h' : z < {a} * x + {b} * y + 2) (h'' : x + y = {i}) : \
                 z = {a} * x + {b} * y + 1 ∧ x = {i} - y := by omega"
            ),
            1 => format!(
                "theorem found{i} (xs ys zs : List Nat) : ((xs ++ ys ++ zs).map (· + {i})).length + (zs ++ xs).reverse.length \
                 = 2 * xs.length + ys.length + 2 * zs.length := by simp; omega"
            ),
            2 => format!(
                "theorem found{i} (f : Nat → Nat) (a b c d : Nat) (h1 : f a = b) (h2 : f b = c) (h3 : f c = d) (h4 : a = b ∨ b = c) : \
                 f (f (f a)) = d ∧ (a = b → c = b) ∧ {i} + a = a + {i} := by grind"
            ),
            _ => format!(
                "theorem found{i} (p q r s t : Prop) : ((p ∧ q) ∨ (r ∧ s) ∨ (t ∧ {i} = {i})) → ((p ∨ r ∨ t) ∧ (p ∨ s ∨ t) ∧ (q ∨ r ∨ t) \
                 ∧ (q ∨ s ∨ t)) := by intro h; rcases h with ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩ <;> simp_all"
            ),
        }
    })
}

/// Definitions of which each uses the one before.
fn definitions() -> String {
    "def step0 (n : Nat) : Nat := n + 1\n".to_string()
        + &lines(799, |i| {
            let i = i + 1;
            format!(
                "def step{i} (n : Nat) : Nat := if n % 2 = 0 then step{} (n / 2) + {i} else match n with | 0 => {i} | m + 1 => step{} m",
                i - 1,
                i - 1
            )
        })
}

/// `n` facts, each proved by `decide +kernel`, which adds its theorem at once: Lean waits there until all that came before is checked.
fn decided(module: usize, n: usize) -> String {
    let holds = "def holds (n k : Nat) : Bool := (List.range (n % 60 + 40)).all fun i => (i * k + n) % 7 != 9\n";
    let fact = |i: usize| {
        let (n, k) = (module * 1000 + i, i % 11 + 1);
        format!("theorem t{i} : holds {n} {k} = true := by decide +kernel")
    };
    format!(
        "namespace M{module}\n{holds}{}end M{module}\n",
        lines(n, fact)
    )
}

/// Tasks whose work is one function of the runtime's, called some hundred times: how quick somebody's interpreter is has no part in it.
fn tasks() -> String {
    "@[noinline] def piece (s : String) (i : Nat) : UInt64 := hash s + i.toUInt64
partial def work (s : String) (n : Nat) (sum : UInt64) : UInt64 :=
  if n == 0 then sum else work s (n - 1) (sum + piece s n)
def main : IO Unit := do
  let tasks := (List.range 256).map fun i => Task.spawn fun _ => work (\"\".pushn (Char.ofNat (97 + i % 26)) 500000) 400 0
  IO.println s!\"{tasks.foldl (fun sum t => sum + t.get) 0}\"
"
    .into()
}

fn small_tasks() -> String {
    "def chain (n : Nat) : Nat := Id.run do
  let mut last := Task.pure 0
  for i in [0:n] do last := last.map (· + i % 7)
  return last.get
def crowd (n : Nat) : Nat :=
  ((List.range n).map fun i => Task.spawn fun _ => i % 5).foldl (fun a t => a + t.get) 0
def tree : Nat → Task Nat
  | 0 => Task.spawn fun _ => 1
  | n + 1 => (tree n).bind fun a => (tree n).map (a + ·)
def main : IO Unit := IO.println s!\"{chain 150000} {crowd 150000} {(tree 16).get}\"
"
    .into()
}

/// Tasks that all run one loop, which `lean --run` interprets until it's hot.
fn one_loop() -> String {
    "def work (n : Nat) : Nat := Id.run do
  let mut x := n
  for i in [0:4000000] do x := (x * 31 + i) % 1000003
  return x
def main : IO Unit := do
  let tasks := (List.range 256).map fun i => Task.spawn fun _ => work i
  IO.println s!\"{tasks.foldl (fun a t => (a + t.get) % 1000003) 0}\"
"
    .into()
}

/// Constants that nothing is worked out for: what's left is to write them.
fn tables() -> String {
    "import Lean
open Lean Meta Elab Command
run_cmd liftTermElabM do
  let nat := mkConst ``Nat
  for i in [0:1500] do
    let mut e := mkApp (mkConst ``List.nil [0]) nat
    for k in [0:400] do e := mkApp3 (mkConst ``List.cons [0]) nat (mkRawNatLit (i * 1000 + k)) e
    addDecl (.defnDecl { name := .mkSimple s!\"table{i}\", levelParams := [], type := mkApp (mkConst ``List [0]) nat, value := e,
                         hints := .abbrev, safety := .safe })
"
    .into()
}

/// A package's name, and its files with their texts.
type Package = (&'static str, Vec<(String, String)>);

fn packages() -> Vec<Package> {
    let library = |name: &str, root: String| {
        let config = format!(
            "name = \"{name}\"\ndefaultTargets = [\"All\"]\n\n[[lean_lib]]\nname = \"All\"\n"
        );
        vec![
            ("lakefile.toml".to_string(), config),
            ("All.lean".to_string(), root),
        ]
    };
    let program = |name: &str, main: String| {
        let config = format!(
            "name = \"{name}\"\ndefaultTargets = [\"main\"]\n\n[[lean_lib]]\nname = \"Many\"\n\n[[lean_exe]]\nname = \"main\"\nroot = \"Main\"\n"
        );
        vec![
            ("lakefile.toml".to_string(), config),
            ("Main.lean".to_string(), main),
        ]
    };
    let module = |i: usize| {
        lines(30, |k| {
            format!(
                "def f{i}_{k} (n : Nat) : Nat := if n = {k} then {i} else n * {k} + {i}\n\
                 theorem f{i}_{k}_at : f{i}_{k} {k} = {i} := by simp [f{i}_{k}]\n\
                 theorem g{i}_{k} (a b : Nat) (h : a < b) : a + {k} < b + {} := by omega",
                k + 1
            )
        })
    };
    let mut wide = library("wide", lines(300, |i| format!("import All.M{i}")));
    wide.extend((0..300).map(|i| (format!("All/M{i}.lean"), module(i))));
    let mut chain = library("chain", "import All.M39\n".into());
    chain.extend((0..40).map(|i| {
        let import = match i {
            0 => String::new(),
            _ => format!("import All.M{}\n", i - 1),
        };
        (format!("All/M{i}.lean"), import + &module(i))
    }));
    // (the shape of a project of 356,344 modules, a thousandth: layer upon layer, wide below and narrow above, most of the imports out of the
    // layer before, two in the median and six in a tenth of the modules)
    let layers: Vec<std::ops::Range<usize>> = (0..30)
        .scan(0, |from, k| {
            let layer = *from..*from + 45 - k;
            *from = layer.end;
            Some(layer)
        })
        .collect();
    let all = layers.last().map_or(0, |l| l.end);
    let mut web = library("web", lines(all, |i| format!("import All.M{i}")));
    for (k, layer) in layers.iter().enumerate() {
        for i in layer.clone() {
            let below = |n: usize| match k {
                0 => None,
                _ => Some(&layers[k - 1 - (n * 2).min(k - 1) * (n % 2)])
                    .map(|l| l.start + (i * 31 + n * 17) % l.len()),
            };
            let from: std::collections::BTreeSet<usize> =
                (0..[2, 1, 2, 3, 2, 6][i % 6]).filter_map(below).collect();
            let imports: String = from.iter().map(|j| format!("import All.M{j}\n")).collect();
            web.push((
                format!("All/M{i}.lean"),
                format!("import Lean\n{imports}{}", module(i)),
            ));
        }
    }
    let mut laws = library("laws", lines(100, |i| format!("import All.M{i}")));
    laws.extend((0..100).map(|i| (format!("All/M{i}.lean"), decided(i, 200))));
    let mut alike = library("alike", lines(200, |i| format!("import All.M{i}")));
    alike.extend((0..200).map(|i| {
        (
            format!("All/M{i}.lean"),
            format!("import Lean\n{}", module(i)),
        )
    }));
    let mut functions = "namespace Many\n".to_string();
    for i in 0..600 {
        let _ = writeln!(
            functions,
            "@[noinline] def f{i} (xs : List Nat) (s : String) (n : Nat) : Except String (List Nat × String) := do
  let mut out := s
  let mut acc := #[]
  for x in xs do
    if x % {} = 0 then out := out ++ toString (x + {i}) else acc := acc.push (x * n + {i})
    if acc.size > 100 then throw s!\"{i}: {{acc.size}} {{out}}\"
  match xs, out.length with
  | [], 0 => return ([], \"none\")
  | x :: _, l + 1 => return (acc.toList.map (· + l + x), out)
  | _, _ => return (acc.toList, out)",
            2 + i % 9
        );
    }
    let all: Vec<String> = (0..600).map(|i| format!("f{i}")).collect();
    let _ = writeln!(
        functions,
        "def all : Array (List Nat → String → Nat → Except String (List Nat × String)) := #[{}]\nend Many",
        all.join(", ")
    );
    let main = "import Many\ndef main (args : List String) : IO Unit := do
  let mut n := args.length
  for f in Many.all do
    match f [1, 2, 3, n] \"x\" n with
    | .ok (l, s) => n := (n + l.length + s.length) % 1009
    | .error e => n := e.length
  IO.println s!\"{n}\"\n";
    let mut one_big_module = program("one_big_module", main.into());
    one_big_module.push(("Many.lean".into(), functions));
    let mut hello = program(
        "hello",
        "def main : IO Unit := IO.println \"hello\"\n".into(),
    );
    hello.push(("Many.lean".into(), String::new()));
    let mut own_pieces = program("own_pieces", super::own::LEAN.into());
    own_pieces.push(("Many.lean".into(), String::new()));
    let mut web_server = program("web_server", super::server::LEAN.into());
    web_server.push(("Many.lean".into(), String::new()));
    vec![
        ("wide", wide),
        ("chain", chain),
        ("web", web),
        ("alike", alike),
        ("laws", laws),
        ("one_big_module", one_big_module),
        ("hello", hello),
        ("own_pieces", own_pieces),
        ("web_server", web_server),
    ]
}
