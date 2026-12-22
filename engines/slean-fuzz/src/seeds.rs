//! Well-formed inputs for the targets, written by slean's own writers (and Lean's) so that a
//! mutation starts from what a reader really meets: two small modules compiled by the toolchain's
//! `lean` (one with no imports, so that its closure is itself; one with big numbers, strings,
//! arrays, floats and derived instances), and from them region archives; and JSON and REPL
//! texts.

use std::path::{Path, PathBuf};

/// A module with no imports: its closure is itself.
pub const TINY: &str = r#"prelude
inductive FuzzNat where
  | zero
  | succ (n : FuzzNat)
inductive FuzzTree where
  | leaf
  | node (left : FuzzTree) (value : FuzzNat) (right : FuzzTree)
structure FuzzPair where
  fst : FuzzNat
  snd : FuzzTree
def FuzzNat.two : FuzzNat := .succ (.succ .zero)
def fuzzTree : FuzzTree := .node .leaf FuzzNat.two (.node .leaf .zero .leaf)
def fuzzPair : FuzzPair := ⟨FuzzNat.two, fuzzTree⟩
def fuzzSnd (p : FuzzPair) : FuzzTree := p.snd
"#;

/// A module whose region holds big numbers (GMP-style limbs), strings, arrays, a float and the
/// declarations a `deriving` adds.
pub const BIG: &str = r#"import Init.Data.Float
def fuzzBig : Nat := 123456789012345678901234567890123456789
def fuzzNeg : Int := -98765432109876543210987654321
def fuzzStr : String := "héllo, wörld — ∀ x, x = x 🎉"
def fuzzArr : Array Nat := #[1, 2, 3, 18446744073709551616]
def fuzzFloat : Float := 3.25
structure FuzzS where
  a : Nat
  b : String
  deriving Repr
theorem fuzzThm (n : Nat) : n + 0 = n := rfl
"#;

/// The modules [`TINY`] and [`BIG`], compiled by the `lean` of the toolchain at `sysroot` into
/// `dir`: their directory, holding `FuzzTiny.olean` and `FuzzBig.olean` (and their `.ilean`).
pub fn compile(sysroot: &Path, dir: &Path) -> Result<PathBuf, String> {
    std::fs::create_dir_all(dir).map_err(|e| format!("{}: {e}", dir.display()))?;
    let lean = sysroot.join("bin").join("lean");
    let jobs: Vec<_> = [("FuzzTiny", TINY), ("FuzzBig", BIG)]
        .into_iter()
        .map(|(m, src)| {
            let (lean, dir) = (lean.clone(), dir.to_path_buf());
            std::thread::spawn(move || -> Result<(), String> {
                let file = dir.join(format!("{m}.lean"));
                std::fs::write(&file, src).map_err(|e| e.to_string())?;
                let out = std::process::Command::new(&lean)
                    .arg("-o")
                    .arg(format!("{m}.olean"))
                    .arg("-i")
                    .arg(format!("{m}.ilean"))
                    .arg(format!("{m}.lean"))
                    .current_dir(&dir)
                    .output()
                    .map_err(|e| format!("{}: {e}", lean.display()))?;
                if !out.status.success() {
                    return Err(format!(
                        "lean {m}.lean: {}{}",
                        String::from_utf8_lossy(&out.stdout),
                        String::from_utf8_lossy(&out.stderr)
                    ));
                }
                Ok(())
            })
        })
        .collect();
    for j in jobs {
        j.join()
            .map_err(|_| "a compile thread panicked".to_string())??;
    }
    Ok(dir.to_path_buf())
}

fn read(p: &Path) -> Result<Vec<u8>, String> {
    std::fs::read(p).map_err(|e| format!("{}: {e}", p.display()))
}

/// `.olean` files: the two compiled modules and two of the toolchain's (`lib` is its
/// `lib/lean`).
pub fn oleans(modules: &Path, lib: &Path) -> Result<Vec<Vec<u8>>, String> {
    Ok(vec![
        read(&modules.join("FuzzTiny.olean"))?,
        read(&modules.join("FuzzBig.olean"))?,
        read(&lib.join("Init/Data/Ord.olean"))?,
        read(&lib.join("Init/Data/Char/Basic.olean"))?,
    ])
}

/// A region archive of a directory holding the compiled modules and a module of the toolchain
/// (`slean_olean::archive::build`).
pub fn archives(modules: &Path, lib: &Path, scratch: &Path) -> Result<Vec<Vec<u8>>, String> {
    use slean_olean::archive;
    let d = scratch.join("archive");
    let _ = std::fs::remove_dir_all(&d);
    std::fs::create_dir_all(d.join("Init/Data")).map_err(|e| e.to_string())?;
    let files = [
        (modules.join("FuzzTiny.olean"), "FuzzTiny.olean"),
        (modules.join("FuzzBig.olean"), "FuzzBig.olean"),
        (lib.join("Init/Data/Ord.olean"), "Init/Data/Ord.olean"),
    ];
    for (from, to) in &files {
        std::fs::copy(from, d.join(to)).map_err(|e| format!("{}: {e}", from.display()))?;
    }
    archive::build(&d)?;
    Ok(vec![read(&d.join(archive::FILE_NAME))?])
}

/// `.slean` module packs of the compiled modules, as slean's writer makes them
/// (`slean_pack::adapter::module_pack`), each with its module's `.ilean` section and a C one.
pub fn packs(modules: &Path) -> Result<Vec<Vec<u8>>, String> {
    use slean_olean::image::{Image, Part};
    ["FuzzTiny", "FuzzBig"]
        .into_iter()
        .map(|m| {
            let olean = read(&modules.join(format!("{m}.olean")))?;
            let ilean = read(&modules.join(format!("{m}.ilean")))?;
            let part = Part::from_vec(format!("{m}.olean").into(), olean)
                .map_err(|e| format!("{m}.olean: {e}"))?;
            let img = Image::from_parts(vec![part]).map_err(|e| format!("{m}.olean: {e}"))?;
            let extra = vec![
                slean_pack::ilean::module_section(m, &ilean),
                slean_pack::c_text::section(b"#include <lean/lean.h>\n")?,
            ];
            slean_pack::adapter::module_pack(m, &img, None, extra).map_err(|e| format!("{m}: {e}"))
        })
        .collect()
}

/// JSON texts: a language server's messages and REPL commands.
pub fn json() -> Vec<Vec<u8>> {
    [
        r#"{"jsonrpc":"2.0","id":0,"method":"initialize","params":{"processId":null,"rootUri":"file:///tmp","capabilities":{"textDocument":{"hover":{"contentFormat":["markdown","plaintext"]}}},"initializationOptions":{"editDelay":200}}}"#,
        r#"{"jsonrpc":"2.0","method":"textDocument/didChange","params":{"textDocument":{"uri":"file:///tmp/A.lean","version":3},"contentChanges":[{"range":{"start":{"line":4,"character":2},"end":{"line":4,"character":9}},"text":"simp [h₁, \u00e9]\n"}]}}"#,
        r#"{"jsonrpc":"2.0","id":7,"result":[{"label":"Nat.add","kind":3,"data":[1e-3,-0.5,12345678901234567890123,true,false,null]}],"error":null}"#,
        r#"{"cmd": "theorem foo (n : Nat) : n + 0 = n := by\n  sorry", "env": 0, "allTactics": true}"#,
        r#"{"tactic": "exact rfl", "proofState": 0}"#,
        r#"{"pickleTo": "env.olean", "env": 1}"#,
        r#"[[[[{"a":[{"b":{"c":[1,2,{"d":"\ud83d\ude00"}]}}]}]]]]"#,
    ]
    .iter()
    .map(|s| s.as_bytes().to_vec())
    .collect()
}

/// REPL sessions: commands, proof steps, pickles and slean's batches, each query ended by a
/// blank line.
pub fn repl() -> Vec<Vec<u8>> {
    [
        "{\"cmd\": \"def f := 2\"}\n\n{\"cmd\": \"example : f = 2 := rfl\", \"env\": 0}\n\n",
        "{\"cmd\": \"theorem t (n : Nat) : n = n := by\\n  sorry\", \"allTactics\": true}\n\n{\"tactic\": \"rfl\", \"proofState\": 0}\n\n",
        "{\"pickleTo\": \"p.olean\", \"env\": 0}\n\n{\"unpickleEnvFrom\": \"p.olean\"}\n\n",
        "{\"path\": \"A.lean\", \"allTactics\": false}\n\n",
        "{\"slean\": {\"commands\": [\"def a := 1\", \"def b := a\"], \"timeoutMs\": 1000}}\n\n",
        "{\"slean\": {\"tactics\": [\"simp\", \"omega\"]}, \"proofState\": 3}\n\n",
    ]
    .iter()
    .map(|s| s.as_bytes().to_vec())
    .collect()
}

/// Language server input: the JSON seeds that are JSON-RPC messages, each framed with its
/// `Content-Length` (one with a `Content-Type` too), and all of them in one input.
pub fn lsp() -> Vec<Vec<u8>> {
    let frame = |body: &[u8], extra: &str| {
        let mut v = format!("Content-Length: {}\r\n{extra}\r\n", body.len()).into_bytes();
        v.extend_from_slice(body);
        v
    };
    let messages: Vec<Vec<u8>> = json().into_iter().take(3).collect();
    let mut out: Vec<Vec<u8>> = messages.iter().map(|m| frame(m, "")).collect();
    out.push(frame(
        &messages[0],
        "Content-Type: application/vscode-jsonrpc; charset=utf-8\r\n",
    ));
    out.push(out.iter().flatten().copied().collect());
    out
}
