//! Step 105 (spec 044 FR10): modules whose `lean` ends in the middle (a stack that overflows, a call of a
//! function nobody defined, a size no machine has), beside healthy ones, as in stock Lean's build: each
//! fails alone, with its exit code.

use std::path::Path;
use std::process::Command;

const MODULES: &[(&str, &str)] = &[
    (
        "Deep",
        "partial def deep (n : Nat) : Nat := 1 + deep (n + 1)\n#eval deep 0\n",
    ),
    (
        "Size",
        "@[noinline] def size (n : Nat) : Nat := (ByteArray.emptyWithCapacity (1 <<< n)).size\n#eval size 60\n",
    ),
    (
        "Extern",
        "@[extern \"no_such_function\"] def f0 (a b : @& Nat) : Nat := a * b\ndef once (n : Nat) : Nat := f0 n 10\ndef often (n : Nat) : Nat := Id.run do\n  let mut s := 0\n  for i in [0:n] do s := s + i % 7\n  return s + f0 n 10\n",
    ),
    (
        "Elab",
        "import Lean\nimport X.Extern\nopen Lean Elab Term\nelab \"once_value\" : term => return mkNatLit (once 2)\nelab \"often_value\" : term => return mkNatLit (often 300000)\n",
    ),
    // called by the interpreter, then by a loop that is compiled while it runs
    ("Once", "import X.Elab\ndef w : Nat := once_value\n"),
    ("Often", "import X.Elab\ndef w : Nat := often_value\n"),
];

/// What `lake build` gives: its exit code, and each module that failed with the code its `lean` ended with.
fn build(dir: &Path, lake: &Path, env: &[(&str, &str)]) -> Result<String, String> {
    super::write(
        &dir.join("lakefile.toml"),
        "name = \"x\"\ndefaultTargets = [\"X\"]\n\n[[lean_lib]]\nname = \"X\"\nglobs = [\"X.+\"]\n",
    )?;
    for (name, text) in MODULES {
        super::write(&dir.join(format!("X/{name}.lean")), text)?;
    }
    for i in 0..8 {
        let text = format!("import Lean\ntheorem h : {i} = {i} := rfl\n#eval IO.sleep 300\n");
        super::write(&dir.join(format!("X/Healthy{i}.lean")), &text)?;
    }
    let out = Command::new(lake)
        .arg("build")
        .current_dir(dir)
        .env("SLEAN_CDN", "0")
        .envs(env.iter().copied())
        .output()
        .map_err(|e| format!("{}: {e}", lake.display()))?;
    let text = String::from_utf8_lossy(&out.stdout).into_owned();
    let mut ends = Vec::new();
    let mut module = "";
    for l in text.lines() {
        // `✖ [3/20] Building X.Deep (2s)`
        if let Some((_, building)) = l.split_once("] Building ") {
            module = building.split(' ').next().unwrap_or_default();
        } else if let Some(code) = l.strip_prefix("error: Lean exited with code ") {
            ends.push(format!("{module} with {code}"));
        }
    }
    ends.sort_unstable();
    Ok(format!(
        "exit {:?}; failed: {}",
        out.status.code(),
        ends.join(", ")
    ))
}

/// What differs from stock Lean's Lake, whose modules have a process each.
pub(super) fn wrong(
    scratch: &Path,
    lake: &Path,
    sysroot: (&str, &str),
) -> Result<Vec<String>, String> {
    let _ = std::fs::remove_dir_all(scratch);
    let right = build(&scratch.join("stock"), &super::reference_lake()?, &[])?;
    let mut wrong = Vec::new();
    for (name, threads) in [("slean", None), ("one-thread", Some("1"))] {
        let mut env = vec![sysroot];
        env.extend(threads.map(|n| ("LEAN_NUM_THREADS", n)));
        let own = build(&scratch.join(name), lake, &env)?;
        if own != right {
            wrong.push(format!("{name}: {own}; stock Lean: {right}"));
        }
    }
    Ok(wrong)
}
