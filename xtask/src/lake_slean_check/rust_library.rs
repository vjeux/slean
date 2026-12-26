//! Step 160 (spec 035 FR47): a program with a static library of its package's that's written in Rust, as cargo makes one: with Rust's standard
//! library in it, of the version that slean's own runtime has. By the compiler's own linker and by `lld`.

use super::write;
use std::path::Path;
use std::process::Command;

/// A thread, a table, a text and a panic that's caught: each asks for much of the standard library.
const LIBRARY: &str = "\
use std::collections::HashMap;
#[unsafe(no_mangle)]
pub extern \"C\" fn counts(n: u32) -> u32 {
    let of = move || (0..n).map(|k| (k % 7, k)).collect::<HashMap<u32, u32>>();
    std::thread::spawn(of).join().map_or(0, |t| t.len() as u32)
}
#[unsafe(no_mangle)]
pub extern \"C\" fn catches(n: u32) -> u32 {
    let text = format!(\"{n:>5}\");
    let digits = move || text.trim().parse::<u8>().unwrap();
    std::panic::catch_unwind(digits).map_or(1000, u32::from)
}
";

const PROGRAM: &str = "\
@[extern \"counts\"] opaque counts (n : UInt32) : UInt32
@[extern \"catches\"] opaque catches (n : UInt32) : UInt32
def main : IO Unit := do
  IO.println s!\"{counts 5} {counts 100} {catches 255} {catches 256} {(String.ofList ['é', 'b']).utf8ByteSize} {2 ^ 100}\"
";

/// What the program of the package in `d` prints that `lake` builds with `env`, or what the build says.
fn prints(lake: &Path, d: &Path, args: &[String], env: &[(&str, &str)]) -> Result<String, String> {
    let lakefile = format!(
        "name = \"p\"\ndefaultTargets = [\"p\"]\n[[lean_exe]]\nname = \"p\"\nroot = \"Main\"\nmoreLinkArgs = {args:?}\n"
    );
    write(&d.join("lakefile.toml"), &lakefile)?;
    write(&d.join("Main.lean"), PROGRAM)?;
    let of = |mut c: Command| {
        let ran = c.current_dir(d).output();
        let ran = ran.map_err(|e| format!("{c:?}: {e}"))?;
        let said = String::from_utf8_lossy(&[ran.stdout, ran.stderr].concat()).into_owned();
        Ok::<_, String>((ran.status.success(), said))
    };
    let mut build = Command::new(lake);
    let env = env.iter().copied();
    build
        .arg("build")
        .env_remove("LEAN_CC")
        .env_remove("LEAN_SYSROOT")
        .envs(env);
    match of(build)? {
        (true, _) => {}
        (false, said) => return Ok(format!("the build fails:\n{said}")),
    }
    let (_, said) = of(Command::new(d.join(".lake/build/bin/p")))?;
    let prints = |l: &&str| l.starts_with(|c: char| c.is_ascii_digit());
    Ok(said.lines().filter(prints).collect::<Vec<_>>().join("\n"))
}

/// What's wrong with such a program by `lake`, beside stock Lean's.
pub(super) fn wrong(
    scratch: &Path,
    lake: &Path,
    sysroot: (&str, &str),
) -> Result<Vec<String>, String> {
    let _ = std::fs::remove_dir_all(scratch);
    let stocks = super::reference_lake()?;
    write(&scratch.join("library.rs"), LIBRARY)?;
    let library = scratch.join("liblibrary.a");
    let rustc = std::env::var("RUSTC").unwrap_or_else(|_| "rustc".into());
    let mut c = Command::new(&rustc);
    c.args([
        "--edition=2024",
        "--crate-type=staticlib",
        "-Copt-level=1",
        "-o",
    ]);
    c.arg(&library)
        .arg(scratch.join("library.rs"))
        .current_dir(crate::util::repo_root());
    let made = c.output().map_err(|e| format!("{rustc}: {e}"))?;
    if !made.status.success() {
        let said = String::from_utf8_lossy(&made.stderr);
        return Err(format!("{rustc}: {said}"));
    }
    let lld = scratch.join("lld");
    write(&lld.join("a"), "")?;
    crate::util::symlink_any(&stocks.with_file_name("ld.lld"), &lld.join("ld.lld"))
        .map_err(|e| e.to_string())?;
    let library = library.display().to_string();
    let should = prints(&stocks, &scratch.join("stock"), &[library.clone()], &[])?;
    let mut wrong = Vec::new();
    if should != "5 7 255 1000 3 1267650600228229401496703205376" {
        wrong.push(format!("stock Lean's program prints {should:?}"));
    }
    let by_lld = [format!("-B{}", lld.display()), "-fuse-ld=lld".to_string()];
    for (name, more) in [("own-linker", &[][..]), ("by-lld", &by_lld[..])] {
        let args = [&[library.clone()], more].concat();
        let ours = prints(lake, &scratch.join(name), &args, &[sysroot])?;
        if ours != should {
            wrong.push(format!("{name}: {ours}\n  it should be: {should}"));
        }
    }
    Ok(wrong)
}
