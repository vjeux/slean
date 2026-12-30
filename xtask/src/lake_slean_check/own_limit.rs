//! Step 180 (spec 031 FR149): how many files a program may have open that `lake` starts: as many as `lake` itself was started with, as with stock Lake, whatever `lake` allows itself. Asked of
//! each kind of program: a command of `lake env`, a program of `lake exe` and what that one starts, what a module starts while it's built, and the C compiler with the linker. (GNU's `ld` keeps
//! an eighth of the limit open at once. With `lake`'s own 65,536 it took three times as long for a program over Mathlib: big-numbers, Dec 30, 2026.)

use super::left_tasks::run;
use super::write;
use std::path::Path;
use std::time::Duration;

/// The limit that `lake` is started with, one that no system gives by itself.
const LIMIT: &str = "777";
/// What says it: a shell's own word for it.
const ASKS: &str = "def limit : IO String := return (← IO.Process.run { cmd := \"sh\", args := #[\"-c\", \"ulimit -n\"] }).trimAscii.toString";

/// What's wrong with the programs that `lake` starts in `ws`.
pub(super) fn wrong(ws: &Path, lake: &Path, sysroot: (&str, &str)) -> Result<Vec<String>, String> {
    write(
        &ws.join("lakefile.toml"),
        "name = \"own\"\ndefaultTargets = [\"Asks\"]\n\n[[lean_lib]]\nname = \"Asks\"\n\n[[lean_exe]]\nname = \"says\"\nroot = \"Says\"\n",
    )?;
    let asks = format!("{ASKS}\n#eval return s!\"a module's: {{← limit}}\"\n");
    write(&ws.join("Asks.lean"), &asks)?;
    let says = "import Asks\ndef main : IO Unit := do IO.println s!\"a program's: {← limit}\"\n";
    write(&ws.join("Says.lean"), says)?;
    // (each time that it's called it says so in a file, and goes on as the host's compiler)
    let cc = ws.join("cc.sh");
    let told = ws.join("told.txt");
    let script = format!(
        "#!/bin/sh\nulimit -n >> '{}'\nexec cc \"$@\"\n",
        told.display()
    );
    write(&cc, &script)?;
    let runs = std::os::unix::fs::PermissionsExt::from_mode(0o755);
    std::fs::set_permissions(&cc, runs).map_err(|e| format!("{}: {e}", cc.display()))?;
    let (cc, lake) = (cc.to_string_lossy(), lake.to_string_lossy());
    let started = format!("ulimit -Sn {LIMIT}; exec \"$@\"");
    let env = [sysroot, ("LEAN_CC", &cc)];
    let mut wrong = Vec::new();
    for (args, says) in [
        (&["build"][..], "a module's: "),
        (&["exe", "says"], "a program's: "),
        (
            &["env", "sh", "-c", "echo \"a command's: $(ulimit -n)\""],
            "a command's: ",
        ),
    ] {
        let all = [&["-c", &started, "sh", &lake], args].concat();
        let (code, out) = run(
            ws,
            &ws.join("log.txt"),
            Path::new("sh"),
            &all,
            &env,
            Duration::from_secs(300),
        )?;
        if code != Some(0) || !out.contains(&format!("{says}{LIMIT}")) {
            wrong.push(format!(
                "lake {}: exit {code:?}, without `{says}{LIMIT}`:\n{out}",
                args.join(" ")
            ));
        }
    }
    let told = std::fs::read_to_string(&told).unwrap_or_default();
    if told.is_empty() || told.lines().any(|limit| limit != LIMIT) {
        wrong.push(format!("the C compiler and the linker were started with these limits, not with {LIMIT}: {told:?}"));
    }
    Ok(wrong)
}
