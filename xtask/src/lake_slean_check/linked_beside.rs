//! Step 152 (spec 017 FR77): two `lake build`s of one workspace at the same time, as an editor beside a terminal starts them. Each makes what
//! the other one needs too: an object and an archive of C code, and the module's library, which `lean` loads. Its C compiler and archiver
//! write their files in two halves, with a moment between, so that whoever else reads one meanwhile finds the first. (The system's own do so
//! in some microseconds: 9 of 24 times one of the two builds ended with "file too short", and each time something was made again after both.)

use super::{Outcome, write};
use std::path::Path;
use std::process::{Command, Stdio};

/// How often, each time with the second build a little later behind the first one.
const TIMES: u64 = 6;
const LATER_MS: u64 = 150;

const LAKEFILE: &str = r#"import Lake
open Lake DSL System
package two

target c.o pkg : FilePath := do
  let src ← inputTextFile <| pkg.dir / "c.c"
  buildO (pkg.buildDir / "c.o") src #[] #["-fPIC"] "cc" getLeanTrace

target libtwo pkg : FilePath := do
  buildStaticLib (pkg.buildDir / nameToStaticLib "two") #[← c.o.fetch]

lean_lib Dep where
  precompileModules := true
  moreLinkObjs := #[libtwo]

lean_lib Uses
lean_lib More
"#;

/// `tool`, which makes its file `$out` as the system's own does, and then writes it again in two halves.
fn slowly(tool: &str) -> String {
    let out = match tool {
        "ar" => "case $1 in *c*) shift; [ \"$1\" = --thin ] && shift; out=$1 ;; esac",
        _ => "for a in \"$@\"; do [ \"$before\" = -o ] && out=$a; before=$a; done",
    };
    format!(
        "#!/bin/sh\nkept=$(echo \"$@\")\n{out}\nPATH=$REST {tool} $kept || exit\ncase $out in *.o|*.a*|*.so) ;; *) exit 0 ;; esac\n\
         cat \"$out\" > \"$HALF.$$\"; n=$(wc -c < \"$out\")\nhead -c $((n / 2)) \"$HALF.$$\" > \"$out\"; sleep 0.2\n\
         tail -c +$((n / 2 + 1)) \"$HALF.$$\" >> \"$out\"; rm \"$HALF.$$\"\n"
    )
}

/// What is wrong with the builds by `lake`, whose toolchain is at `sysroot`.
pub(super) fn wrong(scratch: &Path, lake: &Path, sysroot: &str) -> Result<Vec<String>, String> {
    let _ = std::fs::remove_dir_all(scratch);
    let mut wrong = Vec::new();
    let rest = std::env::var("PATH").unwrap_or_default();
    for time in 0..TIMES {
        let ws = scratch.join(time.to_string());
        write(&ws.join("lean-toolchain"), crate::util::TOOLCHAIN_FILE)?;
        for (file, text) in [
            ("lakefile.lean", LAKEFILE),
            (
                "c.c",
                "#include <stdint.h>\nuint32_t two(uint32_t n) { return n + 2; }\n",
            ),
            (
                "Dep.lean",
                "@[extern \"two\"] opaque two (n : UInt32) : UInt32\ndef three (n : UInt32) := two n + 1\n",
            ),
            ("Uses.lean", "import Dep\n#eval three 3\n"),
            ("More.lean", "import Dep\n#eval three 4\n"),
        ] {
            write(&ws.join(file), text)?;
        }
        let bin = ws.join("slow");
        std::fs::create_dir_all(&bin).map_err(|e| format!("{}: {e}", bin.display()))?;
        for tool in ["cc", "ar"] {
            slean_test_env::script(&bin.join(tool), &slowly(tool));
        }
        let path = format!("{}:{rest}", bin.display());
        let half = bin.join("half").display().to_string();
        let build = |args: &[&str]| {
            Command::new(lake)
                .args(args)
                .current_dir(&ws)
                .envs([("PATH", &path), ("REST", &rest), ("HALF", &half)])
                .envs([("SLEAN_CDN", "0"), ("LEAN_SYSROOT", sysroot)])
                .stdin(Stdio::null())
                .stdout(Stdio::piped())
                .stderr(Stdio::piped())
                .spawn()
                .map_err(|e| e.to_string())
        };
        let ended = |what: &str, child: std::process::Child| -> Result<Outcome, String> {
            let o = child
                .wait_with_output()
                .map_err(|e| format!("{what}: {e}"))?;
            Ok(Outcome {
                code: o.status.code().unwrap_or(-1),
                out: String::from_utf8_lossy(&o.stdout).into_owned(),
                err: String::from_utf8_lossy(&o.stderr).into_owned(),
            })
        };
        let one = build(&["build", "Uses"])?;
        std::thread::sleep(std::time::Duration::from_millis(LATER_MS * time));
        let other = build(&["build", "More"])?;
        for (what, child, says) in [("the first", one, "6"), ("the second", other, "7")] {
            let o = ended(what, child)?;
            if o.code != 0 || !o.out.contains(says) {
                wrong.push(format!(
                    "{what} of two builds, {} ms apart: exit {}\n{}{}",
                    LATER_MS * time,
                    o.code,
                    o.out,
                    o.err
                ));
            }
        }
        // and what's there is what both made: nothing is left to do, and nothing is left behind
        let o = ended(
            "up to date",
            build(&["build", "--no-build", "Uses", "More"])?,
        )?;
        if o.code != 0 {
            wrong.push(format!(
                "after two builds {} ms apart something is to be made again: exit {}\n{}{}",
                LATER_MS * time,
                o.code,
                o.out,
                o.err
            ));
        }
        for dir in [".lake/build", ".lake/build/lib"] {
            for file in std::fs::read_dir(ws.join(dir))
                .into_iter()
                .flatten()
                .flatten()
            {
                let name = file.file_name().to_string_lossy().into_owned();
                if slean_base::replace::is_part(&name) {
                    wrong.push(format!("{dir}/{name} is left behind"));
                }
            }
        }
    }
    Ok(wrong)
}
