//! Step 161 (spec 035 FR48): C code of a package's that calls one of the libraries that stock Lean ships, OpenSSL, GMP and libuv. What slean says where a
//! link fails for want of one, or where `lean` can't load what was linked without one; that the line it names is what helps, wherever the project has
//! its C code and whichever compiler links it; and that a name of the project's own gets no advice.

use super::write;
use std::path::Path;
use std::process::Command;

const OPENSSL: &str = "\
unsigned long OpenSSL_version_num(void);
unsigned asks(unsigned a) { return a + (OpenSSL_version_num() != 0); }
";

const GMP: &str = "\
typedef struct { int allocated, size; unsigned long *limbs; } z;
unsigned long __gmpz_get_ui(const z *);
unsigned asks(unsigned a) { unsigned long l = a; z x = {1, 1, &l}; return __gmpz_get_ui(&x) + 1; }
";

const LIBUV: &str = "\
unsigned uv_version(void);
unsigned asks(unsigned a) { return a + (uv_version() != 0); }
";

/// A name that looks like one of OpenSSL's, and that OpenSSL doesn't have.
const NOBODYS: &str = "\
unsigned SSL_helper(void);
unsigned asks(unsigned a) { return a + SSL_helper(); }
";

/// What stands for the host's libraries, so that this doesn't hang on what a machine has.
const HOSTS: [(&str, &str); 4] = [
    ("ssl", "unsigned SSL_new(void) { return 1; }\n"),
    (
        "crypto",
        "unsigned long OpenSSL_version_num(void) { return 3; }\n",
    ),
    (
        "gmp",
        "typedef struct { int allocated, size; unsigned long *limbs; } z;\n\
         unsigned long __gmpz_get_ui(const z *x) { return x->limbs[0]; }\n",
    ),
    ("uv", "unsigned uv_version(void) { return 1; }\n"),
];

fn cc(dir: &Path, args: &[&str]) -> Result<(), String> {
    let ran = Command::new("cc").args(args).current_dir(dir).output();
    let ran = ran.map_err(|e| format!("cc: {e}"))?;
    match ran.status.success() {
        true => Ok(()),
        false => Err(format!(
            "cc {args:?}: {}",
            String::from_utf8_lossy(&ran.stderr)
        )),
    }
}

/// A package whose library, precompiled, and whose program call the C code `c`, linked with `args`: by a `lakefile.toml`, or by one in Lean. The code
/// is in an archive that the two name themselves, so it stands behind the package's `args`.
fn package(d: &Path, c: &str, toml: bool, args: &[String]) -> Result<(), String> {
    write(&d.join("c.c"), c)?;
    cc(d, &["-fPIC", "-O1", "-c", "c.c"])?;
    let made = Command::new("ar")
        .args(["rcs", "libc-code.a", "c.o"])
        .current_dir(d)
        .status();
    made.map_err(|e| format!("ar: {e}"))?;
    let own = [d.join("libc-code.a").display().to_string()];
    let (name, lakefile) = match toml {
        true => (
            "lakefile.toml",
            format!(
                "name = \"p\"\nmoreLinkArgs = {args:?}\n[[lean_lib]]\nname = \"Asks\"\nprecompileModules = true\nmoreLinkArgs = {own:?}\n\
                 [[lean_lib]]\nname = \"Uses\"\n[[lean_exe]]\nname = \"p\"\nroot = \"Main\"\nmoreLinkArgs = {own:?}\n"
            ),
        ),
        false => (
            "lakefile.lean",
            format!(
                "import Lake\nopen Lake DSL System\npackage p where\n  moreLinkArgs := #{args:?}\nlean_lib Asks where\n  \
                 precompileModules := true\n  moreLinkArgs := #{own:?}\nlean_lib Uses\nlean_exe p where\n  root := `Main\n  \
                 moreLinkArgs := #{own:?}\n"
            ),
        ),
    };
    write(&d.join(name), &lakefile)?;
    let texts = [
        (
            "Asks.lean",
            "@[extern \"asks\"] opaque asks (a : UInt32) : UInt32\n",
        ),
        ("Uses.lean", "import Asks\n#eval asks 6\n"),
        (
            "Main.lean",
            "import Asks\ndef main : IO Unit := IO.println s!\"{asks 6}\"\n",
        ),
    ];
    texts
        .iter()
        .try_for_each(|(file, text)| write(&d.join(file), text))
}

/// Whether `program` ends well with `args` in `d`, and what it says.
fn says(
    program: &Path,
    args: &[&str],
    d: &Path,
    env: &[(&str, &str)],
) -> Result<(bool, String), String> {
    let mut c = Command::new(program);
    c.args(args)
        .current_dir(d)
        .env_remove("LEAN_CC")
        .env_remove("LEAN_SYSROOT");
    let ran = c.envs(env.iter().copied()).output();
    let ran = ran.map_err(|e| format!("{}: {e}", program.display()))?;
    let said = String::from_utf8_lossy(&[ran.stdout, ran.stderr].concat()).into_owned();
    Ok((ran.status.success(), said))
}

/// What's wrong with what `lake` and the `leanc` beside it say, beside stock Lean's, which links each of these.
pub(super) fn wrong(
    scratch: &Path,
    lake: &Path,
    sysroot: (&str, &str),
) -> Result<Vec<String>, String> {
    let _ = std::fs::remove_dir_all(scratch);
    let stocks = super::reference_lake()?;
    let libraries = scratch.join("libraries");
    for (name, c) in HOSTS {
        write(&libraries.join(format!("{name}.c")), c)?;
        let (source, made) = (format!("{name}.c"), format!("lib{name}.so"));
        cc(&libraries, &["-shared", "-fPIC", "-o", &made, &source])?;
    }
    let at = libraries.display();
    // (as if they were the system's: every C compiler looks there)
    let host = [format!("-Wl,-rpath,{at}")];
    let at = at.to_string();
    let ours = [sysroot, ("LIBRARY_PATH", &*at)];
    // (a compiler whose linker leaves out a shared library that nothing before it calls, as Ubuntu's does)
    let compiler = scratch.join("cc-as-needed");
    write(&compiler, "#!/bin/sh\nexec cc -Wl,--as-needed \"$@\"\n")?;
    let made = Command::new("chmod").arg("+x").arg(&compiler).status();
    made.map_err(|e| format!("chmod: {e}"))?;
    let compiler = compiler.display().to_string();
    let as_needed = [ours[0], ours[1], ("CC", &*compiler)];
    // (and one that links by `LIBRARY_PATH`, and doesn't know what it finds by that, as clang does)
    let silent = scratch.join("cc-silent");
    write(
        &silent,
        "#!/bin/sh\ncase \"$1\" in -print-file-name=*) unset LIBRARY_PATH;; esac\nexec cc \"$@\"\n",
    )?;
    let made = Command::new("chmod").arg("+x").arg(&silent).status();
    made.map_err(|e| format!("chmod: {e}"))?;
    let silent = silent.display().to_string();
    let as_clang = [ours[0], ours[1], ("CC", &*silent)];
    let ship = "which slean doesn't ship. To use the one installed on your machine, add this";
    let mut wrong = Vec::new();
    for (k, (of, name, c, toml, lib)) in [
        ("OpenSSL", "OpenSSL_version_num", OPENSSL, false, "-lcrypto"),
        ("GMP", "__gmpz_get_ui", GMP, true, "-lgmp"),
        ("libuv", "uv_version", LIBUV, false, "-luv"),
    ]
    .into_iter()
    .enumerate()
    {
        let d = |name: &str| scratch.join(format!("{k}-{name}"));
        // (stock Lean's own libraries come first in its link: this one is given nothing)
        for (whose, by, args, env) in [
            ("stock", &*stocks, &[][..], &[][..]),
            ("without", lake, &host[..], &ours[..]),
            ("without, as by clang", lake, &host[..], &as_clang[..]),
            (
                "with",
                lake,
                &[&host[..], &[lib.to_string()]].concat()[..],
                &ours[..],
            ),
            (
                "with, as on Ubuntu",
                lake,
                &[&host[..], &[lib.to_string()]].concat()[..],
                &as_needed[..],
            ),
        ] {
            let d = d(whose);
            package(&d, c, toml, args)?;
            let file = d.join(if toml {
                "lakefile.toml"
            } else {
                "lakefile.lean"
            });
            let line = match toml {
                true => format!(
                    "at the top of {}: `moreLinkArgs = [\"{lib}\"]`",
                    file.display()
                ),
                false => format!(
                    "to `package` in {}: `moreLinkArgs := #[\"{lib}\"]`",
                    file.display()
                ),
            };
            let line = format!("error: `{name}` is part of {of}, {ship} {line}");
            // the program, whose link fails, and the library, which `lean` can't load
            for (target, theirs) in [("p", "undefined"), ("Uses", "undefined symbol")] {
                let (well, said) = says(by, &["build", target], &d, env)?;
                let is_right = match whose {
                    "without" | "without, as by clang" => {
                        !well && said.contains(&line) && said.contains(theirs)
                    }
                    _ if target == "p" => {
                        well && says(&d.join(".lake/build/bin/p"), &[], &d, &[])?.1 == "7\n"
                    }
                    _ => well && said.contains("Uses.lean:2:0: 7"),
                };
                if !is_right {
                    wrong.push(format!("{of}, {whose}, `lake build {target}`: {well}\n{said}\n  it should say: {line}"));
                }
            }
        }
    }
    let d = scratch.join("nobodys");
    package(&d, NOBODYS, false, &host)?;
    for target in ["p", "Uses"] {
        let (well, said) = says(lake, &["build", target], &d, &ours)?;
        if well || said.contains("slean doesn't ship") || !said.contains("SSL_helper") {
            wrong.push(format!(
                "a name of the project's own, `lake build {target}`: {well}\n{said}"
            ));
        }
    }
    let d = scratch.join("by-hand");
    package(&d, OPENSSL, false, &[])?;
    write(
        &d.join("main.c"),
        "unsigned asks(unsigned);\nint main(void) { return asks(6); }\n",
    )?;
    let leanc = lake.with_file_name("leanc");
    let args = ["-o", "m", "main.c", "c.o"];
    let (well, said) = says(&leanc, &args, &d, &ours)?;
    let line = format!(
        "leanc: `OpenSSL_version_num` is part of OpenSSL, {ship} to the command: `-lcrypto`"
    );
    if well || !said.contains(&line) {
        wrong.push(format!(
            "`leanc` by hand: {well}\n{said}\n  it should say: {line}"
        ));
    }
    // Where the link asks for a library that isn't there, the linker says that, and slean what installs it.
    let d = scratch.join("not-there");
    package(
        &d,
        OPENSSL,
        false,
        &["-lcrypto".to_string(), "-lssl".to_string()],
    )?;
    let cc = d.join("cc");
    let none = "#!/bin/sh\nfor a; do case \"$a\" in -print-file-name=lib*) echo \"${a#*=}\"; exit;; esac; done\n\
                for l in ssl crypto; do case \"$* $(cat ${2#@} 2>/dev/null) $(cat ${3#@} 2>/dev/null)\" in *-l$l*) echo \"cannot find -l$l\" >&2; exit 1;; esac; done\n\
                exec cc \"$@\"\n";
    write(&cc, none)?;
    let made = Command::new("chmod").arg("+x").arg(&cc).status();
    made.map_err(|e| format!("chmod: {e}"))?;
    let by = cc.display().to_string();
    let (well, said) = says(lake, &["build", "p"], &d, &[sysroot, ("CC", &by)])?;
    let line = "error: `-lssl`: OpenSSL's files for linking aren't installed on this machine. Install them: ";
    if well || !said.contains(line) || said.contains("add this") {
        wrong.push(format!("without OpenSSL, though the package asks for it: {well}\n{said}\n  it should say: {line}"));
    }
    Ok(wrong)
}
