//! Step 147 (spec 035 FR44): packages with C++ of their own, and with archives in an order that only stock Lean's linker takes, in a
//! precompiled library and in a program, by the compiler's own linker and by `lld`. The C++ calls what every C++ library has, or what
//! LLVM's alone has (by names written by hand, so that no header is needed here); the archives have a function that slean's own `lean`
//! has under the same name. A shared library that's named before an archive that calls it, by a compiler that leaves such a one out. And where the
//! system has no such library of C++: what slean says.

use super::write;
use std::path::{Path, PathBuf};
use std::process::Command;

/// `new`, `delete`, a class with virtual functions, an exception, and a variable that is made at the first call.
const PLAIN: &str = "\
#include <stdint.h>
struct Shape { virtual ~Shape() {} virtual uint32_t area() const = 0; };
struct Square : Shape {
  uint32_t a;
  Square(uint32_t a) : a(a) {}
  uint32_t area() const override { if (a > 1000) throw a; return a * a; }
};
extern \"C\" uint32_t asks(uint32_t a) {
  static Shape *one = new Square(1);
  Shape *s = new Square(a);
  uint32_t r;
  try { r = s->area(); } catch (uint32_t b) { r = 7; }
  delete s;
  return r + one->area();
}
";

/// Two functions that only LLVM's C++ library has, and an exception that goes through it.
const LLVMS: &str = "\
#include <stdint.h>
namespace std { inline namespace __1 {
  namespace chrono { struct steady_clock { struct time_point { long long ns; }; static time_point now() noexcept; }; }
  class mutex { long m[5] = {0, 0, 0, 0, 0}; public: void lock(); void unlock() noexcept; };
} }
static std::mutex m;
extern \"C\" uint32_t asks(uint32_t a) {
  long long t = std::chrono::steady_clock::now().ns;
  m.lock();
  try { if (a > 1000) throw a; } catch (uint32_t b) { a = 8; }
  m.unlock();
  return t > 0 ? a * a + 1 : 0;
}
";

/// Two functions, each in an archive that is named before the one that calls it. The second has a name of CaDiCaL's, which slean's
/// `lean` and its shared library have in them too (`CaDiCaL::date()`, which gives a text).
const CALLED: &str = "unsigned called(void) { return 40; }\n";
const THE_SOLVERS: &str = "const char *_ZN7CaDiCaL4dateEv(void) { return \"9\"; }\n";
const CALLS: &str = "unsigned called(void);\nunsigned asks(unsigned a) { return called() + a; }\n";
const CALLS_THE_SOLVERS: &str = "\
const char *_ZN7CaDiCaL4dateEv(void);
unsigned asks(unsigned a) { return _ZN7CaDiCaL4dateEv()[0] - '0' + a; }
";

/// A package whose library, precompiled, and whose program call `asks`, linked with `objects` and `args`, and with `own` that the library and the
/// program each name themselves: Lake puts these behind the package's.
fn package(d: &Path, objects: &[PathBuf], args: &[String], own: &[String]) -> Result<(), String> {
    let mut lakefile = format!(
        "import Lake\nopen Lake DSL System\npackage p where\n  moreLinkArgs := #{args:?}\n"
    );
    for (i, o) in objects.iter().enumerate() {
        lakefile += &format!(
            "input_file o{i} where path := {:?}\n",
            o.display().to_string()
        );
    }
    let names: Vec<String> = (0..objects.len()).map(|i| format!("o{i}")).collect();
    lakefile += &format!(
        "lean_lib Asks where\n  precompileModules := true\n  moreLinkObjs := #[{}]\n  moreLinkArgs := #{own:?}\n\
         lean_lib Uses\n@[default_target] lean_exe p where\n  root := `Main\n  moreLinkArgs := #{own:?}\n",
        names.join(", ")
    );
    write(&d.join("lakefile.lean"), &lakefile)?;
    write(
        &d.join("Asks.lean"),
        "@[extern \"asks\"] opaque asks (a : UInt32) : UInt32\n",
    )?;
    write(
        &d.join("Uses.lean"),
        "import Asks\n#eval asks 6\n#eval asks 2000\n",
    )?;
    write(
        &d.join("Main.lean"),
        "import Asks\ndef main : IO UInt32 := do IO.println s!\"{asks 6} {asks 2000}\"; return 0\n",
    )
}

/// What the package in `d` says by `lake` with `env`: what the library's functions gave as `Uses` was compiled, and what the program
/// printed; or the error that a build ended with.
fn says(lake: &Path, d: &Path, env: &[(&str, &str)]) -> Result<[String; 2], String> {
    let build = |target: &str| {
        let ran = Command::new(lake)
            .args(["build", target])
            .current_dir(d)
            .env_remove("LEAN_CC")
            .env_remove("LEAN_SYSROOT")
            .envs(env.iter().copied())
            .output()
            .map_err(|e| format!("{}: {e}", lake.display()))?;
        let text = String::from_utf8_lossy(&[ran.stdout, ran.stderr].concat()).into_owned();
        Ok::<_, String>((ran.status.success(), text))
    };
    let (well, text) = build("Uses")?;
    let of_uses = |l: &&str| match well {
        true => l.starts_with("info: Uses.lean:"),
        false => l.starts_with("error:"),
    };
    let library = text.lines().filter(of_uses).collect::<Vec<_>>().join("\n");
    let (well, text) = build("p")?;
    let program = match well {
        true => {
            let p = d.join(".lake/build/bin/p");
            let ran = Command::new(&p)
                .output()
                .map_err(|e| format!("{}: {e}", p.display()))?;
            String::from_utf8_lossy(&[ran.stdout, ran.stderr].concat()).into_owned()
        }
        false => (text.lines().filter(|l| l.starts_with("error:")))
            .collect::<Vec<_>>()
            .join("\n"),
    };
    Ok([library, program])
}

/// What's wrong with such packages by `lake`, beside stock Lean's.
pub(super) fn wrong(
    scratch: &Path,
    lake: &Path,
    sysroot: (&str, &str),
) -> Result<Vec<String>, String> {
    let _ = std::fs::remove_dir_all(scratch);
    let stocks = super::reference_lake()?;
    let toolchain = stocks
        .parent()
        .and_then(Path::parent)
        .expect("a toolchain's `bin`");
    // (LLVM's C++ library is stock Lean's own here, in a directory without the rest of its libraries)
    let (cxx, no_cxx, lld) = (
        scratch.join("cxx"),
        scratch.join("none"),
        scratch.join("lld"),
    );
    write(&no_cxx.join("a"), "")?;
    for (dir, from, file) in [
        (&cxx, "lib", "libc++.a"),
        (&cxx, "lib", "libc++abi.a"),
        (&lld, "bin", "ld.lld"),
    ] {
        write(&dir.join("a"), "")?;
        crate::util::symlink_any(&toolchain.join(from).join(file), &dir.join(file))
            .map_err(|e| e.to_string())?;
    }
    let run = |program: &str, args: &[&str]| {
        let ran = Command::new(program)
            .args(args)
            .current_dir(scratch)
            .output();
        let ran = ran.map_err(|e| format!("{program}: {e}"))?;
        match ran.status.success() {
            true => Ok(()),
            false => Err(format!(
                "{program} {args:?}: {}",
                String::from_utf8_lossy(&ran.stderr)
            )),
        }
    };
    for (name, text) in [
        ("plain.cpp", PLAIN),
        ("llvms.cpp", LLVMS),
        ("calls.c", CALLS),
        ("solvers.c", CALLS_THE_SOLVERS),
        ("called.c", CALLED),
        ("solver.c", THE_SOLVERS),
    ] {
        write(&scratch.join(name), text)?;
        let compiler = if name.ends_with(".c") { "cc" } else { "c++" };
        run(compiler, &["-O1", "-fPIC", "-c", name])?;
    }
    run("ar", &["rcs", "libcalled.a", "called.o"])?;
    run("ar", &["rcs", "libsolver.a", "solver.o"])?;
    run("ar", &["rcs", "libcalls.a", "calls.o"])?;
    run("ar", &["rcs", "libcalls-solver.a", "solvers.o"])?;
    let file = |name: &str| scratch.join(name);
    let (plain, llvms) = (vec![file("plain.o")], vec![file("llvms.o")]);
    let archives = vec![file("libcalled.a"), file("libcalls.a")];
    let solvers = vec![file("libsolver.a"), file("libcalls-solver.a")];
    let by_lld = [format!("-B{}", lld.display()), "-fuse-ld=lld".to_string()];
    let with = |dir: &Path| vec![format!("-L{}", dir.display())];
    let mut wrong = Vec::new();
    // (the last one's program can't be linked by stock Lean's, which has CaDiCaL in each of its own: only the library is asked)
    let cases: [(&str, &[PathBuf], Vec<String>, usize); 4] = [
        ("C++ of any library", &plain, with(&cxx), 2),
        ("C++ of LLVM's library", &llvms, with(&cxx), 2),
        ("archives, the called one first", &archives, Vec::new(), 2),
        ("a solver of the package's own", &solvers, Vec::new(), 1),
    ];
    for (at, (what, objects, args, asked)) in cases.into_iter().enumerate() {
        let of = |name: &str| scratch.join(format!("{at}-{name}"));
        package(&of("stock"), objects, &[], &[])?;
        let should = says(&stocks, &of("stock"), &[])?;
        for (name, more) in [("own-linker", &[][..]), ("by-lld", &by_lld[..])] {
            package(&of(name), objects, &[&args, more].concat(), &[])?;
            let ours = says(lake, &of(name), &[sysroot])?;
            let it_does = should[..asked].iter().all(|s| !s.contains("error:"));
            if ours[..asked] != should[..asked] || !it_does {
                wrong.push(format!(
                    "{what}, {name}: {ours:?}\n  it should be: {should:?}"
                ));
            }
        }
    }
    // A shared library that the package names, and an archive that calls it, which the library and the program name behind it; by a compiler that leaves
    // out a library that nothing before it calls, as Ubuntu's does. It's in a directory that the link names, or one of the system's.
    let shared = scratch.join("shared");
    write(&shared.join("a"), "")?;
    run("cc", &["-shared", "-o", "shared/libcalled.so", "called.o"])?;
    let compiler = scratch.join("cc-as-needed");
    write(&compiler, "#!/bin/sh\nexec cc -Wl,--as-needed \"$@\"\n")?;
    run("chmod", &["+x", "cc-as-needed"])?;
    let own = [file("libcalls.a").display().to_string()];
    let (at, by) = (shared.display().to_string(), compiler.display().to_string());
    let found = [format!("-Wl,-rpath,{at}"), "-lcalled".to_string()];
    let named = [&with(&shared)[..], &found].concat();
    let of = |name: &str| scratch.join(format!("shared-{name}"));
    package(&of("stock"), &[], &named, &own)?;
    let should = says(&stocks, &of("stock"), &[])?;
    for (name, args, env) in [
        ("named", &named[..], &[sysroot, ("CC", &*by)][..]),
        (
            "system",
            &found,
            &[sysroot, ("CC", &*by), ("LIBRARY_PATH", &*at)],
        ),
        ("own-linker", &named, &[sysroot]),
    ] {
        package(&of(name), &[], args, &own)?;
        let ours = says(lake, &of(name), env)?;
        if ours != should || should.iter().any(|s| s.contains("error:")) {
            wrong.push(format!(
                "a shared library before the archive that calls it, {name}: {ours:?}\n  it should be: {should:?}"
            ));
        }
    }
    // And an archive that a shared library behind it needs, which nobody calls: by the compiler's own linker, which keeps that library, and by the other.
    run("cc", &["-shared", "-o", "shared/libcalls.so", "calls.o"])?;
    write(
        &scratch.join("own.c"),
        "unsigned asks(unsigned a) { return a + 30; }\n",
    )?;
    run("cc", &["-O1", "-fPIC", "-c", "own.c"])?;
    let below = [
        &[file("libcalled.a").display().to_string()][..],
        &with(&shared),
        &[format!("-Wl,-rpath,{at}"), "-lcalls".to_string()],
    ]
    .concat();
    let of = |name: &str| scratch.join(format!("below-{name}"));
    package(&of("stock"), &[file("own.o")], &below, &[])?;
    let should = says(&stocks, &of("stock"), &[])?;
    for (name, env) in [
        ("own-linker", &[sysroot][..]),
        ("as-needed", &[sysroot, ("CC", &*by)]),
    ] {
        package(&of(name), &[file("own.o")], &below, &[])?;
        let ours = says(lake, &of(name), env)?;
        if ours != should || should.iter().any(|s| s.contains("error:")) {
            wrong.push(format!(
                "an archive before the shared library that needs it, {name}: {ours:?}\n  it should be: {should:?}"
            ));
        }
    }
    // Without LLVM's library, where this machine's `cc` has none (a `clang` may have its own): slean says so, and doesn't give a library that can't be loaded.
    let probe = ["-shared", "-nostdlib", "-o", "probe.so", "-lc++"];
    if run("cc", &probe).is_err() {
        let d = scratch.join("without");
        package(&d, &llvms, &with(&no_cxx), &[])?;
        let ours = says(lake, &d, &[sysroot, ("CC", "cc")])?;
        let says_how = |said: &String| said.contains("Install it: `") && said.contains("libc++");
        if !ours.iter().all(says_how) {
            wrong.push(format!("without LLVM's C++ library: {ours:?}"));
        }
    }
    Ok(wrong)
}
