//! spec 035 FR50: slean's `libleanshared` has all of Lean's `Init` and `Std`, as stock Lean's has: for programs that nobody links with slean's
//! flags, as a C or Rust program is that a Lean library is linked into.
#![cfg(target_os = "linux")]

use std::collections::BTreeSet;
use std::path::Path;
use std::process::Command;

/// The names that the static `archives` of `lib` define, a line each: with `=` before a constant that is an object, `-` before all else.
fn of_the_archives(lib: &Path, archives: &[&str]) -> BTreeSet<String> {
    let archives = archives.iter().map(|a| lib.join(a));
    let said = Command::new("nm")
        .args(["--defined-only", "--print-size"])
        .args(archives)
        .output();
    let said = String::from_utf8(said.expect("nm").stdout).unwrap();
    let line = |l: &str| {
        let (kind, name, size) = match l.split_whitespace().collect::<Vec<_>>()[..] {
            [_, size, kind, name] => (kind, name, usize::from_str_radix(size, 16).unwrap()),
            [_, kind, name] => (kind, name, 0),
            _ => return None,
        };
        // (one of fewer bytes is a number, and may be 0)
        let mark = if matches!(kind, "B" | "D") && size == size_of::<usize>() {
            '='
        } else {
            '-'
        };
        let is_global = kind.chars().all(char::is_uppercase);
        is_global.then(|| format!("{mark}{name}\n"))
    };
    said.lines().filter_map(line).collect()
}

/// Prints each name of the file `names` that the library doesn't have, and each object there that is none once the library is initialized: `Init`
/// and `Std` alone, as a program's own modules begin with, or with an argument all of `Lean`.
const ASKS: &str = r#"
#define _GNU_SOURCE
#include <dlfcn.h>
#include <stdio.h>
#include <string.h>
#include <lean/lean.h>
extern void lean_initialize(void);
extern void lean_initialize_runtime_module(void);
extern lean_object *initialize_Init(uint8_t);
extern lean_object *initialize_Std(uint8_t);
int main(int argc, char **argv) {
  static char line[1 << 16];
  FILE *names = fopen("names", "r");
  if (argc > 1) lean_initialize();
  else {
    lean_initialize_runtime_module();
    if (lean_io_result_is_error(initialize_Init(1)) || lean_io_result_is_error(initialize_Std(1))) return 1;
  }
  while (fgets(line, sizeof line, names)) {
    line[strcspn(line, "\n")] = 0;
    void **at = dlsym(RTLD_DEFAULT, line + 1);
    if (!at) printf("%s isn't there\n", line + 1);
    else if (line[0] == '=' && !*at) printf("%s has no value\n", line + 1);
  }
  return 0;
}
"#;

/// The machine's own C compiler with these arguments, in `dir`.
fn cc(dir: &Path, args: &[&str]) {
    let made = Command::new("cc").current_dir(dir).args(args).output();
    let made = made.expect("cc");
    let words = String::from_utf8_lossy(&made.stderr);
    assert!(made.status.success(), "{args:?}: {words}");
}

/// What [`ASKS`] prints in `dir`, given `args`, with the library of the toolchain at `root`.
fn said(root: &Path, dir: &Path, args: &[&str]) -> BTreeSet<String> {
    let lib = root.join("lib/lean").display().to_string();
    let include = root.join("include").display().to_string();
    let rpath = format!("-Wl,-rpath,{lib}");
    std::fs::write(dir.join("asks.c"), ASKS).unwrap();
    let of = ["-o", "asks", "asks.c", "-I", &include, "-L", &lib];
    cc(dir, &[&of[..], &["-lleanshared", "-ldl", &rpath]].concat());
    let program = Command::new("./asks").args(args).current_dir(dir).output();
    let ran = program.unwrap();
    assert!(ran.status.success(), "{}: {ran:?}", root.display());
    let said = String::from_utf8(ran.stdout).unwrap();
    said.lines().map(str::to_string).collect()
}

/// spec 035 FR50: every function and constant of `Init` and `Std` that the static archives have is in the library, and each object has its value
/// once they're initialized, by themselves or as a part of all of `Lean`, but for one that has none in stock Lean's library either. Of `Lean`'s own
/// the same is asked of those that slean's library has.
#[test]
fn every_constant_of_the_library_has_its_value() {
    let (Some(slean), Some(stock)) = (
        slean_test_env::slean_toolchain(),
        slean_test_env::stock_lean(),
    ) else {
        return;
    };
    let dir = std::env::temp_dir().join(format!("slean-whole-{}", std::process::id()));
    std::fs::create_dir_all(&dir).unwrap();
    // (slean's archives have the names of stock Lean's)
    let lib = stock.join("lib/lean");
    let names = of_the_archives(&lib, &["libInit.a", "libStd.a"]);
    let is_object = |n: &&String| n.starts_with('=');
    let objects = names.iter().filter(is_object).count();
    assert!(
        names.len() > 40_000 && objects > 3_000,
        "{} names, {objects} objects",
        names.len()
    );
    let leans = of_the_archives(&lib, &["libLean.a"]);
    let leans: BTreeSet<String> = leans.iter().filter(is_object).cloned().collect();
    for (names, args) in [(&names, &[][..]), (&names, &["Lean"]), (&leans, &["Lean"])] {
        let lines: String = names.iter().map(String::as_str).collect();
        std::fs::write(dir.join("names"), lines).unwrap();
        let (ours, theirs) = (said(&slean, &dir, args), said(&stock, &dir, args));
        let of_leans = std::ptr::eq(names, &leans);
        let more: Vec<_> = ours
            .difference(&theirs)
            .filter(|said| !of_leans || said.ends_with("has no value"))
            .collect();
        let first = &more[..more.len().min(10)];
        assert!(
            more.is_empty(),
            "{args:?}, {} of {}: {first:?}",
            more.len(),
            names.len()
        );
    }
    let _ = std::fs::remove_dir_all(&dir);
}

/// spec 035 FR10: what `lean` answers whoever asks for one of the names that official Lean's shared libraries have. Asking for all of them takes 50 s, so of the functions and the initializers
/// every 100th is asked for here (`lean --slean-library-asked LIB` alone asks for all), those that slean has as native code and those that it hasn't, of `Lean` and of Lake, which `lean`
/// hides; and each constant, those of Lake's that an initializer sets once that has run.
#[test]
fn each_name_of_official_leans_libraries_has_an_answer() {
    let Some(slean) = slean_test_env::slean_toolchain() else {
        return;
    };
    let mut lean = Command::new(slean.join("bin/lean"));
    let asked = lean
        .arg("--slean-library-asked")
        .arg(slean.join("lib/lean"));
    let ran = asked.arg("100").output().unwrap();
    let said = String::from_utf8_lossy(&ran.stdout);
    let lines: Vec<&str> = said.lines().collect();
    let why = String::from_utf8_lossy(&ran.stderr);
    assert!(ran.status.success() && lines.len() == 3, "{said}{why}");
    let counts = |line: &str| {
        let all = line.split(' ').filter_map(|n| n.parse::<usize>().ok());
        all.collect::<Vec<_>>()
    };
    // (how many, how many slean has itself, and how many nobody has set: the attributes and extensions of Lake's, and what's in two modules of `Std` that neither `lean` nor Lake
    // imports, until these are initialized)
    let [functions, before, after] = [lines[0], lines[1], lines[2]].map(counts);
    assert!(functions[0] > 2_000 && functions[1] > 400, "{said}");
    assert!(before[0] > 9_000 && before[2] >= 30, "{said}");
    assert!(after[0] == before[0] && after[2] == 0, "{said}");
}

/// spec 010 FR25: each function of `lean.h`, and each that compiled code calls besides, has a name of slean's own in the library and in the static runtime. What's under the other one is for C code: none has what the compiler asks
/// for, whatever a program defines. (The ones without it are what Lean's own library defines: the constructors of `IO.Error`, and four constants of `Lean.Runtime`.)
#[test]
fn a_function_of_the_runtime_has_a_name_of_its_own() {
    let Some(root) = slean_test_env::slean_toolchain() else {
        return;
    };
    let lib = root.join("lib/lean");
    let header = include_str!("../../slean-ir/data/c_functions.txt");
    let of_the_header: BTreeSet<&str> = header
        .lines()
        .filter_map(|l| l.split_once(' ').map(|(name, _)| name))
        .collect();
    let is_leans = |name: &str| {
        name.starts_with("lean_mk_io_error_")
            || name.starts_with("lean_get_max_ctor_")
            || ["lean_mk_io_user_error", "lean_get_usize_size"].contains(&name)
    };
    for (file, dynamic) in [("libleanshared.so", true), ("libslean_rt_static.a", false)] {
        let mut nm = Command::new("nm");
        nm.args(dynamic.then_some("-D")).arg("--defined-only");
        let said = nm.arg(lib.join(file)).output().expect("nm");
        let said = String::from_utf8(said.stdout).unwrap();
        let names: BTreeSet<&str> = (said.lines())
            .filter_map(|l| l.split_whitespace().last())
            .collect();
        let own = |name: &str| format!("{name}$slean");
        let there = of_the_header.iter().filter(|name| names.contains(*name));
        let (apart, without): (Vec<&str>, Vec<&str>) =
            there.partition(|name| names.contains(&*own(name)));
        assert!(apart.len() > 500, "{file}: {} have one", apart.len());
        let without: Vec<&str> = without.into_iter().filter(|name| !is_leans(name)).collect();
        assert_eq!(without, Vec::<&str>::new(), "{file}");
        for name in ["lean_add_heartbeats", "lean_initialize_runtime_module"] {
            assert!(names.contains(&*own(name)), "{file}: {name}");
        }
    }
}

/// spec 035 FR10: a program that an older slean linked can have constants in its shim which this library wouldn't compute: up to 1.22.0
/// those of `Init` and `Std`, and up to 1.24.0 some of `Lean`'s. So it doesn't start, and says which name the library lacks: that by which
/// such a shim tells of itself. Here a program that does so runs with a library that has the name, as the one had that it was linked with,
/// and then with slean's.
#[test]
fn a_program_with_an_older_shim_says_so() {
    let Some(slean) = slean_test_env::slean_toolchain() else {
        return;
    };
    let dir = std::env::temp_dir().join(format!("slean-older-{}", std::process::id()));
    std::fs::create_dir_all(&dir).unwrap();
    for (name, parameters) in [
        ("slean_note_shim", "void *lends, void *early"),
        ("slean_note_shim_within", "void *initializer"),
    ] {
        let zeros = parameters.split(',').map(|_| "0").collect::<Vec<_>>();
        let program = format!(
            "extern void {name}({parameters});\n\
             __attribute__((constructor)) static void tells(void) {{ {name}({}); }}\n\
             int main(void) {{ return 0; }}\n",
            zeros.join(", ")
        );
        std::fs::write(
            dir.join("library.c"),
            format!("void {name}({parameters}) {{}}\n"),
        )
        .unwrap();
        std::fs::write(dir.join("program.c"), program).unwrap();
        let library = "libleanshared.so";
        let named = format!("-Wl,-soname,{library}");
        cc(
            &dir,
            &["-shared", "-fPIC", &named, "-o", library, "library.c"],
        );
        cc(&dir, &["-o", "program", "program.c", library]);
        let with = |lib: &Path| {
            let mut program = Command::new("./program");
            let ran = program.current_dir(&dir).env("LD_LIBRARY_PATH", lib);
            ran.output().unwrap()
        };
        let ran = with(&dir);
        assert!(ran.status.success(), "{ran:?}");
        let ran = with(&slean.join("lib/lean"));
        let words = String::from_utf8_lossy(&ran.stderr);
        let lacks = format!("undefined symbol: {name}\n");
        assert!(
            ran.status.code() == Some(127) && words.contains(&lacks),
            "{ran:?}"
        );
    }
    let _ = std::fs::remove_dir_all(&dir);
}
