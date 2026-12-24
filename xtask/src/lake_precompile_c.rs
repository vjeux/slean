//! spec 015 FR18, for `cargo xtask lake-precompile-check`: a library whose C calls functions of Lean's own library by their
//! symbols. Slean's program has these as IR alone, so what they are for the C is made in each process that loads the library.

use crate::lake_precompile_check::{build_package, messages, run_in, shared_libraries};
use std::path::{Path, PathBuf};

/// A function that takes and gives bytes, also called often enough to be compiled just in time; two with objects; one that a
/// closure is made of; and a constant. (The C has no module initializer, which would say where they are from.)
const BY_SYMBOL: &[(&str, &str)] = &[
    (
        "lakefile.lean",
        "import Lake\nopen Lake DSL System\npackage s\ntarget c.o pkg : FilePath := do\n  let src ← inputTextFile <| pkg.dir / \"c.c\"\n  buildO (pkg.buildDir / \"c.o\") src #[\"-I\", (← getLeanIncludeDir).toString] #[\"-fPIC\"] \"cc\"\nextern_lib libc pkg := do\n  buildStaticLib (pkg.staticLibDir / nameToStaticLib \"c\") #[← c.o.fetch]\nlean_lib P where precompileModules := true\n@[default_target] lean_lib U\n",
    ),
    (
        "c.c",
        "#include <lean/lean.h>
extern uint8_t l_Std_Http_Internal_Char_isAlphaByte(uint8_t c);
extern lean_object* l_Array_range(lean_object* n);
extern lean_object* l_String_intercalate(b_lean_obj_arg s, lean_object* xs);
extern lean_object* l_instDecidableEqChar___boxed(lean_object* a, lean_object* b);
extern lean_object* l_Lean_Parser_Tactic_obtain;
LEAN_EXPORT uint8_t is_letter(uint8_t c) { return l_Std_Http_Internal_Char_isAlphaByte(c); }
LEAN_EXPORT uint32_t letters(uint32_t times) {
  uint32_t n = 0;
  for (uint32_t i = 0; i < times; i++) n += l_Std_Http_Internal_Char_isAlphaByte((uint8_t)i);
  return n;
}
LEAN_EXPORT lean_object* up_to(lean_object* n) { return l_Array_range(n); }
LEAN_EXPORT lean_object* joined(b_lean_obj_arg s, lean_object* xs) { return l_String_intercalate(s, xs); }
LEAN_EXPORT lean_object* same_char(lean_object* unit) {
  lean_object* some = lean_alloc_ctor(1, 1, 0);
  lean_ctor_set(some, 0, lean_alloc_closure((void*)l_instDecidableEqChar___boxed, 2, 0));
  return some;
}
LEAN_EXPORT lean_object* obtain(lean_object* unit) {
  lean_inc(l_Lean_Parser_Tactic_obtain);
  return l_Lean_Parser_Tactic_obtain;
}
",
    ),
    (
        "P.lean",
        "import Std.Http.Internal.Char
@[extern \"is_letter\"] opaque isLetter (c : UInt8) : Bool
@[extern \"letters\"] opaque letters (times : UInt32) : UInt32
@[extern \"up_to\"] opaque upTo (n : Nat) : Array Nat
@[extern \"joined\"] opaque joined (s : @& String) (xs : List String) : String
@[extern \"same_char\"] opaque sameChar (_ : Unit) : Option (Char → Char → Bool)
@[extern \"obtain\"] opaque obtain (_ : Unit) : Lean.ParserDescr
",
    ),
    (
        "U.lean",
        "import P
#eval (isLetter 0x41, isLetter 0x31, letters 100000, upTo 5, joined \", \" [\"a\", \"b\"])
#eval (sameChar ()).map fun same => (same 'a' 'a', same 'a' 'b')
#eval match obtain () with | .node kind prec _ => (kind, prec) | _ => default
",
    ),
];

/// The options with which `lean` loads the libraries that Lake made of [`BY_SYMBOL`] in `dir`.
fn libraries(dir: &Path) -> Result<[String; 2], String> {
    let mut libs = Vec::new();
    shared_libraries(&dir.join(".lake/build"), &mut libs);
    let lib = |option: &str, name: &str| -> Result<String, String> {
        let is = |l: &&PathBuf| l.file_stem().is_some_and(|s| s.to_string_lossy() == name);
        let l = libs.iter().find(is);
        let l = l.ok_or(format!("no {name} among {libs:?}"))?;
        Ok(format!("{option}={}", l.display()))
    };
    Ok([lib("--load-dynlib", "libc")?, lib("--plugin", "libs_P")?])
}

/// The files below `dir` that hold machine code.
fn code_below(dir: &Path) -> Vec<String> {
    let mut found = Vec::new();
    for entry in std::fs::read_dir(dir).into_iter().flatten().flatten() {
        let file = entry.path();
        if file.is_dir() {
            found.extend(code_below(&file));
        } else if let Ok(bytes) = std::fs::read(&file)
            && [b"\x7fELF", b"\xcf\xfa\xed\xfe"]
                .iter()
                .any(|m| bytes.starts_with(&m[..]))
        {
            found.push(file.display().to_string());
        }
    }
    found
}

/// What a module says that runs [`BY_SYMBOL`]'s C: built by `lake` in `dir`, and run by `lean` alone, which loads the
/// libraries that Lake made, where there's no C compiler; and the machine code that either left in the user's cache or among
/// the temporary files.
pub fn by_symbol(dir: &Path, lake: &Path, env: &[(&str, &Path)]) -> Result<Vec<String>, String> {
    build_package(dir, BY_SYMBOL, ".", lake, env)?;
    let o = run_in(dir, lake, &["build"], env)?;
    let mut seen = messages(&o.out, dir);
    let kept = [".cache", "cache", "temporary", "no-programs"].map(|name| dir.join(name));
    for dir in &kept {
        std::fs::create_dir_all(dir).map_err(|e| format!("{}: {e}", dir.display()))?;
    }
    let path = dir.join(".lake/build/lib/lean");
    let mut env = env.to_vec();
    env.extend([
        ("LEAN_PATH", path.as_path()),
        ("XDG_CACHE_HOME", &kept[1]),
        ("TMPDIR", &kept[2]),
        ("PATH", &kept[3]),
    ]);
    let [c, p] = libraries(dir)?;
    let o = run_in(dir, &lake.with_file_name("lean"), &[&c, &p, "U.lean"], &env)?;
    let said = o.out.lines().chain(o.err.lines()).map(str::to_string);
    seen.push(format!("lean: exit {}", o.code));
    seen.extend(said);
    let left: Vec<String> = kept.iter().flat_map(|dir| code_below(dir)).collect();
    seen.push(format!("machine code left: {left:?}"));
    Ok(seen)
}

/// A module of Lean's own library with the function that [`BY_SYMBOL`]'s C calls, and what's changed in it: `A` is no letter.
const CHANGED: (&str, &str, &str) = (
    "Std/Http/Internal/Char",
    "(c >= 'A'.toUInt8 && c <= 'Z'.toUInt8) || (c >= 'a'.toUInt8 && c <= 'z'.toUInt8)",
    "c >= 'a'.toUInt8 && c <= 'z'.toUInt8",
);

/// Whether `A` and `a` are letters, by the C and by Lean, for the slean whose library is changed, for the other one, and
/// for the first again.
pub const BESIDE_A_CHANGED_LIBRARY: [&str; 3] = [
    "exit 0, (false, true, false, true)",
    "exit 0, (true, true, true, true)",
    "exit 0, (false, true, false, true)",
];

/// Two sleans of one build, of which one has a changed module of Lean's library as files beside the pack that holds the
/// library: what the C of [`BY_SYMBOL`], built in `built` by the slean at `slean`, gets from each. (What the first made for
/// the C once stood in a file for both, and the unchanged one proved by `native_decide` what's true for the other.)
pub fn beside_a_changed_library(
    dir: &Path,
    built: &Path,
    slean: &Path,
    reference: &Path,
) -> Result<Vec<String>, String> {
    let at = |e: std::io::Error| format!("{}: {e}", dir.display());
    let other = dir.join("other");
    let (module, was, is) = CHANGED;
    for d in ["other/bin", "other/lib/lean", "src", "cache"] {
        std::fs::create_dir_all(dir.join(d)).map_err(at)?;
    }
    let (from, to) = (slean.join("bin/lean"), other.join("bin/lean"));
    if std::fs::hard_link(&from, &to).is_err() {
        std::fs::copy(&from, &to).map_err(at)?;
    }
    for file in std::fs::read_dir(slean.join("lib/lean"))
        .map_err(at)?
        .flatten()
    {
        let to = other.join("lib/lean").join(file.file_name());
        crate::util::symlink_any(&file.path(), &to).map_err(at)?;
    }
    let source = reference
        .parent()
        .and_then(Path::parent)
        .unwrap_or(reference);
    let source = source.join("src/lean").join(module).with_extension("lean");
    let source =
        std::fs::read_to_string(&source).map_err(|e| format!("{}: {e}", source.display()))?;
    if source.matches(was).count() != 1 {
        return Err(format!("{module}.lean has no `{was}`"));
    }
    let file = dir.join("src").join(module).with_extension("lean");
    let olean = other.join("lib/lean").join(module).with_extension("olean");
    for file in [&file, &olean] {
        std::fs::create_dir_all(file.parent().unwrap_or(dir)).map_err(at)?;
    }
    std::fs::write(&file, source.replace(was, is)).map_err(at)?;
    let (root, out) = (
        format!("--root={}", dir.join("src").display()),
        olean.display().to_string(),
    );
    let made = run_in(
        dir,
        &to,
        &[&root, "-o", &out, &file.display().to_string()],
        &[],
    )?;
    if made.code != 0 {
        return Err(format!("{module}: {}{}", made.out, made.err));
    }
    let text = "import P\nopen Std.Http.Internal.Char\n#eval (isLetter 0x41, isLetter 0x61, isAlphaByte 0x41, isAlphaByte 0x61)\n";
    std::fs::write(dir.join("V.lean"), text).map_err(at)?;
    let (path, cache) = (built.join(".lake/build/lib/lean"), dir.join("cache"));
    let env = [("LEAN_PATH", path.as_path()), ("XDG_CACHE_HOME", &cache)];
    let [c, p] = libraries(built)?;
    let run = |lean: &Path| {
        let o = run_in(dir, lean, &[&c, &p, "V.lean"], &env)?;
        Ok(format!("exit {}, {}{}", o.code, o.out.trim(), o.err.trim()))
    };
    [&to, &from, &to]
        .into_iter()
        .map(|lean| run(lean))
        .collect()
}

/// spec 003 FR25: modules of the user's that don't import those of Lean's in which Lean's library has the same names: for a
/// function that slean's program has too, for one that it lacks, and for constants. `Low` is in no library, `Own` in one, with
/// functions that call its own and `Low`'s. `Lean.AuxRecursor` has the name of a module of Lean's, whose code slean's program has.
const LEANS_NAMES: &[(&str, &str)] = &[
    (
        "Low.lean",
        "def Lean.mkCasesOnName (n : Lean.Name) : Lean.Name := n
def Std.Http.Internal.Char.isDigitByte (c : UInt8) : Bool := c == 0x41
def Lean.belowSuffix : String := \"low\"
",
    ),
    (
        "Own.lean",
        "import Low
def Lean.Html.isControl (c : Char) : Bool := c == 'z'
def Std.Http.Internal.Char.isAlphaByte (c : UInt8) : Bool := c == 0x31
def Lean.brecOnSuffix : String := \"mine\"
def Lean.Elab.Tactic.Do.instAddUses : List Nat := (List.range 3).map (· + 1)
@[noinline] def own (c : Char) (b : UInt8) : Bool × Bool := (Lean.Html.isControl c, Std.Http.Internal.Char.isAlphaByte b)
@[noinline] def constants (_ : Unit) : String × Nat := (Lean.brecOnSuffix, Lean.Elab.Tactic.Do.instAddUses.length)
@[noinline] def low (n : Lean.Name) (c : UInt8) : Lean.Name × Bool × String :=
  (Lean.mkCasesOnName n, Std.Http.Internal.Char.isDigitByte c, Lean.belowSuffix)
",
    ),
    (
        "Lean/AuxRecursor.lean",
        "def Lean.mkBRecOnName (n : Lean.Name) : Lean.Name := n
def Lean.casesOnSuffix : String := \"mine\"
",
    ),
    (
        "Use.lean",
        "import Own
theorem own_eq : (own 'z' 0x31, own '\\n' 0x41) = ((true, true), (false, false)) := by native_decide
theorem itself : (Lean.Html.isControl 'z', Std.Http.Internal.Char.isAlphaByte 0x31) = (true, true) := by native_decide
theorem constants_eq : constants () = (\"mine\", 3) := by native_decide
theorem low_eq : low `a 0x41 = (`a, true, \"low\") := by native_decide
#eval (own 'z' 0x31, constants (), low `a 0x41)
",
    ),
    (
        "UseNamed.lean",
        "import Lean.AuxRecursor
theorem named : (Lean.mkBRecOnName `a, Lean.casesOnSuffix) = (`a, \"mine\") := by native_decide
",
    ),
];

/// What `lean` says of [`LEANS_NAMES`]'s files, which have to have the values that their definitions say: `Own`'s library
/// is made by the host's C compiler, once so that its own calls go by its symbols' names and once so that they don't, and
/// loaded by either flag. (Stock Lean runs its own functions in all of them. What C code has under Lean's names:
/// [`crate::lake_precompile_libraries`].)
pub fn leans_names(dir: &Path, lake: &Path) -> Result<Vec<String>, String> {
    let _ = std::fs::remove_dir_all(dir);
    let at = |e: std::io::Error| format!("{}: {e}", dir.display());
    std::fs::create_dir_all(dir.join("Lean")).map_err(at)?;
    for (file, text) in LEANS_NAMES {
        std::fs::write(dir.join(file), text).map_err(at)?;
    }
    let env = [("LEAN_PATH", dir)];
    let run = |exe: &Path, args: &[&str]| {
        let o = run_in(dir, exe, args, &env)?;
        let said = format!("{}{}", o.out, o.err);
        match o.code {
            0 => Ok(said.trim().to_string()),
            code => Err(format!(
                "{} {}: exit {code}: {said}",
                exe.display(),
                args.join(" ")
            )),
        }
    };
    let lean = lake.with_file_name("lean");
    for m in ["Low", "Own", "Lean/AuxRecursor"] {
        let [src, olean, c] = ["lean", "olean", "c"].map(|e| format!("{m}.{e}"));
        run(&lean, &["-R", ".", "-o", &olean, "-c", &c, &src])?;
    }
    let mut seen = vec![format!(
        "named as Lean's: {}",
        run(&lean, &["UseNamed.lean"])?
    )];
    // (or no other module of Lean's would be found)
    std::fs::remove_dir_all(dir.join("Lean")).map_err(at)?;
    // (`Low`'s initializer, which `Own`'s calls: nothing else of it is in the library)
    let init = "#include <lean/lean.h>\nLEAN_EXPORT lean_object* initialize_Low(uint8_t b) { return lean_io_result_mk_ok(lean_box(0)); }\n";
    std::fs::write(dir.join("init.c"), init).map_err(at)?;
    let include = lake.with_file_name("../include");
    let include = include.to_string_lossy();
    for (how, more) in [
        ("by name", &[][..]),
        ("-Bsymbolic", &["-Wl,-Bsymbolic"][..]),
    ] {
        let args = [
            "-shared", "-fPIC", "-O1", "-I", &include, "-o", "Own.so", "Own.c", "init.c",
        ];
        run(Path::new("cc"), &[&args, more].concat())?;
        for flag in ["--plugin=./Own.so", "--load-dynlib=./Own.so"] {
            seen.push(format!(
                "{how}, {flag}: {}",
                run(&lean, &[flag, "Use.lean"])?
            ));
        }
    }
    Ok(seen)
}
