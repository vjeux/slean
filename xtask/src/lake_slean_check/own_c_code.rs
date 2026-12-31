//! Step 184 (spec 015 FR18, spec 035 FR10): a package whose precompiled library has C code of its own, and whose modules' macros and `#eval`s run in `lean`. Such a library
//! is linked against Lean's shared libraries, and on Windows and macOS it says of each name which of these it has it from. The build says what stock Lean's says.

use super::{REFERENCE, run_in, write};
use std::path::Path;

/// (`buildLeanO`: by the toolchain's own `leanc`, which has a C compiler and `lean.h` on each system)
const LAKEFILE: &str = r#"import Lake
open Lake DSL System
package own
target c.o pkg : FilePath := do
  let src ← inputTextFile <| pkg.dir / "c.c"
  buildLeanO (pkg.buildDir / "c.o") src #[] #["-fPIC"]
lean_lib Its where
  precompileModules := true
  moreLinkObjs := #[c.o]
@[default_target]
lean_lib Uses where
  globs := #[.submodules `Uses]
"#;

/// C code that calls the runtime, makes and frees an object by itself, as `lean.h` has it (with the allocator that this one names), and calls a function and reads a constant of Lean's
/// modules by their names in C.
const C: &str = r#"#include <lean/lean.h>
LEAN_EXPORT uint32_t own_add(uint32_t a, uint32_t b) { return a + b; }
LEAN_EXPORT lean_obj_res own_twice(lean_obj_arg n) { lean_inc(n); return lean_nat_add(n, n); }
LEAN_EXPORT lean_obj_res own_pair(lean_obj_arg a, lean_obj_arg b) {
  lean_object *p = lean_alloc_ctor(0, 2, 0);
  lean_ctor_set(p, 0, a);
  lean_ctor_set(p, 1, b);
  return p;
}
LEAN_EXPORT lean_obj_res own_first(lean_obj_arg p) {
  lean_object *a = lean_ctor_get(p, 0);
  if (!lean_is_exclusive(p)) { lean_inc(a); lean_dec(p); return a; }
  lean_dec(lean_ctor_get(p, 1));
  lean_free_small_object(p);
  return a;
}
extern lean_object *l_List_range(lean_object *);
extern lean_object *l_Lean_versionStringCore;
LEAN_EXPORT lean_obj_res own_range(lean_obj_arg n) { return l_List_range(n); }
LEAN_EXPORT lean_obj_res own_version(lean_obj_arg unit) { lean_inc(l_Lean_versionStringCore); return l_Lean_versionStringCore; }
"#;

/// The library's module: Lean's names of each kind, from all of its libraries, are in its code. It registers an attribute, an option and a tactic, and Lake's `package` attribute is asked for.
const ITS: &str = r#"import Lean
import Lake
open Lean Meta Elab
@[extern "own_add"] opaque own.add (a b : UInt32) : UInt32
@[extern "own_twice"] opaque own.twice (n : Nat) : Nat
@[extern "own_pair"] opaque own.pair (a b : Nat) : Nat × Nat
@[extern "own_first"] opaque own.first (p : Nat × Nat) : Nat
@[extern "own_range"] opaque own.range (n : Nat) : List Nat
@[extern "own_version"] opaque own.version (u : Unit) : String
initialize counted : IO.Ref Nat ← IO.mkRef 7
register_option its.limit : Nat := { defValue := 5 }
initialize marked : TagAttribute ← registerTagAttribute `marked "a mark"
elab "its_tactic" : tactic => do
  counted.modify (· + (own.add 1 1).toNat)
  let g ← Lean.Elab.Tactic.getMainGoal
  g.assign (mkConst ``True.intro)
def Its.says : MetaM MessageData := do
  let e ← whnf (← mkAppM ``HAdd.hAdd #[mkNatLit 2, mkNatLit 3])
  return m!"{← counted.get} {its.limit.get (← getOptions)} {e} {← inferType e} {own.add 40 2}"
def Its.sum (n : Nat) : UInt32 := (List.range n).foldl (fun a i => own.add a i.toUInt32) 0
def Its.big (n : Nat) : Nat := own.twice (2 ^ n) + (toString n).length
def Its.lakes : String := s!"{Lake.defaultBuildDir} {Lake.packageAttr.attr.name} {Lake.LogLevel.warning}"
def Its.sorted (names : Array Name) : Array Name := names.qsort Name.lt
"#;

const USES: [(&str, &str); 3] = [
    (
        "Uses/Tactic.lean",
        r#"import Its
open Lean Meta
set_option its.limit 9
@[marked] theorem a : True := by its_tactic
run_meta logInfo (← Its.says)
run_meta logInfo m!"{marked.hasTag (← getEnv) ``a} {isAttribute (← getEnv) `marked}"
#eval show MetaM Nat from do return (← counted.get)
"#,
    ),
    (
        "Uses/Objects.lean",
        r#"import Its
#eval Its.sum 1000
#eval (List.range 70).map Its.big |>.getLast!
#eval (List.range 1000).foldl (fun n i => n + own.first (own.pair (2 ^ i) i)) 0 |>.log2
#eval let p := own.pair 3 (2 ^ 70); (own.first p, p.2)
#eval own.range 5
#eval own.version () == Lean.versionStringCore
"#,
    ),
    (
        "Uses/OfLakes.lean",
        r#"import Its
#eval Its.lakes
#eval Its.sorted #[`b.c, `a, `b, `a.z]
#eval show IO Unit from do
  let out ← IO.Process.output { cmd := (← IO.appPath).toString, args := #["--version"] }
  IO.println (out.exitCode, out.stdout.isEmpty)
"#,
    ),
];

/// What the build says with stock Lake and doesn't with `lake`, and the other way round.
pub(super) fn wrong(dir: &Path, lake: &Path, sysroot: (&str, &str)) -> Result<Vec<String>, String> {
    let _ = std::fs::remove_dir_all(dir);
    let mut said = Vec::new();
    for (side, env) in [("stock", &[sysroot, REFERENCE][..]), ("slean", &[sysroot])] {
        let ws = dir.join(side);
        for (file, text) in [("lakefile.lean", LAKEFILE), ("c.c", C), ("Its.lean", ITS)]
            .into_iter()
            .chain(USES)
        {
            write(&ws.join(file), text)?;
        }
        let o = run_in(&ws, lake, &["build"], env)?;
        let is_said = |l: &&str| l.starts_with("info: Uses/") || l.starts_with("error: ");
        let mut lines: Vec<String> = o.out.lines().filter(is_said).map(str::to_string).collect();
        lines.sort();
        lines.push(format!("exit {}", o.code));
        // (what stock Lean doesn't build says nothing of slean)
        if side == "stock" && (o.code, lines.len()) != (0, 13) {
            return Err(format!("stock Lake's build: {}{}", o.out, o.err));
        }
        said.push(lines);
    }
    let differs = |a: &[String], b: &[String], who: &str| -> Vec<String> {
        let only = a.iter().filter(|l| !b.contains(l));
        only.map(|l| format!("{who}'s only: {l}")).collect()
    };
    let mut wrong = differs(&said[0], &said[1], "stock Lean");
    wrong.extend(differs(&said[1], &said[0], "slean"));
    Ok(wrong)
}
