//! spec 014 FR16: `leanchecker` on the toolchain's own library. The tests link as the binary does
//! with `--features slean-runtime` (`cargo test -p slean-frontend --features slean-runtime --test
//! lazy`).

// The C entries of Lean's CaDiCaL bindings, which the binary links from slean-cadical.
use slean_base::name;
use slean_base::names::Name;
use slean_cadical as _;
use std::path::PathBuf;

/// Stock Lean's core library: slean's toolchain holds the core as a package pack, and no `.olean`
/// file.
fn library() -> Option<PathBuf> {
    slean_test_env::stock_lean().map(|p| p.join("lib/lean"))
}

/// spec 014 FR16: without `--fresh`, only the targets' constants (and the copies of the theorems
/// several modules declare) are decoded before the checks, the others when a check names one, and
/// the fast kernel accepts the module, as the reference does.
#[test]
fn only_the_targets_constants_are_decoded_before_the_checks() {
    let Some(lib) = library() else {
        return;
    };
    let target: Name = name!("Init.Data.List.Lemmas").into();
    let c = slean_frontend::leanchecker::fast::check(&[lib], &[target], false).expect("accepted");
    assert!(c.records > 100, "{c:?}");
    assert!(c.decoded.0 * 4 < c.decoded.1, "{c:?}");
}

/// spec 014 FR16, spec 017 FR53 (DEC-9 P2): with `--fresh`, a closure whose modules a package pack
/// holds (as a release's `lib/lean/core.slean` holds Lean's core, no `.olean` file beside it) is
/// read from the pack's rows, and the fast kernel accepts the same declarations as on the
/// modules' `.olean` files. The fast path failed on such a closure, and `leanchecker` replayed
/// every declaration on one thread instead.
#[test]
fn a_closure_a_package_pack_holds_is_read_from_its_rows() {
    let Some(lib) = library() else {
        return;
    };
    let target: Name = name!("Init.Core").into();
    let from_files = slean_frontend::leanchecker::fast::check(
        std::slice::from_ref(&lib),
        &[target.clone()],
        true,
    )
    .expect("accepted from the .olean files");
    // The package pack of the target's closure, alone in its directory.
    let closure = slean_olean::closure::open_closure(
        &slean_olean::closure::in_library(&lib),
        std::slice::from_ref(&target),
    )
    .expect("the closure");
    let packs: Vec<slean_pack::raw::Pack> = closure
        .iter()
        .map(|m| {
            let bytes = slean_pack::adapter::module_pack(&m.name, &m.image, None, Vec::new())
                .expect("a module pack");
            slean_pack::raw::Pack::of_bytes(bytes).expect("its pack")
        })
        .collect();
    let package = slean_pack::merge::package_of(packs.iter()).expect("the package pack");
    let dir = std::env::temp_dir().join(format!("slean-lchk-package-{}", std::process::id()));
    std::fs::create_dir_all(dir.join("Init")).expect("the pack's directory");
    std::fs::write(dir.join("core.slean"), package).expect("the package pack");
    let from_pack =
        slean_frontend::leanchecker::fast::check(std::slice::from_ref(&dir), &[target], true);
    let _ = std::fs::remove_dir_all(&dir);
    let from_pack = from_pack.expect("accepted from the package pack");
    assert_eq!(from_pack.modules, from_files.modules, "{from_pack:?}");
    assert_eq!(from_pack.records, from_files.records, "{from_pack:?}");
    assert_eq!(from_pack.decoded, from_files.decoded, "{from_pack:?}");
}

/// The packs of the modules of `closure` that `held` takes: each module's own pack, as
/// slean-pack writes it from the module's `.olean` files.
fn module_packs(
    closure: &[slean_olean::closure::ClosureModule],
    held: impl Fn(&Name) -> bool,
) -> Vec<slean_pack::raw::Pack> {
    closure
        .iter()
        .filter(|m| held(&m.name))
        .map(|m| {
            let bytes =
                slean_pack::adapter::module_pack(&m.name, &m.image, code(m).as_ref(), Vec::new())
                    .expect("a module pack");
            slean_pack::raw::Pack::of_bytes(bytes).expect("its pack")
        })
        .collect()
}

/// The code of a module that has it in files of its own.
fn code(m: &slean_olean::closure::ClosureModule) -> Option<slean_olean::Image> {
    let files = ["ir.sig", "ir"].map(|part| m.path.with_extension(part));
    let is_there = files.iter().all(|f| f.exists());
    is_there.then(|| slean_olean::Image::open_chain(&files).expect("the module's code"))
}

/// The closure of `target` in the toolchain's library `lib`, opened.
fn closure_of(lib: &std::path::Path, target: &Name) -> Vec<slean_olean::closure::ClosureModule> {
    slean_olean::closure::open_closure(
        &slean_olean::closure::in_library(lib),
        std::slice::from_ref(target),
    )
    .expect("the closure")
}

/// spec 014 FR16, spec 017 FR53, DEC-12: a closure whose modules several packs hold (a release's
/// `core.slean` with a package's own pack beside it, and a module's own `.slean` that overrides
/// them) is read from their rows, each pack's names through the ids the store gives them, and the
/// fast kernel accepts the same declarations as on the modules' `.olean` files, with `--fresh` and
/// without (a target a pack holds checked in the environment of its imports). The fast path declined
/// every such closure (one package pack at most, no module's own pack, no target in a pack without
/// `--fresh`), and `leanchecker` replayed every declaration on one thread instead.
#[test]
fn a_closure_several_packs_hold_is_read_from_their_rows() {
    let Some(lib) = library() else {
        return;
    };
    let target: Name = name!("Init.Core").into();
    let closure = closure_of(&lib, &target);
    // `Init.Prelude` and the modules after it up to the middle of the closure in `core.slean`, the
    // others but the target in the pack of an install, the target in its own `.slean`.
    let half: std::collections::HashSet<Name> = closure[..closure.len() / 2]
        .iter()
        .map(|m| m.name.clone())
        .collect();
    let first = module_packs(&closure, |n| half.contains(n));
    let second = module_packs(&closure, |n| !half.contains(n) && *n != target);
    let scratch = std::env::temp_dir().join(format!("slean-lchk-packs-{}", std::process::id()));
    let dir = slean_base::layout::Layout::by_default("p", &scratch.join("p")).lib;
    std::fs::create_dir_all(dir.join("Init")).expect("the packs' directory");
    std::fs::write(
        dir.join("core.slean"),
        slean_pack::merge::package_of(first.iter()).expect("the first package pack"),
    )
    .expect("core.slean");
    std::fs::write(
        dir.join(slean_pack::cdn::install::PACK_FILE),
        slean_pack::merge::packages_of(second.iter().map(|pack| ("p", pack)))
            .expect("the second package pack"),
    )
    .expect("the second package pack's file");
    let own_bytes = slean_pack::adapter::module_pack(
        &target,
        &closure
            .iter()
            .find(|m| m.name == target)
            .expect("the target")
            .image,
        None,
        Vec::new(),
    )
    .expect("the target's own pack");
    std::fs::write(dir.join("Init").join("Core.slean"), own_bytes).expect("Init/Core.slean");
    for fresh in [true, false] {
        let from_files = slean_frontend::leanchecker::fast::check(
            std::slice::from_ref(&lib),
            &[target.clone()],
            fresh,
        )
        .expect("accepted from the .olean files");
        let from_packs = slean_frontend::leanchecker::fast::check(
            std::slice::from_ref(&dir),
            &[target.clone()],
            fresh,
        );
        let from_packs = match from_packs {
            Ok(c) => c,
            Err(e) => {
                let _ = std::fs::remove_dir_all(&scratch);
                panic!("fresh {fresh}: declined from the packs: {e:?}");
            }
        };
        assert_eq!(
            from_packs.modules, from_files.modules,
            "fresh {fresh}: {from_packs:?}"
        );
        assert_eq!(
            from_packs.records, from_files.records,
            "fresh {fresh}: {from_packs:?}"
        );
        assert_eq!(
            from_packs.decoded, from_files.decoded,
            "fresh {fresh}: {from_packs:?}"
        );
    }
    let _ = std::fs::remove_dir_all(&scratch);
}

/// spec 010 FR58, spec 017 FR53, DEC-12: a closure whose every module is held in its own `.slean`
/// (a workspace slean built: a pack for each module, each of one row) is read from all of them,
/// their names mapped and their modules decoded on several threads, and the fast
/// kernel accepts the same declarations as on the modules' `.olean` files, with `--fresh` and
/// without. Those packs were mapped and decoded one after another, a pack's own decoding having
/// one row to share out: OpenAI's BSD workspace (23,617 modules) ran on one core for minutes.
#[test]
fn a_closure_of_modules_own_packs_is_read_from_all_of_them() {
    let Some(lib) = library() else {
        return;
    };
    let target: Name = name!("Init.Core").into();
    let closure = closure_of(&lib, &target);
    let dir = std::env::temp_dir().join(format!("slean-lchk-own-{}", std::process::id()));
    for m in &closure {
        let bytes = slean_pack::adapter::module_pack(&m.name, &m.image, None, Vec::new())
            .expect("a module pack");
        let at = slean_base::modname::path(&dir, &m.name, slean_base::part::Part::Slean);
        std::fs::create_dir_all(at.parent().expect("a directory")).expect("the module's directory");
        std::fs::write(at, bytes).expect("the module's own pack");
    }
    assert!(closure.len() > 2, "{}", closure.len());
    for fresh in [true, false] {
        let from_files = slean_frontend::leanchecker::fast::check(
            std::slice::from_ref(&lib),
            &[target.clone()],
            fresh,
        )
        .expect("accepted from the .olean files");
        let from_packs = slean_frontend::leanchecker::fast::check(
            std::slice::from_ref(&dir),
            &[target.clone()],
            fresh,
        );
        let from_packs = match from_packs {
            Ok(c) => c,
            Err(e) => {
                let _ = std::fs::remove_dir_all(&dir);
                panic!("fresh {fresh}: declined from the packs: {e:?}");
            }
        };
        assert_eq!(
            from_packs.modules, from_files.modules,
            "fresh {fresh}: {from_packs:?}"
        );
        assert_eq!(
            from_packs.records, from_files.records,
            "fresh {fresh}: {from_packs:?}"
        );
        assert_eq!(
            from_packs.decoded, from_files.decoded,
            "fresh {fresh}: {from_packs:?}"
        );
    }
    let _ = std::fs::remove_dir_all(&dir);
}

/// spec 014 FR90, FR91: what is wrong with a module that is checked is told whatever else is wrong: an import that
/// cannot be read, the module's own code gone or cut, its last part in another place. The replay's yes counts only
/// where nothing is wrong with the checked modules themselves.
#[test]
fn what_is_wrong_with_a_target_is_never_left_to_the_replay() {
    use slean_frontend::leanchecker::fast::{No, check};
    use slean_olean::writer::{Child, Compactor, ImageGraph};
    let Some(lib) = library() else {
        return;
    };
    let dir = std::env::temp_dir().join(format!("slean-lchk-wrong-{}", std::process::id()));
    std::fs::create_dir_all(dir.join("Init")).expect("the directory");
    let at = |f: &str| dir.join("Init").join(f);
    let put = |f: &str| {
        std::fs::copy(lib.join("Init").join(f), at(f)).expect("a file of the library");
    };
    let said = |fresh| {
        let target = name!("Init.Coe").into();
        match check(std::slice::from_ref(&dir), &[target], fresh) {
            Ok(_) => "accepted",
            Err(No::Unknown(_)) => "the replay's",
            Err(No::Refused { .. }) => "refused",
            Err(No::Altered(_)) => "altered",
        }
    };
    assert_eq!(said(false), "refused", "a target that isn't there");
    for m in ["Prelude", "Coe"] {
        for part in ["olean", "olean.server", "olean.private", "ir.sig", "ir"] {
            put(&format!("{m}.{part}"));
        }
    }
    // The target's first part with another hash in the name of a constant, and its last part by itself, at an
    // address below the first's.
    let (wrong, low) = {
        let img = slean_olean::Image::open_module(&at("Coe.olean")).expect("Init.Coe");
        let (first, last) = (&img.parts()[0], &img.parts()[2]);
        let data = slean_olean::ModuleData::read(&img, first.root()).expect("its data");
        let mut wrong = std::fs::read(at("Coe.olean")).expect("Coe.olean");
        wrong[(data.const_names[0].0 - first.base()) as usize + 24] ^= 1;
        let h = last.header();
        let (graph, root) = (ImageGraph { img: &img }, Child::Obj(last.root()));
        let low = Compactor::new(first.base() - (1 << 30)).write_part(
            &graph,
            root,
            &h.lean_version,
            &h.githash,
            h.flags,
            h.version,
        );
        (wrong, low.expect("the last part"))
    };
    let write = |f: &str, b: &[u8]| std::fs::write(at(f), b).expect("a file");
    let remove = |f: &str| std::fs::remove_file(at(f)).expect("a file");
    // (each: what is done to the files besides, what a right target then gets, and with `--fresh`)
    let cases: [(&str, &dyn Fn(), [&str; 2], &str); 5] = [
        ("nothing", &|| (), ["accepted"; 2], "Coe.ir"),
        (
            // (what it says isn't known then, by which the target's own lists go: the replay's yes wouldn't do, spec 014 FR112)
            "the import's code gone",
            &|| remove("Prelude.ir"),
            ["refused"; 2],
            "Prelude.ir",
        ),
        (
            "its code gone",
            &|| remove("Coe.ir"),
            ["accepted", "refused"],
            "Coe.ir",
        ),
        (
            "its code cut",
            &|| write("Coe.ir", &[0; 100]),
            ["accepted", "refused"],
            "Coe.ir",
        ),
        (
            "its last part elsewhere",
            &|| write("Coe.olean.private", &low),
            ["refused"; 2],
            "Coe.olean.private",
        ),
    ];
    for (what, spoil, right, spoilt) in cases {
        spoil();
        put("Coe.olean");
        assert_eq!([said(false), said(true)], right, "{what}");
        write("Coe.olean", &wrong);
        for fresh in [false, true] {
            assert!(
                ["altered", "refused"].contains(&said(fresh)),
                "{what}: {}",
                said(fresh)
            );
        }
        put(spoilt);
    }
    let _ = std::fs::remove_dir_all(&dir);
}

/// The start of a program that writes modules with constants that no kernel has seen (they import none of each other but those
/// they say).
const MAKE: &str = r#"module
meta import all Lean.Environment
meta import Lean
open Lean
meta section

def thm (n : Name) (value : Expr) (type := mkConst ``False) : ConstantInfo :=
  .thmInfo { name := n, levelParams := [], type, value, all := [n] }

unsafe def mayLoad_ : IO Unit := enableInitializersExecution
/-- (An import turns it off again.) -/
@[implemented_by mayLoad_] opaque mayLoad : IO Unit

/-- Writes the module `m` with `imports`: `ds` as the kernel adds them, and `cs` as they are. What its imports say of their constants is loaded, as wherever Lean writes a module. -/
def make (m : Name) (imports : List Name) (cs : List ConstantInfo) (ds : List Declaration := []) (prelude := true) : CoreM Unit := do
  mayLoad
  let env ← importModules (((if prelude then [`Init.Prelude] else []) ++ imports).map ({ module := · })).toArray {} (loadExts := true) (leakEnv := true)
  let k ← ds.foldlM (fun k d => ofExceptKernelException (k.addDecl {} d)) (env.setMainModule m).toKernelEnv
  let k := cs.foldl Lean.Kernel.Environment.add k
  writeModule (Lean.Environment.setCheckedSync env k |>.setMainModule m) (m.toString ++ ".olean")

run_cmd Elab.Command.liftCoreM do
  searchPathRef.modify fun p => (("./" : System.FilePath) :: p : List System.FilePath)
  let c (n : Name) := mkConst n
"#;

/// A small library that official Lean wrote in the test's run by [`MAKE`] and a program's end: as `.olean` files, each module in a
/// pack of its own, as slean's builds hold them, and all in one pack with what they import.
struct Made {
    /// What's held in each of the three ways: of another module "refused" would only say that it isn't found.
    modules: Vec<String>,
    stock: PathBuf,
    dir: PathBuf,
    held: [Vec<PathBuf>; 3],
}

impl Made {
    fn by(program: &str, modules: &[&str]) -> Option<Made> {
        Made::of(&[MAKE, program].concat(), "", modules)
    }

    /// By a whole program, which writes the modules into the directory `to` of the one it runs in.
    fn of(program: &str, to: &str, modules: &[&str]) -> Option<Made> {
        let stock = slean_test_env::stock_lean()?;
        // (two tests at once may have modules of the same names)
        static MADE: std::sync::atomic::AtomicUsize = std::sync::atomic::AtomicUsize::new(0);
        let n = MADE.fetch_add(1, std::sync::atomic::Ordering::Relaxed);
        let dir = std::env::temp_dir().join(format!("slean-lchk-made-{n}-{}", std::process::id()));
        std::fs::create_dir_all(&dir).expect("the directory");
        let lib = stock.join("lib/lean");
        let [own, one] = ["own", "one"].map(|d| dir.join(d));
        let held = [
            vec![dir.clone(), lib.clone()],
            vec![own.clone(), lib.clone()],
            vec![one.clone()],
        ];
        let made = Made {
            modules: modules.iter().map(|m| m.to_string()).collect(),
            stock,
            dir,
            held,
        };
        std::fs::write(made.dir.join("Make.lean"), program).expect("the program");
        let (right, said) = made.official("lean", &["Make.lean"]);
        assert!(right, "{said}");
        for m in modules.iter().filter(|_| !to.is_empty()) {
            let [from, here] = [to, ""].map(|d| made.dir.join(d).join(format!("{m}.olean")));
            std::fs::rename(from, here).expect("a module that the program wrote");
        }
        let [here, there] = [&made.dir, &lib].map(|d| slean_olean::closure::in_library(d));
        let names: Vec<Name> = modules.iter().map(Made::name).collect();
        let closure = slean_olean::closure::open_closure(&|m| here(m).or_else(|| there(m)), &names)
            .expect("the modules");
        std::fs::create_dir_all(&own).expect("the packs' directory");
        for m in closure.iter().filter(|m| here(&m.name).is_some()) {
            let pack =
                slean_pack::adapter::module_pack(&m.name, &m.image, code(m).as_ref(), vec![]);
            let at = slean_base::modname::path(&own, &m.name, slean_base::part::Part::Slean);
            std::fs::create_dir_all(at.parent().expect("a directory"))
                .expect("the pack's directory");
            std::fs::write(at, pack.expect("a module's pack")).expect("the module's own pack");
        }
        std::fs::create_dir_all(one.join("Init")).expect("the pack's directory");
        let packs = module_packs(&closure, |_| true);
        let package = slean_pack::merge::package_of(packs.iter()).expect("one pack of all");
        std::fs::write(one.join("core.slean"), package).expect("one pack of all");
        Some(made)
    }

    fn name(m: &&str) -> Name {
        slean_base::names::printed(m).collect()
    }

    /// Whether official Lean's `tool` is content, and what it says.
    fn official(&self, tool: &str, args: &[&str]) -> (bool, String) {
        let mut c = slean_test_env::tools::users_command(self.stock.join("bin").join(tool));
        c.args(args).env("LEAN_PATH", &self.dir);
        let out = c
            .current_dir(&self.dir)
            .output()
            .expect("run official Lean");
        let said = String::from_utf8_lossy(&out.stdout).into_owned();
        let said = said + &String::from_utf8_lossy(&out.stderr);
        (out.status.success(), said)
    }

    /// What slean's fast check says of `targets`, by the three ways to hold the library; `None`: it leaves the answer to the replay.
    fn says(&self, targets: &[&str], fresh: bool) -> [Option<bool>; 3] {
        use slean_frontend::leanchecker::fast::{No, check};
        for m in targets {
            assert!(self.modules.iter().any(|x| x == m), "{m} isn't held");
        }
        let names: Vec<Name> = targets.iter().map(Made::name).collect();
        let said = self.held.each_ref().map(|at| check(at, &names, fresh));
        let why = said.each_ref().map(|said| said.as_ref().err());
        // (shown where the test fails)
        println!("{targets:?}, fresh {fresh}: {why:?}");
        said.map(|said| match said {
            Ok(_) => Some(true),
            Err(No::Unknown(_)) => None,
            Err(_) => Some(false),
        })
    }

    /// Whether official Lean accepts each of `modules` by itself (with `--fresh`, with all that it imports): those that it refuses, and
    /// those of which slean's fast check leaves the answer to the replay, in one of the ways. Of the others it says the same.
    fn refused<'m>(&self, modules: &[&'m str], fresh: bool) -> [Vec<&'m str>; 2] {
        let [mut wrong, mut left] = [Vec::new(), Vec::new()];
        for &m in modules {
            let args = [&["--fresh"][..usize::from(fresh)], &[m]].concat();
            let right = self.official("leanchecker", &args).0;
            let said = self.says(&[m], fresh);
            let agrees = |yes: &Option<bool>| yes.is_none_or(|yes| yes == right);
            assert!(
                said.iter().all(agrees),
                "{args:?}: {said:?}, and official Lean {right}"
            );
            wrong.extend((!right).then_some(m));
            left.extend(said.contains(&None).then_some(m));
        }
        [wrong, left]
    }
}

impl Drop for Made {
    fn drop(&mut self) {
        let _ = std::fs::remove_dir_all(&self.dir);
    }
}

/// A program's end ([`MAKE`]): modules whose constants are all in `False`, each beside others of the same names.
const CIRCLES: &str = r#"
  let sorry_ := mkApp2 (mkConst ``sorryAx [0]) (c ``False) (c ``Bool.false)
  let defn (n : Name) (value : Expr) (all : List Name) : ConstantInfo :=
    .defnInfo { name := n, levelParams := [], type := c ``False, value, hints := .opaque, safety := .safe, all }
  make `R1 [] [thm `p sorry_, thm `q (c `p)]
  make `R2 [] [thm `p (c `q), thm `q (c `p)]
  make `R3 [`R1, `R2] [thm `bad (c `q)]
  -- one of the two in this module alone
  make `Q2 [] [thm `p (c `s), thm `s (c `p)]
  -- a circle of three
  make `S1 [] [thm `u sorry_, thm `v (c `u), thm `w (c `v)]
  make `S2 [] [thm `u (c `w), thm `v (c `u), thm `w (c `v)]
  -- one through a definition, which says that `p` is of its block
  make `D2 [] [defn `d (c `p) [`d, `p], thm `p (c `d)]
  make `D3 [`R1, `D2] [thm `bad (c `d)]
  -- one through two modules: only where all are added to one environment (`--fresh`)
  make `M0 [] [thm `p sorry_]
  make `M1 [] [thm `q sorry_, thm `p (c `q)]
  make `M2 [`M0] [thm `q (c `p)]
  make `M3 [`M0, `M1, `M2] [thm `bad (c `q)]
  -- none: other steps, and a theorem that an import has, too (`Replay` passes over it, whatever its proof is; but with
  -- `--fresh` it's the last copy, and rests on itself)
  make `T1 [] [thm `p sorry_, thm `r (c `p), thm `q (c `r)]
  make `T2 [`R1] [thm `p (c `s), thm `s (c `p)]
  -- one in a module that isn't checked, whose theorems a module over it has, too
  make `N0 [] [thm `a (c `b), thm `b (c `a)]
  make `N2 [`N0] [thm `a sorry_, thm `b sorry_]
  -- a theorem by another one that no import has: that comes later, from a module beside it
  make `X1 [] [thm `a (c `b)]
  make `X2 [] [thm `b sorry_]
  make `X3 [`X1, `X2] [thm `bad (c `a)]
  -- a theorem by another proof than another module's, which is wrong
  make `W1 [] [thm `w sorry_]
  make `W2 [] [thm `w (c ``Nat.zero)]
  -- a circle of definitions in a module of whose theorems another one has the last copies, none of which leads to the circle; and one in a
  -- module that isn't checked
  let nat (n : Name) (value : Expr) : ConstantInfo :=
    .defnInfo { name := n, levelParams := [], type := c ``Nat, value, hints := .regular 1, safety := .safe, all := [n] }
  make `K1 [] [thm `p sorry_, nat `f (c `g), nat `g (c `f)]
  make `K2 [] [thm `p (mkApp (.lam `x (c ``False) (.bvar 0) .default) sorry_)]
  make `K3 [`K1, `K2] [thm `bad (c `p)]
  make `K4 [`K1] [thm `t (mkApp2 (mkConst ``Eq.refl [1]) (c ``Nat) (c `f)) (mkApp3 (mkConst ``Eq [1]) (c ``Nat) (c `f) (c `f))]
  -- a type that isn't described as its constructor makes it: official Lean's `leanchecker` doesn't see it (lean4 #16730)
  let family : InductiveVal :=
    { name := `P, levelParams := [], type := .forallE `b (c ``Bool) (mkSort 1) .default, numParams := 1, numIndices := 0,
      all := [`P], ctors := [`P.mk], numNested := 0, isRec := false, isUnsafe := false, isReflexive := false }
  let mk : Constructor := { name := `P.mk, type := .forallE `b (c ``Bool) (mkApp (c `P) (c ``Bool.true)) .default }
  let made : Declaration := .inductDecl [] 0 [{ name := `P, type := family.type, ctors := [mk] }] false
  make `Forge [] [.inductInfo family] [made]
  make `Forge0 [`N0] [.inductInfo family] [made]
  -- such a type again, whose constructor names `d`; and `d` is checked by the proof of `t`, of which there are two
  let both := mkApp2 (c ``And) (c ``True) (c ``True)
  let and_ := mkApp4 (c ``And.intro) (c ``True) (c ``True) (c ``True.intro) (c ``True.intro)
  let five := mkRawNatLit 5
  let by_t := mkApp5 (mkConst ``And.rec [1]) (c ``True) (c ``True) (.lam `x both (c ``Nat) .default)
    (.lam `x (c ``True) (.lam `y (c ``True) five .default) .default) (c `t)
  let is_five := mkApp3 (mkConst ``Eq [1]) (c ``Nat) by_t five
  make `Y1 [] [thm `t and_ both]
  make `Y2 [] [thm `t (mkApp (.lam `h both (.bvar 0) .default) and_) both]
  make `Y3 [`Y1] [thm `d (mkApp2 (mkConst ``Eq.refl [1]) (c ``Nat) five) is_five]
  let mk : Constructor := { mk with type := .forallE `b (c ``Bool) (mkApp (c `P) (mkApp (.lam `h is_five (c ``Bool.true) .default) (c `d))) .default }
  make `ForgeY [`Y3] [.inductInfo family] [.inductDecl [] 0 [{ name := `P, type := family.type, ctors := [mk] }] false]
  -- a recursor that says it's unsafe: the replay passes over it, ours as official Lean's
  let type_ : Declaration := .inductDecl [] 0 [{ name := `U, type := mkSort 1, ctors := [{ name := `U.mk, type := c `U }] }] false
  let over ← importModules #[{ module := `Init.Prelude }] {}
  let some (.recInfo r) := (← ofExceptKernelException (over.toKernelEnv.addDecl {} type_)).find? `U.rec | throwError "no U.rec"
  make `Un [] [.recInfo { r with isUnsafe := true }] [type_]
  -- a name that's two things: no environment holds both
  let one (n : Nat) : Declaration :=
    .defnDecl { name := `one, levelParams := [], type := c ``Nat, value := mkRawNatLit n, hints := .opaque, safety := .safe }
  make `A1 [] [] [one 1]
  make `A2 [] [] [one 2]
  -- a module that has one theorem twice, as only somebody who writes a file by hand makes it: Lean goes by the last one
  make `Dup [] [thm `w sorry_]
  let (data, _) ← readModuleData "Dup.olean"
  saveModuleData "Dup.olean" `Dup
    { data with constNames := data.constNames ++ data.constNames, constants := data.constants ++ data.constants }
"#;

/// spec 014 FR16: no proof rests on itself by way of another module's copy, whether the modules are held in `.olean` files, each
/// in a pack of its own, or all in one. Two modules may have the same theorems; and where one of them proves `p` by `q` and `q`
/// by `p`, each of the two is right by the other module's. Official Lean adds a module's constants one after the other to those
/// that its imports have, and refuses such a module in any company; with `--fresh` it adds those of all modules, of each
/// theorem the last copy.
#[test]
fn no_proof_rests_on_itself_by_another_modules_copy() {
    let all = [
        "R1", "R2", "R3", "Q2", "S1", "S2", "D2", "D3", "M0", "M1", "M2", "M3", "T1", "T2", "N0",
        "N2", "X1", "X2", "X3", "K1", "K2", "K3", "K4",
    ];
    let others = [
        "W1", "W2", "Forge", "Forge0", "Un", "A1", "A2", "Dup", "Y1", "Y2", "Y3", "ForgeY",
    ];
    let Some(made) = Made::by(CIRCLES, &[&all[..], &others].concat()) else {
        return;
    };
    // Each by itself, and with all that it imports.
    let as_leans: Vec<&str> = all.into_iter().filter(|m| *m != "T2").collect();
    let [mut wrong, left] = made.refused(&as_leans, false);
    assert_eq!(wrong, ["R2", "Q2", "S2", "D2", "N0", "X1", "K1"]);
    assert!(left.is_empty(), "{left:?}");
    // spec 014 FR112: `T2` proves two theorems by one another, and one of them is its import's, too. Official Lean passes over that one, though whoever imports `T2` may go by it.
    assert!(made.official("leanchecker", &["T2"]).0);
    assert_eq!(made.says(&["T2"], false), [Some(false); 3]);
    wrong.push("T2");
    // spec 014 FR112: `N0` proves `a` by `b` and `b` by `a`, and `X1` its `a` by a `b` that it doesn't see. Official Lean goes by other modules' copies of the two, and accepts whoever is over
    // them. But what these two say of their constants goes by their own proofs; and so it says of the axiom behind `False` there that nobody uses it.
    let lies = [("N2", "a"), ("X3", "bad")];
    for (m, proof) in lies {
        assert!(made.official("leanchecker", &["--fresh", m]).0, "{m}");
        let uses = format!("import {m}\ntheorem u : False := {proof}\n#print axioms u\n");
        std::fs::write(made.dir.join("Uses.lean"), uses).expect("a file");
        let (right, said) = made.official("lean", &["Uses.lean"]);
        assert!(
            right && said == "'u' does not depend on any axioms\n",
            "{said}"
        );
        assert_eq!(made.says(&[m], true), [Some(false); 3], "{m}");
    }
    let others: Vec<&str> = (all.into_iter())
        .filter(|m| lies.iter().all(|lie| lie.0 != *m))
        .collect();
    let [with_all, left] = made.refused(&others, true);
    assert_eq!(
        with_all,
        [
            "R2", "R3", "Q2", "S2", "D2", "D3", "M3", "T2", "N0", "X1", "K1", "K3", "K4"
        ]
    );
    assert!(left.is_empty(), "{left:?}");
    // Several at once, in any order: official Lean checks each by itself. Whether it's right.
    let ask = |targets: &[&str]| {
        let right = !targets.iter().any(|m| wrong.contains(m));
        let said = made.says(targets, false);
        let agrees = |yes: &Option<bool>| yes.is_none_or(|yes| yes == right);
        assert!(said.iter().all(agrees), "{targets:?}: {said:?}");
        right
    };
    let sets: [&[&str]; 7] = [
        &["R1", "R2"],
        &["R1", "R2", "R3"],
        &["R1", "Q2"],
        &["S1", "S2"],
        &["R1", "D2", "D3"],
        &["R1", "T1", "T2"],
        &["M0", "M1", "M2", "M3"],
    ];
    for set in sets {
        for by in 0..set.len() {
            let mut some = set.to_vec();
            some.rotate_left(by);
            for _ in 0..2 {
                some.reverse();
                ask(&some);
            }
        }
    }
    let mut random = slean_base::random::Random::new(16);
    let mut refused = 0;
    for _ in 0..80 {
        let mut some: Vec<&str> = all.into_iter().filter(|_| random.chance(1, 4)).collect();
        random.shuffle(&mut some);
        if !some.is_empty() {
            refused += usize::from(!ask(&some));
        }
    }
    // What the kernel itself refuses is refused, whatever else in the run it can't say; and official Lean isn't asked.
    for (forged, others) in [
        ("Forge", &["M0", "M1", "M2", "M3"][..]),
        ("Forge", &["X1"]),
        ("Forge", &["N2"]),
        ("Forge0", &["M0", "M1", "M2", "M3"]),
        ("Forge0", &[]),
        ("Un", &["X1"]),
        // (`W1` before it, it's the second copy, looked at in a pass of its own)
        ("W2", &["W1", "X1"]),
        ("Forge", &["Dup"]),
        ("R2", &["Dup"]),
    ] {
        let mut some: Vec<&str> = others.to_vec();
        some.push(forged);
        for _ in 0..some.len() {
            some.rotate_left(1);
            for _ in 0..2 {
                some.reverse();
                assert_eq!(made.says(&some, false), [Some(false); 3], "{some:?}");
            }
        }
    }
    // A theorem whose type is right by another one's proof, of which there are two: Lean 4.37's kernel takes no proof of `And` apart for that, it makes one of its parts, so nobody
    // needs to know which of the two it is. (Up to Lean 4.36 such a run is the replay's.)
    let [wrong, left] = made.refused(&["Y1", "Y2", "Y3", "ForgeY"], false);
    assert_eq!((wrong, left), (vec!["ForgeY"], vec![]));
    assert_eq!(made.says(&["Y1", "Y2", "Y3"], false), [Some(true); 3]);
    assert_eq!(
        made.says(&["Y1", "Y2", "Y3", "ForgeY"], false),
        [Some(false); 3]
    );
    // (Of a name that's two things there's no one environment to check in: that run is the replay's before any check. A module that has a name twice is
    // refused for that.)
    assert_eq!(made.says(&["A1", "A2"], false), [None; 3]);
    assert_eq!(made.says(&["Forge", "A1", "A2"], false), [None; 3]);
    assert_eq!(made.says(&["Dup"], false), [Some(false); 3]);
    assert!(
        refused > 40 && refused < 75,
        "{refused} of 80 have a wrong one"
    );
}

/// A program's end ([`MAKE`]): `E1` says that its type `I` has a constructor `I.c`, and has none; `E2`, which is right, has an `I.c`, of
/// another type. What `U1` says of `I` is right by eta if `I.c` is there.
const FORGED: &str = r#"
  let type_ : InductiveVal :=
    { name := `I, levelParams := [], type := .sort 1, numParams := 0, numIndices := 0, all := [`I], ctors := [`I.c],
      numNested := 0, isRec := false, isUnsafe := false, isReflexive := false }
  make `E1 [] [.inductInfo type_]
  make `E2 [] [] [.inductDecl [] 0 [{ name := `J, type := .sort 1, ctors := [{ name := `I.c, type := c `J }] }] false]
  let all (b : Expr) : Expr := .forallE `x (c `I) (.forallE `y (c `I) b .default) .default
  let eq := all (mkApp3 (mkConst ``Eq [1]) (c `I) (.bvar 1) (.bvar 0))
  let rfl_ := .lam `x (c `I) (.lam `y (c `I) (mkApp2 (mkConst ``rfl [1]) (c `I) (.bvar 1)) .default) .default
  make `U1 [`E1] [thm `u1 rfl_ eq]
  make `U2 [`E2] [thm `u2 (c ``True.intro) (c ``True)]
"#;

/// spec 014 FR16: a type's constructors, which no term names, are such as its module sees, whatever else is checked beside it. Of a
/// type whose constructor its module lacks, official Lean's `leanchecker` can say nothing (`unknown constant`).
#[test]
fn a_type_has_no_constructor_that_its_module_lacks() {
    let modules = ["E1", "E2", "U1", "U2"];
    let Some(made) = Made::by(FORGED, &modules) else {
        return;
    };
    let [wrong, _] = made.refused(&modules, false);
    assert_eq!(wrong, ["E1", "U1"], "what official Lean refuses");
    for company in [["U1", "U2"], ["U2", "U1"], ["U1", "E2"], ["E2", "U1"]] {
        let said = made.says(&company, false);
        assert!(!said.contains(&Some(true)), "{company:?}: {said:?}");
    }
}

/// A program's end ([`MAKE`]): modules with a definition that isn't right and never ends when it's unfolded, and something that unfolds it.
const ENDLESS: &str = r#"
  let prop := mkSort 0
  let defn (n : Name) (type value : Expr) (safety := DefinitionSafety.safe) : ConstantInfo :=
    .defnInfo { name := n, levelParams := [], type, value, hints := .abbrev, safety, all := [n] }
  let tr := c ``True.intro
  let twice (t : Expr) : Expr := .lam `x t (mkApp (.bvar 0) (.bvar 0)) .default
  let nat := c ``Nat
  -- by itself, by one another, and by a type error
  make `L1 [] [defn `d prop (c `d), thm `p tr (c `d)]
  make `L2 [] [defn `d prop (c `e), defn `e prop (c `d), thm `p tr (c `d)]
  make `L3 [] [defn `d prop (mkApp (twice nat) (twice nat)), thm `p tr (c `d)]
  -- a type that is wrong, and terms that are right if it is
  let is (a b : Expr) := mkApp3 (mkConst ``Eq [1]) nat a b
  make `L4 [] [defn `D (mkSort 1) (.forallE `x (c `D) nat .default), defn `o nat (mkApp (twice (c `D)) (twice (c `D))),
    thm `p (mkApp2 (mkConst ``rfl [1]) nat (mkRawNatLit 0)) (is (c `o) (mkRawNatLit 0))]
  -- a second proof of what another module proves, which is looked at in a pass of its own: it unfolds what the first pass can't say anything of, for
  -- no import has its `a`
  make `E0 [] [defn `d prop (mkApp (twice (c `a)) (twice (c `a)))]
  make `E1 [`E0] [thm `w tr (c ``True)]
  make `E2 [`E0] [thm `w (mkApp (.lam `h (c `d) tr .default) tr) (c ``True)]
  -- unsafe and partial ones, which Lean passes over whatever they are: endless, of another type, named by one another; a type that's in a function
  -- into itself, an axiom, an opaque constant
  make `U1 [] [defn `d prop (c `d) .unsafe, defn `p (c `d) tr .unsafe, defn `w nat tr .unsafe]
  make `U2 [] [defn `d prop (c `d) .partial, defn `p (c `d) tr .partial, defn `w nat tr .partial]
  make `U3 [] [defn `d prop (c `e) .unsafe, defn `e prop (c `d) .partial, defn `p (c `d) tr .unsafe]
  make `U4 [] [.axiomInfo { name := `x, levelParams := [], type := tr, isUnsafe := true },
    .opaqueInfo { name := `o, levelParams := [], type := prop, value := c `o, isUnsafe := true, all := [`o] }]
  make `U5 [] [] [.inductDecl [] 0 [{ name := `B, type := mkSort 1, ctors := [{ name := `B.mk, type := .forallE `f (.forallE `x (c `B) nat .default) (c `B) .default }] }] true]
  -- what isn't passed over beside them: a wrong theorem, and right ones by what's unsafe or partial
  make `V1 [] [defn `d prop (c `d) .unsafe, defn `p (c `d) tr .unsafe, thm `bad tr]
  make `V2 [] [defn `w (c ``True) tr .unsafe, thm `t (c `w) (c ``True)]
  make `V3 [] [defn `w (c ``True) tr .partial, thm `t (c `w) (c ``True)]
  make `V4 [`U1] [thm `t tr (c `d)]
"#;

/// spec 014 FR4, FR16: a check of modules ends, also where a definition that isn't right would never end when it's unfolded; and what's unsafe or
/// partial is passed over, as by official Lean.
#[test]
fn no_check_goes_on_with_what_was_refused() {
    let all = [
        "L1", "L2", "L3", "L4", "E0", "U1", "U2", "U3", "U4", "U5", "V1", "V2", "V3", "V4",
    ];
    let Some(made) = Made::by(ENDLESS, &[&all[..], &["E1", "E2"]].concat()) else {
        return;
    };
    let (tell, ended) = std::sync::mpsc::channel();
    let asks = std::thread::spawn(move || {
        for fresh in [false, true] {
            let [wrong, left] = made.refused(&all, fresh);
            tell.send((vec![], wrong, left)).expect("somebody waits");
        }
        // (`E2` by itself doesn't end with official Lean either: it takes an import as it is)
        let mut some = ["E0", "E1", "E2"];
        for _ in 0..3 {
            some.rotate_left(1);
            for _ in 0..2 {
                some.reverse();
                tell.send((made.says(&some, false).to_vec(), vec![], vec![]))
                    .expect("somebody waits");
            }
        }
    });
    let next = || {
        let said = ended.recv_timeout(std::time::Duration::from_secs(120));
        said.expect("a check that ends")
    };
    for _ in 0..2 {
        let (_, wrong, left) = next();
        let all = ["L1", "L2", "L3", "L4", "E0", "V1", "V2", "V3", "V4"];
        assert_eq!((wrong, left), (all.to_vec(), vec![]));
    }
    // (`E0` names a constant that it doesn't see)
    for _ in 0..6 {
        assert_eq!(next().0, [Some(false); 3]);
    }
    asks.join().expect("asked");
}

/// A program's end ([`MAKE`]): the quotient package's constants as the kernel makes them, whole and split; with an `Eq`, without one, or with one
/// that they see in another module. None of the modules imports `Init.Prelude`.
const QUOTIENTS: &str = r#"
  let prop := mkSort 0
  let bare (m : Name) (imports : List Name) (cs : List ConstantInfo) (ds : List Declaration := []) := make m imports cs ds (prelude := false)
  let to (x a b : Expr) := .forallE `x x (.forallE `y a b .default) .default
  let fine (n : Name) := thm n (.lam `P prop (.lam `h (.bvar 0) (.bvar 0) .default) .default) (to prop (.bvar 0) (.bvar 1))
  let u := Level.param `u
  let sort := mkSort u
  let eq (a b c : Expr) := mkApp3 (mkConst `Eq [u]) a b c
  let equality : Declaration := .inductDecl [`u] 2 [{
    name := `Eq
    type := .forallE `α sort (to (.bvar 0) (.bvar 1) prop) .implicit
    ctors := [{ name := `Eq.refl, type := .forallE `α sort (.forallE `a (.bvar 0) (eq (.bvar 1) (.bvar 0) (.bvar 0)) .default) .implicit }] }] false
  let with_ ← ofExceptKernelException ((← importModules #[] {}).toKernelEnv.addDecl {} equality)
  let with_ ← ofExceptKernelException (with_.addDecl {} .quotDecl)
  let of (n : Name) : CoreM ConstantInfo := match with_.find? n with | some c => pure c | none => throwError "no {n}"
  let (q, mk, lift, ind) := (← of `Quot, ← of `Quot.mk, ← of `Quot.lift, ← of `Quot.ind)
  bare `Whole [] [ind, lift, mk, q] [equality]
  bare `EqOnly [] [fine `e] [equality]
  bare `NoEq [] [q]
  bare `NoEqMk [] [q, mk]
  bare `NoEqAll [] [q, mk, lift, ind]
  bare `Mk [] [mk] [equality]
  bare `Over [`EqOnly] [fine `o]
"#;

/// spec 014 FR16: whatever else is checked with it, no module's wrong constant goes unseen. (GitHub #66, by nom4dsoul, whose two files these are, as
/// they wrote them. `QA` has a constant that says it's `Quot.mk`, and `QC` has `Quot`: those between them counted for the module behind their own. So the
/// wrong theorem of `QB` was a module's that nobody asked about; or `QB` was looked at with another module's imports, which have what it lacks.)
#[test]
fn no_constant_counts_for_another_module() {
    let files = [
        (
            include_str!("issue_66/another_modules_constant.lean"),
            "quot_skip_repro",
            &["MFalse", "QA", "M0", "QB", "M1", "QC", "QD"][..],
        ),
        (
            include_str!("issue_66/another_modules_imports.lean"),
            "quot_vis_repro",
            &["QA", "M0", "QB", "M1", "QC", "QD"],
        ),
    ];
    for (program, to, all) in files {
        let Some(made) = Made::of(program, to, all) else {
            return;
        };
        // (`QA`'s forged constant official Lean passes over, and slean doesn't: DIFFERENCES.md.)
        let others: Vec<&str> = all.iter().copied().filter(|m| *m != "QA").collect();
        let [wrong, _] = made.refused(&others, false);
        assert_eq!(wrong, ["QB", "QC"]);
        // Official Lean checks each by itself: with `QB` among them none is right.
        let mut orders = vec![vec![]];
        for m in ["QA", "QB", "QC", "QD", "M1"] {
            for order in orders.clone() {
                for at in 0..=order.len() {
                    let mut with = order.clone();
                    with.insert(at, m);
                    orders.push(with);
                }
            }
        }
        for order in orders.iter().filter(|o| o.contains(&"QB")) {
            let said = made.says(order, false);
            assert!(!said.contains(&Some(true)), "{order:?}: {said:?}");
        }
    }
}

/// spec 014 FR16: a module's quotient constants need an `Eq` that the module sees, though none of them but `Quot.lift` names it: the kernel asks for
/// it, and beside a module that has one it found that.
#[test]
fn quotient_constants_need_an_eq_of_their_module() {
    let modules = ["Whole", "EqOnly", "NoEq", "NoEqMk", "NoEqAll", "Mk", "Over"];
    let Some(made) = Made::by(QUOTIENTS, &modules) else {
        return;
    };
    let all = ["Whole", "EqOnly", "NoEq", "NoEqMk", "NoEqAll", "Over"];
    let [wrong, _] = made.refused(&all, false);
    assert_eq!(wrong, ["NoEq", "NoEqMk", "NoEqAll"]);
    assert_eq!(made.refused(&all, true)[0], wrong);
    for bad in wrong {
        for beside in ["EqOnly", "Whole", "Over", "Mk"] {
            for targets in [[bad, beside], [beside, bad]] {
                let said = made.says(&targets, false);
                assert!(!said.contains(&Some(true)), "{targets:?}: {said:?}");
            }
        }
    }
}

/// A program's end ([`MAKE`]): an `Init.Prelude` of its own, which has a `String` and nothing that makes one of characters; `OfList`, which has that,
/// and what it makes is always empty; and `Forged` and `Sees`, which say that `"a"` is empty, the first without seeing `OfList`. `Early` and `Late` say
/// it, too, and declare all that's needed for it themselves: by their names' order official Lean before 4.37 comes to the theorem of `Early` before that.
const TEXTS: &str = r#"
  let bare (m : Name) (imports : List Name) (cs : List ConstantInfo) (ds : List Declaration := []) := make m imports cs ds (prelude := false)
  let to (a b : Expr) := Expr.forallE `x a b .default
  let ind (n : Name) (type : Expr) (ctors : List (Name × Expr)) (us : List Name := []) (ps := 0) : Declaration :=
    .inductDecl us ps [{ name := n, type, ctors := ctors.map fun (name, type) => { name, type } }] false
  let defn (n : Name) (type value : Expr) : ConstantInfo := .defnInfo { name := n, levelParams := [], type, value, hints := .abbrev, safety := .safe, all := [n] }
  let sort := mkSort (.succ (.param `u))
  let list (l : Level) (a : Expr) := mkApp (mkConst `List [l]) a
  let u := Level.param `u
  let chars := list 0 (c `Char)
  let empty := mkApp (c `String.mk) (mkApp (mkConst `List.nil [0]) (c `Char))
  let eq (u : Level) (a x y : Expr) := mkApp3 (mkConst `Eq [u]) a x y
  bare `Init.Prelude [] [] [
    ind `Nat (mkSort 1) [(`Nat.zero, c `Nat), (`Nat.succ, to (c `Nat) (c `Nat))],
    ind `List (.forallE `α sort sort .default) [(`List.nil, .forallE `α sort (list u (.bvar 0)) .implicit),
      (`List.cons, .forallE `α sort (to (.bvar 0) (to (list u (.bvar 1)) (list u (.bvar 2)))) .implicit)] [`u] 1,
    ind `Char (mkSort 1) [(`Char.mk, to (c `Nat) (c `Char))],
    ind `String (mkSort 1) [(`String.mk, to chars (c `String))],
    ind `Eq (.forallE `α (mkSort u) (to (.bvar 0) (to (.bvar 1) (mkSort 0))) .implicit)
      [(`Eq.refl, .forallE `α (mkSort u) (.forallE `a (.bvar 0) (eq u (.bvar 1) (.bvar 0) (.bvar 0)) .default) .implicit)] [`u] 2]
  IO.FS.createDirAll "Init"
  IO.FS.rename "Init.Prelude.olean" "Init/Prelude.olean"
  let parts := [defn `String.ofList (to chars (c `String)) (.lam `x chars empty .default),
    defn `Char.ofNat (to (c `Nat) (c `Char)) (.lam `x (c `Nat) (mkApp (c `Char.mk) (.bvar 0)) .default)]
  bare `OfList [`Init.Prelude] parts
  let wrong (n : Name) := thm n (mkApp2 (mkConst `Eq.refl [1]) (c `String) empty) (eq 1 (c `String) (.lit (.strVal "a")) empty)
  bare `Forged [`Init.Prelude] [wrong `e]
  bare `Sees [`OfList] [wrong `e]
  let names := (List.range 40).map fun k => Name.mkSimple s!"e{k}"
  let some early := names.find? fun n => n.quickLt `String.ofList && n.quickLt `Char.ofNat | throwError "no early name"
  let some late := names.find? fun n => !n.quickLt `String.ofList && !n.quickLt `Char.ofNat | throwError "no late name"
  bare `Early [`Init.Prelude] (parts ++ [wrong early])
  bare `Late [`Init.Prelude] (parts ++ [wrong late])
"#;

/// spec 014 FR16: a text is taken apart by what its module sees. The kernel asks for `String.ofList` and `Char.ofNat`, which no term with a text need
/// name, and beside a module that has them it found those, whatever they make of the characters.
#[test]
fn a_text_is_taken_apart_by_what_its_module_sees() {
    let modules = ["Init.Prelude", "OfList", "Forged", "Sees", "Early", "Late"];
    let Some(made) = Made::by(TEXTS, &modules) else {
        return;
    };
    // (that the last one's right by itself is `OfList`'s doing, whose `String.ofList` is a definition like any other)
    let [wrong, left] = made.refused(&modules, false);
    // (from 4.37 on official Lean comes to `String.ofList` and `Char.ofNat` first)
    let by_order = &["Early"][..usize::from(slean_test_env::MINOR < 37)];
    assert_eq!(wrong, [&["Forged"][..], by_order].concat());
    // (in which order a module's own constants come only the replay knows)
    assert_eq!(left, ["Forged", "Early", "Late"]);
    for beside in ["OfList", "Sees"] {
        for targets in [["Forged", beside], [beside, "Forged"]] {
            assert!(!made.official("leanchecker", &targets).0, "{targets:?}");
            let said = made.says(&targets, false);
            assert!(!said.contains(&Some(true)), "{targets:?}: {said:?}");
        }
    }
}

/// A program's end ([`MAKE`]): a right theorem that looks into `"a"`, over Lean's own `Init.Prelude`, by a name whose hash is smaller than all of its.
const OF_A_TEXT: &str = r#"
  let five := mkRawNatLit 5
  let taken := mkApp3 (mkConst ``String.rec [1]) (.lam `x (c ``String) (c ``Nat) .default)
    (.lam `x (c ``ByteArray) (.lam `h (mkApp (c ``ByteArray.IsValidUTF8) (.bvar 0)) five .default) .default) (.lit (.strVal "a"))
  make `Small [] [thm `x2678876 (mkApp2 (mkConst ``Eq.refl [1]) (c ``Nat) five) (mkApp3 (mkConst ``Eq [1]) (c ``Nat) taken five)]
"#;

/// spec 014 FR16: a right theorem that looks into a text is accepted with `--fresh`, too, whatever its name is. (Official Lean before 4.37 refuses it
/// there: it comes to it before `String.ofList`, by the order of the names' hashes. DIFFERENCES.md.)
#[test]
fn a_theorem_that_looks_into_a_text_is_right_by_any_name() {
    let Some(made) = Made::by(OF_A_TEXT, &["Small"]) else {
        return;
    };
    assert_eq!(
        made.official("leanchecker", &["Small"]),
        (true, String::new())
    );
    let (right, said) = made.official("leanchecker", &["--fresh", "Small"]);
    assert_eq!(right, slean_test_env::MINOR >= 37, "{said}");
    for fresh in [false, true] {
        assert_eq!(made.says(&["Small"], fresh), [Some(true); 3], "{fresh}");
    }
}

/// A program's end ([`MAKE`]): `T` rests on what `A` says of `used`, and neither on that one's proof nor on what else `A` has.
const NEEDED: &str = r#"
  let nat (n : Nat) := mkRawNatLit n
  let refl (n : Nat) := mkApp2 (mkConst ``rfl [1]) (c ``Nat) (nat n)
  let is (n : Nat) := mkApp3 (mkConst ``Eq [1]) (c ``Nat) (nat n) (nat n)
  let by_ (n : Nat) := .letE `h (is n) (refl n) (.bvar 0) false
  make `A [] [thm `used (by_ 7001) (is 7001), thm `other (by_ 7002) (is 7002)]
  make `T [`A] [thm `t (c `used) (is 7001)]
"#;

/// spec 014 FR16: of the pack of a module that isn't checked only what a check needs is read, and no yes rests on a row that says nothing right. Each
/// of its terms is made wrong by itself, the file's checksums right again, as only somebody can who means to (spec 017 FR74): where the check needs the term, the
/// answer isn't yes. Else it's as before, or, where a term that it needs lies in the same piece, an error: a wrong term can take those behind it along.
#[test]
fn no_yes_rests_on_a_wrong_row_of_an_import() {
    use slean_pack::terms::TermTables;
    use std::collections::BTreeSet;
    let Some(made) = Made::by(NEEDED, &["A", "T"]) else {
        return;
    };
    assert_eq!(made.official("leanchecker", &["T"]), (true, String::new()));
    let own = &made.held[1];
    let target = [Made::name(&"T")];
    let says = || slean_frontend::leanchecker::fast::check(own, &target, false);
    says().expect("accepted");
    let at = own[0].join("A.slean");
    let whole = std::fs::read(&at).expect("the import's pack");
    let pack = slean_pack::raw::Pack::of_bytes(whole.clone()).expect("a pack");
    let (tt, consts) = (TermTables::of(&pack).unwrap(), pack.consts().unwrap());
    // The rows that a constant's type is made of, or its proof.
    let of = |name: &str, proof: bool| {
        let named = |c: &u32| tt.is_name(consts.get(*c).unwrap().name, &Made::name(&name));
        let c = (0..consts.len()).rev().find(|c| named(c).unwrap());
        let c = consts.get(c.expect("the constant")).unwrap();
        let (mut rows, mut left) = (BTreeSet::new(), vec![if proof { c.value } else { c.ty }]);
        while let Some(e) = left.pop() {
            if rows.insert(e) {
                let parts = tt.expr(e).unwrap().subterms();
                left.extend(parts.into_iter().flatten().map(|e| e.0));
            }
        }
        rows
    };
    let needed = of("used", false);
    assert!(needed.len() > 3 && needed.is_subset(&of("used", true)));
    let n = (0..).take_while(|e| tt.expr(*e).is_ok()).count() as u32;
    let apart = slean_pack::form::changed::Apart::of(&whole).expect("a file");
    let piece = |row: u32| {
        apart
            .place(slean_pack::form::layout::Table::Expr, row)
            .expect("its piece")
            .0
    };
    let read: BTreeSet<usize> = needed.iter().map(|row| piece(*row)).collect();
    let mut not_needed = 0;
    for row in 0..n {
        let mut wrong = apart.clone();
        wrong.no_expression(row).expect("one of its rows");
        std::fs::write(&at, wrong.file()).expect("the wrong pack");
        let said = says();
        let may_be = match said.is_ok() {
            true => !needed.contains(&row),
            false => read.contains(&piece(row)),
        };
        assert!(may_be, "row {row}: {said:?}");
        not_needed += usize::from(said.is_ok());
    }
    assert!(not_needed > 5, "{not_needed} of {n}");
}

/// spec 014 FR90: `leanchecker` refuses a pack that finds something else by a name than it has, its checksums right again: entries of its three indexes, each changed by itself. The interpreter and an
/// import find a module, a constant and a function by these, and a check goes by the tables. (md-block, Dec 29, 2026: nobody looked at the index of functions.)
#[test]
fn a_pack_finds_by_a_name_what_it_has() {
    use slean_frontend::leanchecker::fast::check;
    use slean_pack::form::changed::Apart;
    use slean_pack::form::layout::{self, Array, Table, module};
    let Some(lib) = library() else {
        return;
    };
    let dir = std::env::temp_dir().join(format!("slean-lchk-by-name-{}", std::process::id()));
    std::fs::create_dir_all(dir.join("Init")).expect("the directory");
    let target = [name!("Init.Coe").into()];
    let there = slean_olean::closure::in_library(&lib);
    let closure = slean_olean::closure::open_closure(&there, &target).expect("the modules");
    let packs = module_packs(&closure, |_| true);
    let package = slean_pack::merge::package_of(packs.iter()).expect("one pack of all");
    let whole = Apart::of(&package).expect("a file");
    let at = dir.join("core.slean");
    let says = |its: &Apart, fresh| {
        std::fs::write(&at, its.file()).expect("the pack");
        let said = check(std::slice::from_ref(&dir), &target, fresh);
        said.map(|_| ()).map_err(|no| format!("{no:?}"))
    };
    let pack = slean_pack::raw::Pack::of_bytes(package).expect("a pack");
    let names = slean_pack::terms::TermTables::of(&pack).expect("its names");
    let modules = pack.modules().expect("its modules");
    let row = |m: u32| modules.get(m).expect("a module");
    let is_it = |m: &u32| names.is_name(row(*m).name, &target[0]).expect("a name");
    let its = (0..modules.len()).find(is_it).expect("the module");
    // Which constants and functions are the target's: the functions of a module end where the next one's begin.
    let first = |m: u32| {
        let mut its = whole.clone();
        let word = its.word_of_module(m, module::FUNCTIONS).expect("its row");
        u32::from_le_bytes((&*word).try_into().expect("4 bytes"))
    };
    let functions = first(its)..if its + 1 < modules.len() {
        first(its + 1)
    } else {
        u32::MAX
    };
    let has = |table: Table, n: u32| match table {
        Table::ConstIndex => row(its)
            .consts
            .iter()
            .any(|(from, to)| (*from..*to).contains(&n)),
        _ => functions.contains(&n),
    };
    // Each: what's changed, whether it's the target's, and the file.
    let mut random = slean_base::random::Random::new(90);
    let mut cases = Vec::new();
    for (table, columns) in [(Table::ConstIndex, 2), (Table::CodeIndex, 3)] {
        // A piece's entries: a hash, by how much it's above the piece's first one, the row that has it, and a function's name.
        let entries = |piece: usize| {
            let (b, mut at, mut all) = (&whole.pieces[piece], 0, Vec::new());
            while at < b.len() {
                all.push(layout::number(b, &mut at).expect("a number"));
            }
            let n = all.len() / columns;
            let mut its = Vec::<Vec<u64>>::new();
            for i in 0..n {
                let mut one: Vec<u64> = (0..columns).map(|k| all[k * n + i]).collect();
                if let Some(before) = its.last() {
                    // (of one hash each says how much its row is above the one before)
                    one[1] += if one[0] == 0 { before[1] } else { 0 };
                    one[0] += before[0];
                }
                its.push(one);
            }
            its
        };
        let piece = |its: &[Vec<u64>]| {
            let mut b = Vec::new();
            for k in 0..columns {
                for (i, one) in its.iter().enumerate() {
                    let before = i.checked_sub(1).map(|before| &its[before]);
                    let above = match (k, before) {
                        (0, Some(before)) => before[0],
                        (1, Some(before)) if before[0] == one[0] => before[1],
                        _ => 0,
                    };
                    layout::put_number(&mut b, one[k] - above);
                }
            }
            b
        };
        let pieces: Vec<_> = whole.pieces_of(table).map(|p| (p, entries(p))).collect();
        for (p, its) in &pieces {
            assert_eq!(piece(its), whole.pieces[*p], "{table:?}, piece {p}");
        }
        let last = pieces.iter().flat_map(|(_, its)| its).map(|one| one[1]);
        let last = last.max().expect("some row");
        for is_the_targets in [false, true] {
            // (whoever looks for a hash goes by halves: all stay in their order)
            let mut of = |what: &str, k: usize, change: &dyn Fn(u64) -> u64| {
                let changed = |(p, i): (usize, usize)| {
                    let mut its = pieces[p].1.clone();
                    its[i][k] = change(its[i][k]);
                    // (and no row is changed to one that isn't there: that's another mistake, which the first look finds)
                    (its.is_sorted() && its[i][1] <= last).then_some(its)
                };
                let all = pieces
                    .iter()
                    .enumerate()
                    .flat_map(|(p, (_, its))| (0..its.len()).map(move |i| (p, i)));
                let of =
                    all.filter(|(p, i)| has(table, pieces[*p].1[*i][1] as u32) == is_the_targets);
                let of: Vec<_> = of.filter(|its| changed(*its).is_some()).collect();
                assert!(
                    !of.is_empty(),
                    "{table:?}, {what}, the target's: {is_the_targets}"
                );
                let some = [
                    0,
                    of.len() / 2,
                    of.len() - 1,
                    random.below(of.len() as u64) as usize,
                ];
                for i in some {
                    let what = format!("{table:?}, {what}, entry {i} of {}", of.len());
                    let mut wrong = whole.clone();
                    wrong.pieces[pieces[of[i].0].0] =
                        piece(&changed(of[i]).expect("it's in order"));
                    cases.push((what, is_the_targets, wrong));
                }
            };
            of("another hash", 0, &|hash| hash + 1);
            of("another row", 1, &|row| row ^ 1);
            if columns == 3 {
                of("another name", 2, &|name| name ^ 1);
            }
        }
    }
    // (pairs of a hash and a module's row. A module that isn't found by its name can't be checked at all, which is told before)
    for (byte, what) in [(0, "another hash"), (4, "another row")] {
        for m in [its, 0] {
            let mut wrong = whole.clone();
            let pairs = wrong
                .entries(Array::ModulesByName, 8)
                .expect("the modules by their names");
            let mut pairs = pairs.chunks_exact_mut(8);
            let pair = pairs
                .find(|pair| pair[4..] == m.to_le_bytes())
                .expect("the module's");
            pair[byte] ^= 1;
            cases.push((format!("module {m}, {what}"), m == its, wrong));
        }
    }
    assert!(its > 0 && cases.len() == 44, "{} cases", cases.len());
    for fresh in [false, true] {
        assert_eq!(says(&whole, fresh), Ok(()));
        // (without `--fresh` nobody checks an import)
        for (what, is_the_targets, wrong) in &cases {
            let is_checked = fresh || *is_the_targets;
            match says(wrong, fresh) {
                Err(said) if what.starts_with("module") => assert!(!said.is_empty(), "{what}"),
                Err(said) => assert!(said.contains("the file says two things"), "{what}: {said}"),
                Ok(()) => assert!(!is_checked, "{what}: it's taken for right"),
            }
        }
    }
    let _ = std::fs::remove_dir_all(&dir);
}

/// A program's end ([`MAKE`]): modules whose lists say something else of their constants than what follows from these. Each list is written by hand.
const LISTS: &str = r#"
  let exts ← persistentEnvExtensionsRef.get
  let ext (s : String) : IO Name := match exts.findSome? fun e => if e.name.toString.endsWith s then some e.name else none with
    | some n => pure n
    | none => throw (IO.userError s)
  let (axiomsExt, kindsExt) := (← ext "exportedAxiomsExt", ← ext "privateConstKindsExt")
  let rests (n : Name) (axioms : Array Name) : EnvExtensionEntry := unsafe unsafeCast (n, axioms)
  let was (n : Name) (k : ConstantKind) : EnvExtensionEntry := unsafe unsafeCast (n, k)
  let of (e : EnvExtensionEntry) : Name := (unsafe unsafeCast e : Name × Unit).1
  let sorted (all : Array EnvExtensionEntry) := all.qsort fun a b => (of a).quickCmp (of b) == .lt
  -- a part of a module, with these lists in place of its own
  let with_ (d : ModuleData) (lists : List (Name × Array EnvExtensionEntry)) : ModuleData :=
    { d with entries := d.entries.filter (fun e => e.1 != axiomsExt && e.1 != kindsExt) ++ lists.toArray }
  -- the module `m` as `o`
  let say (m o : Name) (lists : List (Name × Array EnvExtensionEntry)) : IO Unit := do
    saveModuleData (o.toString ++ ".olean") o (with_ (← readModuleData (m.toString ++ ".olean")).1 lists)
  let axiom_ (n : Name) : Declaration := .axiomDecl { name := n, levelParams := [], type := c ``False, isUnsafe := false }
  let proves (n : Name) (value : Expr) (type := c ``False) : Declaration := .thmDecl { name := n, levelParams := [], type, value }
  make `F0 [] [] [axiom_ `cheat, axiom_ `other, proves `wrong (c `cheat), proves `fine (c ``True.intro) (c ``True)]
  let f (cheat other wrong fine : Array Name) := sorted #[rests `cheat cheat, rests `other other, rests `wrong wrong, rests `fine fine]
  let right := f #[`cheat] #[`other] #[`cheat] #[]
  say `F0 `F [(axiomsExt, right)]
  say `F0 `FNone [(axiomsExt, f #[] #[] #[] #[])]
  say `F0 `FLess [(axiomsExt, f #[`cheat] #[`other] #[] #[])]
  say `F0 `FAnother [(axiomsExt, f #[`cheat] #[`other] #[`other] #[])]
  say `F0 `FMore [(axiomsExt, f #[`cheat] #[`other] #[`cheat, `other] #[])]
  say `F0 `FOfAnAxiom [(axiomsExt, f #[] #[`other] #[`cheat] #[])]
  say `F0 `FTwice [(axiomsExt, right.flatMap fun e => #[e, e])]
  say `F0 `FOtherOrder [(axiomsExt, right.reverse)]
  say `F0 `FTwoLists [(axiomsExt, right), (axiomsExt, f #[] #[] #[] #[])]
  say `F0 `FTwoListsToo [(axiomsExt, f #[] #[] #[] #[]), (axiomsExt, right)]
  say `F0 `FOfAnothers [(axiomsExt, sorted (right.push (rests ``True.intro #[])))]
  say `F0 `FOfNobodys [(axiomsExt, sorted (right.push (rests `nobody #[])))]
  say `F0 `FKind [(axiomsExt, right), (kindsExt, #[was `cheat .thm])]
  -- of a name that the module doesn't declare: nobody comes by that entry, unless the module says that it has code of this name
  say `F0 `FKindOfNobodys [(axiomsExt, right), (kindsExt, #[was `nobody .thm])]
  let d := with_ (← readModuleData "F0.olean").1 [(axiomsExt, right), (kindsExt, #[was `nobody .thm])]
  saveModuleData "FKindOfCode.olean" `FKindOfCode { d with extraConstNames := #[`nobody] }
  -- a list of pairs, and of what else begins with a name and a number: in a pack a term or a name is no value, and in files it's the same list
  let five : Declaration := .defnDecl { name := `five, levelParams := [], type := mkSort 0, value := c ``True, hints := .abbrev, safety := .safe }
  make `D0 [] [] [five]
  let said (e : EnvExtensionEntry) : List (Name × Array EnvExtensionEntry) := [(axiomsExt, #[rests `five #[]]), (kindsExt, #[e])]
  say `D0 `D (said (was `five .defn))
  let term : Expr := c `five
  let name : Name := .num `five 0
  let three : ConstantVal := { name := `five, levelParams := [], type := mkSort 0 }
  say `D0 `DTerm (said (unsafe unsafeCast term))
  say `D0 `DName (said (unsafe unsafeCast name))
  say `D0 `DThree (said (unsafe unsafeCast three))
  -- some say nothing of a constant
  say `F0 `FMissing [(axiomsExt, right.filter (of · != `wrong))]
  say `F0 `FNoList []
  -- of a constant that nobody checked slean says that it's an axiom of its own; and what a constant was declared as
  say `F0 `FByItself [(axiomsExt, f #[`cheat] #[`other] #[`cheat] #[`fine])]
  say `F0 `FKinds [(axiomsExt, right), (kindsExt, sorted #[was `cheat .axiom, was `wrong .thm])]
  -- over another module
  make `G0 [`F] [] [proves `more (c `wrong)]
  say `G0 `G [(axiomsExt, #[rests `more #[`cheat]])]
  say `G0 `GLess [(axiomsExt, #[rests `more #[]])]
  -- over one whose list lies: Lean goes by that list, and so `H` says that a proof of `False` rests on nothing
  make `Lies0 [] [] [axiom_ `untold]
  say `Lies0 `Lies [(axiomsExt, #[rests `untold #[]])]
  make `H0 [`Lies] [] [proves `by_untold (c `untold)]
  say `H0 `H [(axiomsExt, #[rests `by_untold #[]])]
  -- over one whose list has something else than axioms: what it says of `cheat` can't be read. (Lean itself would read it, and crash, if it wrote the importer.)
  say `F0 `Odd [(axiomsExt, sorted #[was `cheat .thm, rests `other #[`other], rests `wrong #[`cheat], rests `fine #[]])]
  make `OverF [`F] [] [proves `more (c `cheat)]
  let d := with_ (← readModuleData "OverF.olean").1 [(axiomsExt, #[rests `more #[`cheat]])]
  saveModuleData "OverOdd.olean" `OverOdd { d with imports := d.imports.map fun i => if i.module == `F then { i with module := `Odd } else i }
  -- over two that have a theorem by proofs that rest on different axioms: the first one that's imported counts, whichever it is
  let by_ (m a : Name) : CoreM Unit := do
    make (m.appendAfter "0") [] [] [axiom_ a, proves `both (c a)]
    say (m.appendAfter "0") m [(axiomsExt, sorted #[rests a #[a], rests `both #[a]])]
  by_ `By1 `a1
  by_ `By2 `a2
  for (m, imports, first, second) in [(`Over12, [`By1, `By2], `a1, `a2), (`Over21, [`By2, `By1], `a2, `a1)] do
    make (m.appendAfter "0") imports [] [proves `of_both (c `both)]
    say (m.appendAfter "0") m [(axiomsExt, #[rests `of_both #[first]])]
    say (m.appendAfter "0") (m.appendAfter "Second") [(axiomsExt, #[rests `of_both #[second]])]
  -- over two of these that say nothing at all: then Lean looks at the theorem, and that's the last one's
  say `By10 `Bare1 []
  say `By20 `Bare2 []
  for (m, imports, last, other) in [(`Bare12, [`Bare1, `Bare2], `a2, `a1), (`Bare21, [`Bare2, `Bare1], `a1, `a2)] do
    make (m.appendAfter "0") imports [] [proves `of_both (c `both)]
    say (m.appendAfter "0") m [(axiomsExt, #[rests `of_both #[last]])]
    say (m.appendAfter "0") (m.appendAfter "First") [(axiomsExt, #[rests `of_both #[other]])]
  -- over one of these and one that has the name as an axiom: the theorem stays, wherever it comes
  make `Bare30 [] [] [axiom_ `both]
  say `Bare30 `Bare3 []
  for (m, imports) in [(`Bare13, [`Bare1, `Bare3]), (`Bare31, [`Bare3, `Bare1])] do
    make (m.appendAfter "0") imports [] [proves `of_both (c `both)]
    say (m.appendAfter "0") m [(axiomsExt, #[rests `of_both #[`a1]])]
    say (m.appendAfter "0") (m.appendAfter "Axiom") [(axiomsExt, #[rests `of_both #[`both]])]
  -- a type and its constructor name one another, so the one that's asked last says less; and they are asked in the order of the file, where either may be the first one
  let over ← importModules #[{ module := `Init.Prelude }] {}
  let odd : Declaration := .axiomDecl { name := `Odd, levelParams := [], type := mkSort 0, isUnsafe := false }
  let circle (t : Name) : Declaration :=
    .inductDecl [] 0 [{ name := t, type := mkSort 1, ctors := [{ name := t ++ `mk, type := .forallE `h (mkApp3 (mkConst ``Eq [1]) (mkSort 0) (c `Odd) (c `Odd)) (c t) .default }] }] false
  let first (t : Name) : CoreM (Option Name) := do
    let k ← [odd, circle t].foldlM (fun k d => ofExceptKernelException (k.addDecl {} d)) over.toKernelEnv
    return (k.constants.foldStage2 (fun names n _ => names.push n) #[]).find? t.isPrefixOf
  let names := (List.range 40).map fun k => Name.mkSimple s!"T{k}"
  for (o, last, right, other) in [(`CType, Name.anonymous, #[`Odd], #[]), (`CMk, `mk, #[], #[`Odd])] do
    let some t ← names.findM? fun t => return (← first t) == some (t ++ last) | throwError "no such name"
    make (o.appendAfter "0") [] [] [odd, circle t]
    let says (type : Array Name) := sorted #[rests `Odd #[`Odd], rests t type, rests (t ++ `mk) #[`Odd], rests (t ++ `rec) #[`Odd]]
    say (o.appendAfter "0") o [(axiomsExt, says right)]
    say (o.appendAfter "0") (o.appendAfter "Other") [(axiomsExt, says other)]
  -- one in parts: what a single one of them says
  IO.FS.writeFile "P.lean" "module\nprelude\npublic import Init.Prelude\npublic section\naxiom cheat : False\ntheorem wrong : False := cheat\ndef code (n : Nat) : Nat := n\n"
  let out ← IO.Process.output { cmd := (← IO.appPath).toString, args := #["P.lean", "-o", "P.olean"] }
  unless out.exitCode == 0 do throwError out.stdout ++ out.stderr
  let data := ["", ".server", ".private"].map (".olean" ++ ·)
  let code := [".ir.sig", ".ir"]
  let lies := sorted #[rests `cheat #[], rests `wrong #[], rests `code #[]]
  for (o, part) in [(`PFirst, data[0]!), (`PServer, data[1]!), (`PLast, data[2]!), (`PSig, code[0]!), (`PCode, code[1]!)] do
    for files in [data, code] do
      let ps ← readModuleDataParts (files.map fun f => (("P" ++ f : String) : System.FilePath)).toArray
      let ps := files.toArray.zip (ps.map (·.1)) |>.map fun (f, d) => (((o.toString ++ f : String) : System.FilePath), if f == part then with_ d [(axiomsExt, lies)] else d)
      saveModuleDataParts o ps
  -- two that Lean writes itself, as `lean -o` does: it leaves out a theorem that it made while it elaborated a proof; and it notes that `v` is a theorem, whose statement is wrong then
  for (o, text) in [
      (`Unsaid, "prelude\nimport Init.WFTactics\ndef ack : (n m : Nat) → Nat\n  | 0, y => y + 1\n  | x + 1, 0 => ack x 1\n  | x + 1, y + 1 => ack x (ack (x + 1) y)\ntermination_by x y => (x, y)\ntheorem t (x y : Nat) : ack x y = ack x y := by\n  induction x, y using ack.induct_unfolding <;> rfl\n"),
      (`NoSuch, "module\nprelude\npublic import Init.Core\n#guard_msgs (drop error) in\npublic theorem v (x : Nat) (y : Bool) : x = y := sorry\n")] do
    IO.FS.writeFile s!"{o}.lean" text
    let out ← IO.Process.output { cmd := (← IO.appPath).toString, args := #[s!"{o}.lean", "-o", s!"{o}.olean"] }
    unless out.exitCode == 0 do throwError out.stdout ++ out.stderr
  -- the same entry of a name that this one doesn't declare; and it's the name of code, which the module's code alone says
  for (o, name) in [(`PKindOfNobodys, #[]), (`PKindOfCode, #[`nobody])] do
    for files in [data, code] do
      let ps ← readModuleDataParts (files.map fun f => (("P" ++ f : String) : System.FilePath)).toArray
      let ps := files.toArray.zip (ps.map (·.1)) |>.map fun (f, d) =>
        let kinds : Array EnvExtensionEntry := (d.entries.filter (·.1 == kindsExt)).flatMap (·.2)
        let d := if files == data then { d with entries := d.entries.filter (·.1 != kindsExt) |>.push (kindsExt, sorted (kinds.push (was `nobody .thm))) } else d
        (((o.toString ++ f : String) : System.FilePath), if f == code[1]! then { d with extraConstNames := d.extraConstNames ++ name } else d)
      saveModuleDataParts o ps
"#;

/// spec 014 FR112: `leanchecker` refuses a module that says something else of its constants than what follows from them, whichever way it's held: what each rests on, which `#print axioms`
/// believes, and what it was declared as, which `#print` believes. (adversarial-tests, Dec 29, 2026: `#print axioms` said "does not depend on any axioms" of a proof of `False` by an axiom, and
/// `leanchecker` looked at the constants alone, as official Lean's does. Which modules are right here is worked out by hand.)
#[test]
fn what_a_module_says_of_its_constants_follows_from_them() {
    let right = [
        "F",
        "FByItself",
        "FKinds",
        // (Lean leaves out some of the constants, and notes what a theorem is before it has the theorem)
        "FMissing",
        "FNoList",
        "FKindOfNobodys",
        "PKindOfNobodys",
        "D",
        "Unsaid",
        "NoSuch",
        "G",
        "H",
        "By1",
        "By2",
        "Over12",
        "Over21",
        "Bare12",
        "Bare21",
        "CType",
        "CMk",
        "P",
    ];
    let wrong = [
        "FNone",
        "FLess",
        "FAnother",
        "FMore",
        "FOfAnAxiom",
        "FTwice",
        "FOtherOrder",
        "FTwoLists",
        "FTwoListsToo",
        "FOfAnothers",
        "FOfNobodys",
        "FKind",
        "FKindOfCode",
        "PKindOfCode",
        "DTerm",
        "DName",
        "DThree",
        "GLess",
        "Lies",
        "Odd",
        "OverOdd",
        "Over12Second",
        "Over21Second",
        "Bare12First",
        "Bare21First",
        "CTypeOther",
        "CMkOther",
        "PFirst",
        "PServer",
        "PLast",
        "PSig",
        "PCode",
    ];
    let others = [
        "Bare1",
        "Bare2",
        "Bare3",
        "Bare13",
        "Bare31",
        "Bare13Axiom",
        "Bare31Axiom",
    ];
    let Some(made) = Made::by(LISTS, &[&right[..], &wrong[..], &others].concat()) else {
        return;
    };
    for m in right {
        assert_eq!(made.says(&[m], false), [Some(true); 3], "{m}");
        // (with `--fresh` its imports are checked, too)
        assert_eq!(made.says(&[m], true), [Some(m != "H"); 3], "--fresh {m}");
    }
    // (each by its own imports' order, whichever is checked beside it)
    for two in [["Over12", "Over21"], ["Bare12", "Bare21"]] {
        assert_eq!(made.says(&two, false), [Some(true); 3], "{two:?}");
    }
    for m in wrong {
        assert_eq!(made.says(&[m], false), [Some(false); 3], "{m}");
    }
    // (a theorem and an axiom of one name: the replay says whether the constants are right)
    for (m, said) in [
        ("Bare13", None),
        ("Bare31", None),
        ("Bare13Axiom", Some(false)),
        ("Bare31Axiom", Some(false)),
    ] {
        assert!(made.official("leanchecker", &[m]).0, "official Lean's: {m}");
        assert_eq!(made.says(&[m], false), [said; 3], "{m}");
    }
    // (the code of a module that has a pack of its own can lie in files beside it, `leanir`'s, spec 017 FR54)
    let apart = made.dir.join("apart");
    std::fs::create_dir_all(&apart).expect("the directory");
    for (m, is_right) in [
        ("P", true),
        ("PKindOfNobodys", true),
        ("PSig", false),
        ("PCode", false),
        ("PKindOfCode", false),
    ] {
        let data = slean_olean::Image::open_module(&made.dir.join(format!("{m}.olean")));
        let name = Made::name(&m);
        let pack = slean_pack::adapter::module_pack(&name, &data.expect("its data"), None, vec![]);
        std::fs::write(apart.join(format!("{m}.slean")), pack.expect("a pack")).expect("a file");
        for code in ["ir.sig", "ir"].map(|part| format!("{m}.{part}")) {
            std::fs::copy(made.dir.join(&code), apart.join(&code)).expect("a file");
        }
        let at = vec![apart.clone(), made.stock.join("lib/lean")];
        let said = slean_frontend::leanchecker::fast::check(&at, &[name], false);
        assert_eq!(said.is_ok(), is_right, "{m}: {:?}", said.err());
    }
    for m in ["FNone", "FKind", "OverOdd"] {
        assert!(made.official("leanchecker", &[m]).0, "official Lean's: {m}");
        assert_eq!(made.says(&[m], true), [Some(false); 3], "--fresh {m}");
    }
}

/// The start of a program's end ([`MAKE`]) that writes a module's list by hand, and modules that keep constants to themselves.
const BY_HAND: &str = r#"
  let exts ← persistentEnvExtensionsRef.get
  let some axiomsExt := exts.findSome? fun e => if e.name.toString.endsWith "exportedAxiomsExt" then some e.name else none | throwError "no exportedAxiomsExt"
  let rests (n : Name) (axioms : Array Name) : EnvExtensionEntry := unsafe unsafeCast (n, axioms)
  let of (e : EnvExtensionEntry) : Name := (unsafe unsafeCast e : Name × Unit).1
  let sorted (all : Array EnvExtensionEntry) := all.qsort fun a b => (of a).quickCmp (of b) == .lt
  IO.FS.writeFile "P.lean" "module\nprelude\npublic import Init.Prelude\npublic section\ndef code (n : Nat) : Nat := n\n"
  let out ← IO.Process.output { cmd := (← IO.appPath).toString, args := #["P.lean", "-o", "P.olean"] }
  unless out.exitCode == 0 do throwError out.stdout ++ out.stderr
  let data := ["", ".server", ".private"].map (".olean" ++ ·)
  -- a module of the module system: `all` in its last part, `first` in the ones before that, and this list
  let parts (o : Name) (imports : List Import) (all first : List ConstantInfo) (list : Array EnvExtensionEntry) : IO Unit := do
    for files in [data, [".ir.sig", ".ir"]] do
      let ps ← readModuleDataParts (files.map fun f => (("P" ++ f : String) : System.FilePath)).toArray
      let ps := files.toArray.zip (ps.map (·.1)) |>.map fun (f, d) =>
        let cs := if f == data[2]! then all.toArray else if files == data then first.toArray else #[]
        let imports := ({ module := `Init.Prelude } :: imports).toArray
        (((o.toString ++ f : String) : System.FilePath), { d with
          imports, constNames := cs.map (·.name), constants := cs, extraConstNames := #[], entries := if files == data then #[(axiomsExt, sorted list)] else #[] })
      saveModuleDataParts o ps
  -- `own` in its last part alone, and `shown` in all of them as it is
  let over (o : Name) (imports : List Import) (own shown : List ConstantInfo) := parts o imports (own ++ shown) shown
  let shows (o : Name) (imports : List Name) := over o (imports.map fun m => { module := m })
  -- the module `o` with `cs`, which its last part alone has: whoever imports it doesn't see them, and its list says nothing of them
  let hide (o : Name) (imports : List Name) (cs : List ConstantInfo) := shows o imports cs [] #[]
  -- `False` by an axiom; and by the same axiom in another way
  shows `Ax [] [] [.axiomInfo { name := `cheat, levelParams := [], type := c ``False, isUnsafe := false }] #[rests `cheat #[`cheat]]
  let cheat := c `cheat
  let again := mkApp (.lam `h (c ``False) (.bvar 0) .default) cheat
"#;

/// Behind [`BY_HAND`]: `V` has a wrong proof of `p` that names `d`, of which the fast kernel can't say whether it's right: `t`, which it would have to unfold, has two proofs. In `U` it names none such.
/// Both are over a module that keeps another `p` to itself, so Lean's replay passes over theirs.
/// Over `V`, `VR` has one more module with a `p`, the last one, which is the one that Lean's replay looks at with `--fresh`.
const LEFT_OUT: &str = r#"
  let both := mkApp2 (c ``And) (c ``True) (c ``True)
  let and_ := mkApp4 (c ``And.intro) (c ``True) (c ``True) (c ``True.intro) (c ``True.intro)
  let five := mkRawNatLit 5
  let by_t := mkApp5 (mkConst ``And.rec [1]) (c ``True) (c ``True) (.lam `x both (c ``Nat) .default)
    (.lam `x (c ``True) (.lam `y (c ``True) five .default) .default) (c `t)
  let is_five := mkApp3 (mkConst ``Eq [1]) (c ``Nat) by_t five
  shows `Z1 [] [] [thm `t and_ both] #[rests `t #[]]
  shows `Z2 [] [] [thm `t (mkApp (.lam `h both (.bvar 0) .default) and_) both] #[rests `t #[]]
  hide `Z3 [`Ax] [thm `p cheat]
  let d := thm `d (mkApp2 (mkConst ``Eq.refl [1]) (c ``Nat) five) is_five
  shows `V [`Z1, `Z2, `Z3] [d, thm `p (mkApp (.lam `h is_five (c ``True.intro) .default) (c `d))] [thm `bad (c `p)] #[rests `bad #[]]
  shows `U [`Z3] [thm `p (c ``True.intro)] [thm `bad (c `p)] #[rests `bad #[]]
  make `Z4 [`Ax] [thm `p again]
  make `VR [`V, `Z4] []
"#;

/// Behind [`BY_HAND`]: modules whose lists go by proofs that other modules keep to themselves. `last` and `bad` are in `False`.
const HIDDEN: &str = r#"
  -- the module `m` as `o`, with this list in place of its own
  let say (m o : Name) (list : Array EnvExtensionEntry) : IO Unit := do
    let d := (← readModuleData (m.toString ++ ".olean")).1
    saveModuleData (o.toString ++ ".olean") o { d with entries := d.entries.filter (fun e => e.1 != axiomsExt) |>.push (axiomsExt, sorted list) }
  -- one of three proofs of `n` is wrong, neither the first nor the last one
  hide `N1 [`Ax] [thm `n cheat]
  hide `N2 [] [thm `n (c ``True.intro)]
  hide `N3 [`Ax] [thm `n again]
  make `NM [`N2] [thm `bad (c `n)]
  make `NR [`N1, `N2, `N3, `NM] [] [.thmDecl { name := `last, levelParams := [], type := c ``False, value := c `bad }]
  -- one is wrong, over a module that has another one: Lean's replay passes over it
  hide `I1 [`Ax] [thm `n cheat]
  hide `I2 [`I1] [thm `n (c ``True.intro)]
  make `I3 [`I2] [thm `bad (c `n)]
  -- a circle through two modules, each of whose proofs is right; and one more copy of both, so that `--fresh` doesn't see it
  hide `C1 [`Ax] [thm `p cheat]
  hide `C2 [`Ax] [thm `q cheat]
  let all_ (m : Name) : Import := { module := m, importAll := true }
  over `C3 [all_ `C2] [thm `p (c `q)] [] #[]
  over `C4 [all_ `C1] [thm `q (c `p)] [] #[]
  make `CM [`C1, `C2, `C3, `C4] [thm `bad (c `p)]
  hide `C5 [`Ax] [thm `p again, thm `q again]
  make `CR [`CM, `C5] [] [.thmDecl { name := `last, levelParams := [], type := c ``False, value := c `bad }]
  -- a circle through a module's own copy and one that an import keeps to itself
  hide `H1 [`Ax] [thm `p cheat]
  over `H2 [all_ `H1] [thm `q (c `p)] [] #[]
  make `HM [`H1, `H2] [thm `p (c `q), thm `bad (c `p)]
  say `HM `HL #[rests `p #[], rests `bad #[]]
  -- right ones, over modules that keep theirs to themselves: what they rest on is said
  hide `G1 [`Ax] [thm `g cheat]
  over `G2 [all_ `G1] [thm `h (c `g)] [] #[]
  make `G3 [`G1, `G2] [thm `bad (c `h)]
"#;

/// spec 014 FR112: no list goes by a proof that nobody has checked, nor by proofs that rest on one another, whichever modules these are in: of such, Lean's walk says that they rest on nothing, and official Lean says of a
/// proof of `False` by an axiom that it doesn't depend on any. (alloc-proof, Dec 29, 2026, reading this check. What has to be so is proved in proofs/AxiomsOnce.lean: `every_list_is_so`.)
#[test]
fn a_list_goes_by_right_proofs_in_one_order() {
    let uses = |made: &Made, m: &str, proof: &str, axioms: &str| {
        let uses = format!("import {m}\ntheorem u : False := {proof}\n#print axioms u\n");
        std::fs::write(made.dir.join("Uses.lean"), uses).expect("a file");
        let said = made.official("lean", &["Uses.lean"]);
        assert_eq!(said, (true, format!("'u' {axioms}\n")), "{m}");
    };
    let nothing = "does not depend on any axioms";
    let all = ["Ax", "Z1", "Z2", "Z3", "V", "U", "Z4", "VR"];
    let Some(made) = Made::by(&[BY_HAND, LEFT_OUT].concat(), &all) else {
        return;
    };
    // Those that aren't refused, of the ones that have to be.
    let mut others: Vec<(Vec<&str>, [Option<bool>; 3])> = Vec::new();
    let mut is_refused = |made: &Made, modules: &[&'static str], fresh: bool| {
        let said = made.says(modules, fresh);
        others.extend((said != [Some(false); 3]).then(|| (modules.to_vec(), said)));
    };
    for m in ["V", "U"] {
        uses(&made, m, "bad", nothing);
        assert!(made.official("leanchecker", &[m]).0, "{m}");
        is_refused(&made, &[m], false);
    }
    uses(&made, "VR", "bad", nothing);
    assert!(made.official("leanchecker", &["--fresh", "VR"]).0);
    is_refused(&made, &["VR"], true);
    let all = [
        "Ax", "N1", "N2", "N3", "NM", "NR", "I1", "I2", "I3", "C1", "C2", "C3", "C4", "CM", "C5",
        "CR", "H1", "H2", "HL", "G1", "G2", "G3",
    ];
    let made = Made::by(&[BY_HAND, HIDDEN].concat(), &all).expect("official Lean");
    uses(&made, "G3", "bad", "depends on axioms: [cheat]");
    for fresh in [false, true] {
        assert_eq!(made.says(&["G3"], fresh), [Some(true); 3], "fresh {fresh}");
    }
    for (m, proof) in [("NR", "last"), ("CR", "last")] {
        uses(&made, m, proof, nothing);
        assert!(made.official("leanchecker", &["--fresh", m]).0, "{m}");
        is_refused(&made, &[m], true);
    }
    let several: [&[&'static str]; 4] = [
        &["Ax", "I1", "I2", "I3"],
        &["Ax", "C1", "C2", "C3", "C4", "CM"],
        &["CM"],
        &["H1", "H2", "HL"],
    ];
    for modules in several {
        uses(&made, modules[modules.len() - 1], "bad", nothing);
        // (Given several at once, official Lean's checks each by itself; but then it ends by a segmentation fault now and then.)
        for m in modules {
            let said = made.official("leanchecker", &[m]);
            assert!(said.0, "{m}: {}", said.1);
        }
        is_refused(&made, modules, false);
    }
    // Each in a run of its own: there `I2` is refused for its wrong `n`, of which its list says nothing, though `I1` has an `n`, too, and Lean's replay passes over this one.
    for (m, is_right) in [("Ax", true), ("I1", true), ("I2", false), ("I3", true)] {
        assert_eq!(made.says(&[m], false), [Some(is_right); 3], "{m}");
    }
    assert_eq!(others, []);
}

/// Behind [`BY_HAND`]: a `module` that shows `u`, which is in `False` by an axiom, and by `v`, which it doesn't show.
const SHOWN: &str = r#"
  -- its list says nothing of `u`, or that it rests on nothing, or what it does
  let u := [thm `u (c `v)]
  shows `S [`Ax] [thm `v cheat] u #[]
  shows `S2 [`Ax] [thm `v cheat] u #[rests `u #[]]
  shows `SR [`Ax] [thm `v cheat] u #[rests `u #[`cheat]]
  -- `u` in a module that's no `module`, over one that keeps `v` to itself: whoever imports it sees all, and its list says nothing of `u`. And a `module` over that one, which Lean doesn't let there be
  hide `SV [`Ax] [thm `v cheat]
  make `SN [`Ax, `SV] u
  let d := (← readModuleData "SN.olean").1
  saveModuleData "SN.olean" `SN { d with entries := d.entries.filter (·.1 != axiomsExt) }
  over `SO [{ module := `SN, isExported := true }] [] [] #[]
  -- `t` is by a constant that an import keeps to itself: `Blind` doesn't see it, and keeps `t` to itself; so does `Lied`, and its list says what's so of `u`, which it shows; and `Whole` sees it
  let all_ (m : Name) : Import := { module := m, importAll := true }
  let t := [thm `t (c `v)]
  let u := [thm `u (c `t)]
  shows `Blind [`Ax, `SV] t [] #[]
  shows `Lied [`Ax, `SV] t u #[rests `u #[`cheat]]
  over `Whole [{ module := `Ax }, all_ `SV] t u #[rests `u #[`cheat]]
  -- by one that an import shows it; and by one that this one shows on, or doesn't
  shows `Shown [`Ax] [] [thm `v cheat] #[rests `v #[`cheat]]
  shows `Near [`Ax, `Shown] t [] #[]
  over `Private [{ module := `Shown, isExported := false }] [] [] #[]
  over `Public [{ module := `Shown, isExported := true }] [] [] #[]
  shows `Far [`Ax, `Private] t [] #[]
  shows `NotSoFar [`Ax, `Public] t [] #[]
"#;

/// spec 014 FR112: the list of a `module` speaks of all that it shows, for who imports it may see less than it does, and Lean's walk passes over what isn't there. (alloc-proof, Dec 29, 2026: `S` and `SO` were
/// right, and `#print axioms` over them said of a proof of `False` by an axiom that it doesn't depend on any.)
#[test]
fn a_module_says_what_all_that_it_shows_rests_on() {
    // (up to v4.35 Lean itself says nothing of some)
    if slean_test_env::MINOR < 36 {
        return;
    }
    let all = [
        "Ax", "S", "S2", "SR", "SV", "SN", "SO", "Blind", "Lied", "Whole", "Shown", "Near",
        "Private", "Public", "Far", "NotSoFar",
    ];
    let Some(made) = Made::by(&[BY_HAND, SHOWN].concat(), &all) else {
        return;
    };
    let is_told = |m: &str, is_module: bool| {
        let first = if is_module { "module\n" } else { "" };
        let uses = format!("{first}import {m}\n#check (u : False)\n#print axioms u\n");
        std::fs::write(made.dir.join("Told.lean"), uses).expect("a file");
        let (right, said) = made.official("lean", &["Told.lean"]);
        assert!(right, "{m}: {said}");
        said.contains("'u' depends on axioms: [cheat]")
    };
    for (m, is_right, told) in [
        ("S", false, [false, true]),
        ("S2", false, [false; 2]),
        ("SR", true, [true; 2]),
        ("SO", false, [false, true]),
    ] {
        let is_told = [true, false].map(|is_module| is_told(m, is_module));
        assert_eq!(is_told, told, "{m}");
        assert!(made.official("leanchecker", &[m]).0, "{m}");
        for fresh in [false, true] {
            assert_eq!(made.says(&[m], fresh), [Some(is_right); 3], "{m}, {fresh}");
        }
    }
    assert!(is_told("SN", false));
    for fresh in [false, true] {
        assert_eq!(made.says(&["SV", "SN"], fresh), [Some(true); 3]);
    }
    // Whoever has all of a module goes on from a constant that it keeps to itself, and sees what the module sees.
    for (m, is_right) in [
        ("Blind", false),
        ("Lied", false),
        ("Whole", true),
        ("Near", true),
        ("Far", false),
        ("NotSoFar", true),
    ] {
        let uses = format!("module\nimport all {m}\n#check (t : False)\n#print axioms t\n");
        std::fs::write(made.dir.join("Told.lean"), uses).expect("a file");
        let (right, said) = made.official("lean", &["Told.lean"]);
        let is_so = said.contains("'t' depends on axioms: [cheat]");
        assert_eq!((right, is_so), (true, is_right), "{m}: {said}");
        assert!(made.official("leanchecker", &[m]).0, "{m}");
        for fresh in [false, true] {
            assert_eq!(made.says(&[m], fresh), [Some(is_right); 3], "{m}, {fresh}");
        }
    }
}

/// Behind [`BY_HAND`]: modules with a theorem that an import has as well and keeps to itself, so that they don't see that one.
const UNSEEN: &str = r#"
  -- a wrong proof of `n`, which is in `False`: its list says nothing of it, or that it rests on nothing
  hide `D [`Ax] [thm `n (c ``True.intro)]
  shows `D2 [`Ax] [thm `n (c ``True.intro)] [] #[rests `n #[]]
  -- `bad` is these modules' own `n`, which is by the axiom
  for (d, lies, right) in [(`D, `J, `JR), (`D2, `J2, `JR2)] do
    shows lies [`Ax, d] [thm `n cheat] [thm `bad (c `n)] #[rests `bad #[]]
    shows right [`Ax, d] [thm `n cheat] [thm `bad (c `n)] #[rests `bad #[`cheat]]
  -- `bad` is another module's `n`, by the axiom, of which that one's list says nothing; and one that's imported behind it keeps a wrong `n` to itself
  shows `E [`Ax] [] [thm `n cheat] #[]
  for (m, axioms) in [(`L, #[]), (`LR, #[`cheat])] do
    shows m [`Ax, `E, `D] [] [thm `bad (c `n)] #[rests `bad axioms]
  -- `A` keeps its `n` to itself, which is by the axiom, and its list says nothing of it. `B` sees that one, has a wrong `n` as well, and says of it what `A`'s rests on. `K` sees both: `A` is asked first and
  -- says nothing, and the environment has `B`'s
  shows `A [`Ax] [thm `n cheat] [] #[]
  over `B [{ module := `Ax }, { module := `A, importAll := true }] [] [thm `n (c ``True.intro)] #[rests `n #[`cheat]]
  over `K [{ module := `Ax }, { module := `A, importAll := true }, { module := `B }] [] [thm `bad (c `n)] #[rests `bad #[]]
  -- `i` by the axiom, which `Keeps` keeps to itself, and by nothing, which `Shows` shows by an axiom, as Lean does. Whoever sees all of `Keeps` and what `Shows` shows has the first one
  let ax (n : Name) (type : Expr) : ConstantInfo := .axiomInfo { name := n, levelParams := [], type, isUnsafe := false }
  hide `Keeps [`Ax] [thm `i (mkApp (.lam `h (c ``False) (c ``True.intro) .default) cheat) (c ``True)]
  parts `Shows [] [thm `i (c ``True.intro) (c ``True)] [ax `i (c ``True)] #[rests `i #[]]
  for (m, axioms) in [(`Both, #[]), (`BothRight, #[`cheat])] do
    over m [{ module := `Ax }, { module := `Keeps, importAll := true }, { module := `Shows }] [] [thm `j (c `i) (c ``True)] #[rests `j axioms]
  -- one proof in three modules, of which `P2` doesn't see what it names, and `P1` and `P3` do
  make `P0 [] [thm `v (c ``True.intro) (c ``True)]
  make `P1 [`P0] [thm `s (c `v) (c ``True)]
  make `P2 [] [thm `s (c `v) (c ``True)]
  make `P3 [`P1, `P2] [thm `s (c `v) (c ``True)]
  -- `P5` is no `module`, and has the theorem of `P4`, which it's over, by `v`: that's `P0`'s, and `P5` isn't over it. Its list says nothing of that, and Lean's replay passes over it
  hide `P4 [] [thm `s (c ``True.intro) (c ``True)]
  let d := (← readModuleData "P2.olean").1
  saveModuleData "P5.olean" `P5 { d with imports := d.imports.push { module := `P4 }, entries := d.entries.filter (·.1 != axiomsExt) }
  -- another `n` than `A`'s, by its type: no module can be over both
  hide `O [] [thm `n (c ``True.intro) (c ``True)]
  shows `OR [`O] [thm `n (c ``True.intro) (c ``True)] [thm `m (c `n) (c ``True)] #[rests `m #[]]
  -- over a module that keeps a theorem to itself, which is by an axiom there: the kernel can't tell whether `OwnProof`'s own one is right, for it takes apart the proof of `t`, of which there are two.
  -- `OwnRight`'s is, and there's another one that the kernel can't tell
  let both := mkApp2 (c ``And) (c ``True) (c ``True)
  let and_ := mkApp4 (c ``And.intro) (c ``True) (c ``True) (c ``True.intro) (c ``True.intro)
  let taken := mkApp5 (mkConst ``And.rec [1]) (c ``True) (c ``True) (.lam `x both (c ``Nat) .default)
    (.lam `x (c ``True) (.lam `y (c ``True) (mkRawNatLit 5) .default) .default) (c `t)
  let is (n : Nat) := mkApp3 (mkConst ``Eq [1]) (c ``Nat) taken (mkRawNatLit n)
  let refl (n : Nat) := mkApp2 (mkConst ``Eq.refl [1]) (c ``Nat) (mkRawNatLit n)
  shows `Two1 [] [] [thm `t and_ both] #[rests `t #[]]
  shows `Two2 [] [] [thm `t (mkApp (.lam `h both (.bvar 0) .default) and_) both] #[rests `t #[]]
  hide `ByAxioms [`Two1] [ax `a7 (is 7), ax `aTrue (c ``True), thm `seven (c `a7) (is 7), thm `true_ (c `aTrue) (c ``True)]
  shows `OwnProof [`ByAxioms, `Two1, `Two2] [thm `seven (refl 7) (is 7)] [thm `more (c `seven) (is 7)] #[rests `more #[]]
  shows `OwnRight [`ByAxioms, `Two1, `Two2] [thm `true_ (c ``True.intro) (c ``True)] [thm `more (c `true_) (c ``True), thm `five (refl 5) (is 5)] #[rests `more #[], rests `five #[]]
"#;

/// spec 014 FR112: where a module has a theorem that an import keeps to itself, its lists go by its own one, or by the one that another import shows: it doesn't see the other. So such a module lies by the
/// constants that it sees, whatever the unseen one is like, and is refused by itself. (alloc-proof, Dec 29, 2026: the walk went by the import's, which nobody checks without `--fresh`.)
#[test]
fn a_module_goes_by_no_copy_that_it_does_not_see() {
    let all = [
        "D",
        "D2",
        "J",
        "J2",
        "JR",
        "JR2",
        "Ax",
        "E",
        "L",
        "LR",
        "Two1",
        "Two2",
        "ByAxioms",
        "OwnProof",
        "OwnRight",
        "A",
        "B",
        "K",
        "Keeps",
        "Shows",
        "Both",
        "BothRight",
        "P0",
        "P1",
        "P2",
        "P3",
        "P4",
        "P5",
        "O",
        "OR",
    ];
    let Some(made) = Made::by(&[BY_HAND, UNSEEN].concat(), &all) else {
        return;
    };
    let lies_over = |m: &str, axioms: &str| {
        let uses =
            format!("module\npublic import {m}\ntheorem u : False := bad\n#print axioms u\n");
        std::fs::write(made.dir.join("Uses.lean"), uses).expect("a file");
        let (right, said) = made.official("lean", &["Uses.lean"]);
        assert!(right && said.contains(axioms), "{m}: {said}");
    };
    let modules = [
        ("J", false),
        ("J2", false),
        ("JR", true),
        ("JR2", true),
        ("L", false),
        ("LR", true),
    ];
    for (m, is_right) in modules {
        let axioms = match is_right {
            true => "depends on axioms: [cheat]",
            false => "does not depend on any axioms",
        };
        lies_over(m, axioms);
        assert!(made.official("leanchecker", &[m]).0, "{m}");
        assert_eq!(made.says(&[m], false), [Some(is_right); 3], "{m}");
        // (its import is wrong)
        assert_eq!(made.says(&[m], true), [Some(false); 3], "--fresh {m}");
    }
    // The replay passes over a theorem that an import has, whether it shows it or not. So its yes doesn't do for a list that goes by the module's own proof, unless that was found right.
    // (Lean 4.37's kernel takes no proof apart, but makes one of its parts: so nobody needs to know which of two it is, and `OwnRight` is right. Up to Lean 4.36 that one is the replay's.)
    for (m, said) in [("OwnProof", Some(false)), ("OwnRight", Some(true))] {
        assert!(made.official("leanchecker", &[m]).0, "{m}");
        assert_eq!(made.says(&[m], false), [said; 3], "{m}");
    }
    // Checked one by one, a closure is as right as in one run: `B`'s wrong `n` is found by whoever checks `B`, though its list says the right thing of it, and Lean's replay passes over it. (alloc-proof,
    // Dec 29, 2026: that a list says nothing of such a theorem was asked for, and each of the four was accepted by itself.)
    lies_over("K", "does not depend on any axioms");
    for (m, is_right) in [("Ax", true), ("A", true), ("B", false), ("K", true)] {
        assert!(made.official("leanchecker", &[m]).0, "{m}");
        assert_eq!(made.says(&[m], false), [Some(is_right); 3], "{m}");
    }
    assert_eq!(made.says(&["Ax", "A", "B", "K"], false), [Some(false); 3]);
    assert_eq!(made.says(&["K"], true), [Some(false); 3]);
    // A theorem that a module sees goes before one that's only an axiom to it, wherever that's imported. (No test had that: whoever took the last one passed them all.)
    let uses =
        "module\nimport all Keeps\npublic import Shows\ntheorem j : True := i\n#print axioms j\n";
    std::fs::write(made.dir.join("Uses.lean"), uses).expect("a file");
    let (right, said) = made.official("lean", &["Uses.lean"]);
    assert!(
        right && said.contains("depends on axioms: [cheat]"),
        "{said}"
    );
    for (m, is_right) in [("Both", false), ("BothRight", true)] {
        assert!(made.official("leanchecker", &[m]).0, "{m}");
        for fresh in [false, true] {
            assert_eq!(made.says(&[m], fresh), [Some(is_right); 3], "{m}, {fresh}");
        }
    }
    // And a module's proof is right or wrong whatever else is in the run: another module's of that name that names what it doesn't see, or another theorem of that name, so that there's no
    // environment for all.
    let is_right = |said: [Option<bool>; 3]| said.iter().all(|yes| *yes != Some(false));
    assert!(!made.official("leanchecker", &["P2"]).0 && !is_right(made.says(&["P2"], false)));
    assert!(made.official("leanchecker", &["P5"]).0);
    // (beside `P0` the proof is right, and `P5` doesn't see what it names)
    for modules in [&["P5"][..], &["P0", "P5"], &["P5", "P0"]] {
        assert_eq!(made.says(modules, false), [Some(false); 3], "{modules:?}");
    }
    for modules in [
        &["P0"][..],
        &["P1"],
        &["P3"],
        &["O"],
        &["OR"],
        &["A", "O", "OR"],
    ] {
        for m in modules {
            assert!(made.official("leanchecker", &[m]).0, "{m}");
        }
        assert!(is_right(made.says(modules, false)), "{modules:?}");
    }
    assert_eq!(made.says(&["A", "O", "OR", "B"], false), [Some(false); 3]);
}
