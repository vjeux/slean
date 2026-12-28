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
    let c =
        slean_frontend::leanchecker::fast::check(&[lib], &[target], false, 4).expect("accepted");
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
        4,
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
        slean_frontend::leanchecker::fast::check(std::slice::from_ref(&dir), &[target], true, 4);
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
            let bytes = slean_pack::adapter::module_pack(&m.name, &m.image, None, Vec::new())
                .expect("a module pack");
            slean_pack::raw::Pack::of_bytes(bytes).expect("its pack")
        })
        .collect()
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
            4,
        )
        .expect("accepted from the .olean files");
        let from_packs = slean_frontend::leanchecker::fast::check(
            std::slice::from_ref(&dir),
            &[target.clone()],
            fresh,
            4,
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
            4,
        )
        .expect("accepted from the .olean files");
        let from_packs = slean_frontend::leanchecker::fast::check(
            std::slice::from_ref(&dir),
            &[target.clone()],
            fresh,
            4,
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
        match check(std::slice::from_ref(&dir), &[target], fresh, 4) {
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
            "the import's code gone",
            &|| remove("Prelude.ir"),
            ["the replay's", "refused"],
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

/-- Writes the module `m` with `imports`: `ds` as the kernel adds them, and `cs` as they are. -/
def make (m : Name) (imports : List Name) (cs : List ConstantInfo) (ds : List Declaration := []) (prelude := true) : CoreM Unit := do
  let env ← importModules (((if prelude then [`Init.Prelude] else []) ++ imports).map ({ module := · })).toArray {}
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
        let first = modules.first().expect("a module");
        let dir = std::env::temp_dir().join(format!("slean-lchk-{first}-{}", std::process::id()));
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
            let pack = slean_pack::adapter::module_pack(&m.name, &m.image, None, Vec::new());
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
        let said = self.held.each_ref().map(|at| check(at, &names, fresh, 4));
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
    let [wrong, left] = made.refused(&all, false);
    assert_eq!(wrong, ["R2", "Q2", "S2", "D2", "N0", "X1", "K1"]);
    assert_eq!(left, ["X1"]);
    let [with_all, left] = made.refused(&all, true);
    assert_eq!(
        with_all,
        [
            "R2", "R3", "Q2", "S2", "D2", "D3", "M3", "T2", "N0", "X1", "K1", "K3", "K4"
        ]
    );
    // (of `K1`'s circle the kernel says that a constant isn't there yet, as the replay does)
    assert_eq!(left, ["N2", "X1", "X3", "K3"]);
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
        assert_eq!((wrong, left), (all.to_vec(), vec!["E0"]));
    }
    for _ in 0..6 {
        assert_eq!(next().0, [None; 3]);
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
/// of its terms is made wrong by itself, the pack's ids right again, as only somebody can who means to (chance damage is found when the pack is
/// opened, spec 017 FR74): where the check needs the term, the answer isn't yes; else it's as before.
#[test]
fn no_yes_rests_on_a_wrong_row_of_an_import() {
    use slean_pack::format::SectionKind;
    use slean_pack::terms::TermTables;
    use std::collections::BTreeSet;
    let Some(made) = Made::by(NEEDED, &["A", "T"]) else {
        return;
    };
    assert_eq!(made.official("leanchecker", &["T"]), (true, String::new()));
    let own = &made.held[1];
    let target = [Made::name(&"T")];
    let says = || slean_frontend::leanchecker::fast::check(own, &target, false, 4);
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
    let (rows, n) = pack.section(SectionKind::Expr).unwrap();
    let first = rows.as_ptr() as usize - pack.bytes().as_ptr() as usize;
    let mut not_needed = 0;
    for row in 0..n as u32 {
        let mut wrong = whole.clone();
        // (a kind that no term has)
        wrong[first + row as usize * slean_term::rows::ROW] = 0xff;
        std::fs::write(&at, slean_pack::write::sealed_again(wrong)).expect("the wrong pack");
        let said = says();
        assert_eq!(said.is_ok(), !needed.contains(&row), "row {row}: {said:?}");
        not_needed += usize::from(said.is_ok());
    }
    assert!(not_needed > 5, "{not_needed} of {n}");
}
