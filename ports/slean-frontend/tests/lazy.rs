//! spec 014 FR16: `leanchecker` on the toolchain's own library. The tests link as the binary does
//! with `--features slean-runtime` (`cargo test -p slean-frontend --features slean-runtime --test
//! lazy`).

// The C entries of Lean's CaDiCaL bindings, which the binary links from slean-cadical.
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
    let target: Vec<String> = ["Init", "Data", "List", "Lemmas"]
        .map(String::from)
        .to_vec();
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
    let target: Vec<String> = ["Init", "Core"].map(String::from).to_vec();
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
            let bytes =
                slean_pack::adapter::module_pack(&m.name.join("."), &m.image, None, Vec::new())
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
    held: impl Fn(&str) -> bool,
) -> Vec<slean_pack::raw::Pack> {
    closure
        .iter()
        .filter(|m| held(&m.name.join(".")))
        .map(|m| {
            let bytes =
                slean_pack::adapter::module_pack(&m.name.join("."), &m.image, None, Vec::new())
                    .expect("a module pack");
            slean_pack::raw::Pack::of_bytes(bytes).expect("its pack")
        })
        .collect()
}

/// The closure of `target` in the toolchain's library `lib`, opened.
fn closure_of(
    lib: &std::path::Path,
    target: &[String],
) -> Vec<slean_olean::closure::ClosureModule> {
    slean_olean::closure::open_closure(
        &slean_olean::closure::in_library(lib),
        std::slice::from_ref(&target.to_vec()),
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
    let target: Vec<String> = ["Init", "Core"].map(String::from).to_vec();
    let closure = closure_of(&lib, &target);
    // `Init.Prelude` and the modules after it up to the middle of the closure in `core.slean`, the
    // others but the target in the pack of an install, the target in its own `.slean`.
    let half: std::collections::HashSet<String> = closure[..closure.len() / 2]
        .iter()
        .map(|m| m.name.join("."))
        .collect();
    let first = module_packs(&closure, |n| half.contains(n));
    let second = module_packs(&closure, |n| !half.contains(n) && n != "Init.Core");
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
        "Init.Core",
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
    }
    let _ = std::fs::remove_dir_all(&scratch);
}

/// spec 010 FR58, spec 017 FR53, DEC-12: a closure whose every module is held in its own `.slean`
/// (a workspace slean built: a pack for each module, each of one row) is read from all of them,
/// their names mapped and their modules decoded on the threads the budget lends, and the fast
/// kernel accepts the same declarations as on the modules' `.olean` files, with `--fresh` and
/// without. Those packs were mapped and decoded one after another, a pack's own decoding having
/// one row to share out: OpenAI's BSD workspace (23,617 modules) ran on one core for minutes.
#[test]
fn a_closure_of_modules_own_packs_is_read_from_all_of_them() {
    let Some(lib) = library() else {
        return;
    };
    let target: Vec<String> = ["Init", "Core"].map(String::from).to_vec();
    let closure = closure_of(&lib, &target);
    let dir = std::env::temp_dir().join(format!("slean-lchk-own-{}", std::process::id()));
    for m in &closure {
        let bytes = slean_pack::adapter::module_pack(&m.name.join("."), &m.image, None, Vec::new())
            .expect("a module pack");
        let (last, parents) = m.name.split_last().expect("a module name");
        let at = parents.iter().fold(dir.clone(), |d, c| d.join(c));
        std::fs::create_dir_all(&at).expect("the module's directory");
        std::fs::write(at.join(format!("{last}.slean")), bytes).expect("the module's own pack");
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
        let target = ["Init", "Coe"].map(String::from).to_vec();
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
