//! The stock adapter on the Lean toolchain's own module files (`LEAN_SYSROOT`, else `lean` on
//! PATH): a module's files become a module pack and come back byte for byte.

use slean_base::modname;
use slean_base::name;
use slean_base::names::NameLit;
use slean_olean::image::Image;
use slean_pack::adapter;
use slean_pack::raw::Pack;
use slean_pack::terms::TermTables;
use std::path::PathBuf;

fn lib_lean() -> PathBuf {
    let stock = slean_test_env::stock_toolchain().unwrap_or_else(|e| panic!("{e}"));
    stock.join("lib/lean")
}

/// spec 017 FR50: a module's files (its data parts and its IR parts) through a module pack and
/// back are the files Lean writes, part for part, byte for byte; equal bignums are written once
/// (`recompact_with(.., true)`: a pack's terms are hash-consed, so it cannot keep which bignums
/// were distinct heap objects). Init.Prelude and Init.GrindInstances.Ring.UInt hold equal bignums;
/// Lean.Elab.Term is in the module system with its three data levels; Lean.Expr's entries hold
/// expressions the adapter types.
#[test]
fn module_packs_give_back_the_module_files() {
    let lib = lib_lean();
    for m in [
        "Init/Prelude",
        "Init/Core",
        "Init/GrindInstances/Ring/UInt",
        "Lean/Expr",
        "Lean/Elab/Term",
    ] {
        let olean = lib.join(format!("{m}.olean"));
        let img = Image::open_module(&olean).unwrap();
        let sig = olean.with_extension("ir.sig");
        let ir = sig
            .exists()
            .then(|| Image::open_chain(&[sig.clone(), olean.with_extension("ir")]).unwrap());
        let name = modname::of_path(m.as_ref()).unwrap();
        let pack = adapter::module_pack(&name, &img, ir.as_ref(), Vec::new()).unwrap();
        let mut reference = slean_olean::writer::recompact_with(&img, true).unwrap();
        if let Some(ir) = &ir {
            reference.extend(slean_olean::writer::recompact_with(ir, true).unwrap());
        }
        let p = Pack::of_bytes(pack.clone()).unwrap();
        let back = adapter::module_files(&p).unwrap();
        assert_eq!(back.len(), reference.len(), "{m}: parts");
        for ((info, b), r) in back.iter().zip(&reference) {
            assert!(b == r, "{m}: part of level {} differs", info.level);
        }
        // Its identity: the module's name and the pack's content id.
        let (n, id) = adapter::module_identity(&p).unwrap();
        assert_eq!(n, name);
        assert_eq!(&id[..], &p.content_id[..16]);
        // The same files give the same pack, byte for byte.
        assert!(
            adapter::module_pack(&name, &img, ir.as_ref(), Vec::new()).unwrap() == pack,
            "{m}: a second write differs"
        );
    }
}

/// spec 017 FR50: names of one hash (Lean's has one for all numbers from 2^64 on, and 17) are where Lean's sort leaves them in the tree of
/// a v4.37 module's names, which isn't in the order that the module has them in. Stock Lean writes the module.
#[test]
fn names_of_one_hash_lie_as_lean_sorts_them() {
    let dir = std::env::temp_dir().join(format!("slean-pack-hash-{}", std::process::id()));
    let img = Image::open_module(&slean_test_env::names_of_one_hash(&dir)).unwrap();
    let pack = adapter::module_pack(&name!("A").into(), &img, None, Vec::new()).unwrap();
    let back = adapter::module_files(&Pack::of_bytes(pack).unwrap()).unwrap();
    let of_lean = slean_olean::writer::recompact_with(&img, true).unwrap();
    let _ = std::fs::remove_dir_all(&dir);
    assert_eq!(back.len(), of_lean.len());
    assert!(back[0].1 == of_lean[0], "the module's file differs");
}

/// spec 043 FR34: a module in files of Lean's own has the names that its pack has, and its code names the functions that the pack's code names, so that who asks one or the other
/// is told the same.
#[test]
fn a_module_in_files_says_what_its_pack_says() {
    use slean_base::part::Part;
    use slean_pack::{calls, changes};
    let lib = lib_lean();
    for m in [
        "Init/Prelude",
        "Init/Control",
        "Lean/Expr",
        "Lean/Elab/Term",
        "Leanc",
        "Lake/Build/Common",
    ] {
        let olean = lib.join(format!("{m}.olean"));
        let files = Part::LEVELS.map(|part| (part, part.beside(&olean)));
        let files: Vec<_> = (files.iter().filter(|(_, file)| file.exists()))
            .map(|(part, file)| (*part, file.as_path()))
            .collect();
        let image = |of: &[Part]| {
            let its: Vec<_> = files
                .iter()
                .filter(|(part, _)| of.contains(part))
                .map(|(_, file)| file)
                .collect();
            (!its.is_empty()).then(|| Image::open_chain(&its).unwrap())
        };
        let (data, code) = (image(&Part::DATA).unwrap(), image(&Part::CODE));
        let name = modname::of_path(m.as_ref()).unwrap();
        let pack = adapter::module_pack(&name, &data, code.as_ref(), Vec::new()).unwrap();
        let pack = Pack::of_bytes(pack).unwrap();
        let names = changes::names_in_files(&files).unwrap();
        assert_eq!(names, changes::names_in(&pack).unwrap().concat(), "{m}");
        // of whatever a function could be called: each name that the pack has
        let terms = slean_pack::terms::TermTables::of(&pack).unwrap();
        let all: std::collections::BTreeSet<u64> = (names.iter().copied())
            .chain(
                calls::calls_in(&pack)
                    .unwrap()
                    .into_iter()
                    .map(|(named, _)| named),
            )
            .chain((0..terms.rows().0).map(|n| terms.name_hash(n).unwrap()))
            .collect();
        let named = calls::names_in_code_of(&files).unwrap();
        let named: std::collections::BTreeSet<u64> =
            named.into_iter().filter(|n| all.contains(n)).collect();
        assert_eq!(named, calls::named_in(&pack, &all).unwrap(), "{m}");
        // (whoever only looks for the hashes as words misses none of either, and finds none of a name that isn't there)
        let words = |of: &std::collections::BTreeSet<u64>| {
            let words = changes::Words::of(of).in_files(&files).unwrap();
            words
                .into_iter()
                .collect::<std::collections::BTreeSet<u64>>()
        };
        let names: std::collections::BTreeSet<u64> = names.into_iter().collect();
        assert_eq!(words(&names), names, "{m}");
        assert_eq!(words(&named), named, "{m}");
        let others: std::collections::BTreeSet<u64> = (names.iter())
            .map(|n| n.wrapping_mul(0x9e37_79b9_7f4a_7c15))
            .filter(|n| !all.contains(n))
            .collect();
        assert!(words(&others).is_empty(), "{m}");
        // (`Init/Control` has none at all: it only imports)
        assert_eq!(others.is_empty(), m == "Init/Control", "{m}");
        assert!(
            m == "Leanc" || m == "Init/Control" || named.len() > 100,
            "{m}: {}",
            named.len()
        );
    }
}

/// spec 017 FR57: who asks for one of a module's files is given that one as it is among all of them, and nothing where the
/// module has none of that kind.
#[test]
fn a_file_asked_for_alone_is_the_one_among_all() {
    use slean_base::part::Part;
    let lib = lib_lean();
    let dir = std::env::temp_dir().join(format!("slean-pack-one-file-{}", std::process::id()));
    // `Lean/Expr` has its five files, `Init/Control` an `.olean.server` with nothing in it; `Leanc` isn't in the module
    // system: its data is one file, without code.
    let modules = [
        ("Lean/Expr", true),
        ("Lean/Expr", false),
        ("Init/Control", true),
        ("Leanc", false),
    ];
    for (m, with_code) in modules {
        let olean = lib.join(format!("{m}.olean"));
        let img = Image::open_module(&olean).unwrap();
        let of_code = Part::CODE.map(|part| part.beside(&olean));
        let ir = with_code.then(|| Image::open_chain(&of_code).unwrap());
        let name = modname::of_path(m.as_ref()).unwrap();
        let pack = adapter::module_pack(&name, &img, ir.as_ref(), Vec::new()).unwrap();
        let own = Part::Slean.at(dir.join(m));
        std::fs::create_dir_all(own.parent().unwrap()).unwrap();
        std::fs::write(&own, &pack).unwrap();
        let mut all = adapter::module_files(&Pack::of_bytes(pack).unwrap()).unwrap();
        for (level, part) in (0u8..).zip(Part::LEVELS) {
            let among_all = all.iter().position(|(info, _)| info.level == level);
            let among_all = among_all.map(|i| all.remove(i).1);
            let alone = adapter::held_part_file(&part.beside(&own));
            assert!(alone == among_all, "{m}, its .{}", part.ext());
        }
        assert!(all.is_empty(), "{m}");
    }
    let _ = std::fs::remove_dir_all(&dir);
}

/// spec 017 FR57: the files of one module of a package's pack are made of the rows that it needs. A row that can't be read which only another
/// module has is that one's error, and not this one's: nothing goes through all of the pack for the files of one module.
#[test]
fn a_modules_files_need_its_own_rows_alone() {
    let lib = lib_lean();
    let of = |m: &str| {
        let img = Image::open_module(&lib.join(format!("{m}.olean"))).unwrap();
        let name = modname::of_path(m.as_ref()).unwrap();
        Pack::of_bytes(adapter::module_pack(&name, &img, None, Vec::new()).unwrap()).unwrap()
    };
    let (coe, core) = (of("Init/Coe"), of("Init/Core"));
    let both = slean_pack::merge::package(&[&coe, &core]).unwrap();
    let mut broken = slean_pack::form::changed::Apart::of(&both).unwrap();
    let whole = Pack::of_bytes(both).unwrap();
    let files = |pack: &Pack, row| {
        let files = adapter::module_files_of(pack, row)?;
        Ok::<_, adapter::Error>(
            files
                .into_iter()
                .map(|(_, bytes)| bytes)
                .collect::<Vec<_>>(),
        )
    };
    let first = files(&whole, 0).unwrap();
    assert!(
        first
            == adapter::module_files(&coe)
                .unwrap()
                .into_iter()
                .map(|f| f.1)
                .collect::<Vec<_>>()
    );
    assert!(files(&whole, 1).is_ok());
    // (the proofs of what nobody uses lie last, those of the last module behind the others': the last piece is its own)
    let last = TermTables::of(&whole).unwrap().n_exprs - 1;
    broken.no_expression(last).unwrap();
    let broken = Pack::of_bytes(broken.file()).unwrap();
    assert!(files(&broken, 0).unwrap() == first);
    assert!(files(&broken, 1).is_err());
}

/// spec 017 FR46: a module's code alone, as `leanir` writes it: its `.ir` is a pack that gives back both files that Lean
/// writes, byte for byte, its `.ir.sig` one that gives back the first. Who reads the file at its path is given the bytes
/// of Lean's.
#[test]
fn a_modules_code_alone_gives_back_its_files() {
    let expr = lib_lean().join("Lean/Expr.olean");
    let of_lean = ["ir.sig", "ir"].map(|x| expr.with_extension(x));
    let dir = std::env::temp_dir().join(format!("slean-pack-code-{}", std::process::id()));
    std::fs::create_dir_all(&dir).unwrap();
    for n in 1..=of_lean.len() {
        let img = Image::open_chain(&of_lean[..n]).unwrap();
        let pack = adapter::code_pack(&name!("Lean.Expr").into(), &img).unwrap();
        assert!(adapter::code_pack(&name!("Lean.Expr").into(), &img).unwrap() == pack);
        let lean = slean_olean::writer::recompact_with(&img, true).unwrap();
        let back = adapter::module_files(&Pack::of_bytes(pack.clone()).unwrap()).unwrap();
        assert!(back.iter().map(|(_, b)| b).eq(&lean), "{n} parts");
        let at = dir.join(of_lean[n - 1].file_name().unwrap());
        std::fs::write(&at, pack).unwrap();
        assert!(adapter::holds_code(&at) && !adapter::holds_code(&of_lean[n - 1]));
        assert!(adapter::held_part_file(&at).as_ref() == lean.last());
    }
    let _ = std::fs::remove_dir_all(&dir);
}

/// spec 017 FR54: a module in a pack is identified by it, nothing decoded: in its own by the pack's content id, in a
/// package's by that and the module's row; another pack (the module built again) is another.
#[test]
fn a_module_is_identified_by_its_pack() {
    use slean_pack::held::{find, identity};
    let lib = lib_lean();
    let tmp = std::env::temp_dir().join(format!("slean-pack-identity-{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&tmp);
    let own = tmp.join("own");
    std::fs::create_dir_all(own.join("Init")).unwrap();
    let pack_of = |m: &str| {
        let img = Image::open_module(&lib.join(format!("{m}.olean"))).unwrap();
        let module = modname::of_path(m.as_ref()).unwrap();
        adapter::module_pack(&module, &img, None, Vec::new()).unwrap()
    };
    let hex = |p: &Pack| -> String {
        let id = p.content_id[..16].iter();
        id.map(|b| format!("{b:02x}")).collect()
    };
    let of = |dir: &std::path::Path, m: NameLit| {
        let held = find(dir, &m.into());
        held.map(|held| identity(&held).unwrap())
    };
    let coe = pack_of("Init/Coe");
    let coe_id = hex(&Pack::of_bytes(coe.clone()).unwrap());
    std::fs::write(own.join("Init/Coe.slean"), &coe).unwrap();
    assert_eq!(of(&own, name!("Init.Coe")), Some(coe_id.clone()));
    let core = pack_of("Init/Core");
    std::fs::write(own.join("Init/Coe.slean"), &core).unwrap();
    assert_ne!(of(&own, name!("Init.Coe")), Some(coe_id), "another pack");
    // A package pack of the directory: the module's row in it.
    let pkg = tmp.join("pkg");
    std::fs::create_dir_all(&pkg).unwrap();
    let packs: Vec<Pack> = [coe, core]
        .into_iter()
        .map(|b| Pack::of_bytes(b).unwrap())
        .collect();
    let refs: Vec<&Pack> = packs.iter().collect();
    let merged = slean_pack::merge::package(&refs).unwrap();
    let merged_id = hex(&Pack::of_bytes(merged.clone()).unwrap());
    std::fs::write(pkg.join(slean_pack::install::CORE), &merged).unwrap();
    assert_eq!(of(&pkg, name!("Init.Core")), Some(format!("{merged_id}:1")));
    assert_eq!(of(&pkg, name!("Init.Prelude")), None);
    let _ = std::fs::remove_dir_all(&tmp);
}

/// spec 017 FR51: every row of a module's own file is read with its references checked, and its terms get the numbers in a store that they have there.
#[test]
fn a_module_packs_rows_check_and_thaw() {
    let lib = lib_lean();
    let img = Image::open_module(&lib.join("Init/Core.olean")).unwrap();
    let pack = adapter::module_pack(&name!("Init.Core").into(), &img, None, Vec::new()).unwrap();
    let p = Pack::of_bytes(pack).unwrap();
    let v = p.values().unwrap();
    for id in 0..v.len() {
        for r in v.get(id).unwrap().fields() {
            r.unwrap();
        }
    }
    let tt = slean_pack::terms::TermTables::of(&p).unwrap();
    for e in 0..tt.n_exprs {
        tt.expr(e).unwrap();
    }
    let store = slean_term::Store::new();
    tt.thaw_all(&mut store.builder()).unwrap();
    for e in (0..tt.n_exprs).step_by(7) {
        let its = slean_term::Terms::expr_view(&store, slean_term::ExprId(e));
        assert_eq!(its, tt.expr(e).unwrap());
    }
}

/// A module's objects as a Lean without the small allocator makes them: a binder's expression ends with its flag, and a
/// definition with its safety.
struct Unrounded<'a>(slean_olean::writer::ImageGraph<'a>);

impl slean_olean::writer::ObjGraph for Unrounded<'_> {
    type Id = slean_olean::Ptr;
    fn node(&self, id: Self::Id) -> slean_olean::Result<slean_olean::writer::Node<'_, Self::Id>> {
        use slean_olean::writer::Node;
        let mut node = self.0.node(id)?;
        if let Node::Ctor {
            tag,
            fields,
            scalars,
        } = &mut node
        {
            let ends = match (*tag, fields.len(), scalars.len()) {
                (6 | 7, 3, 16) | (8, 4, 16) => 9,
                (0, 4, 8) if scalars[1..] == [0; 7] => 1,
                (_, _, all) => all,
            };
            assert!(scalars[ends..].iter().all(|&b| b == 0));
            *scalars = &scalars[..ends];
        }
        Ok(node)
    }
}

/// spec 017 FR50: what a binder's expression or a definition says is stored the same whether it takes 41 bytes or 48: the
/// module's pack is.
#[test]
fn objects_of_no_whole_words_are_stored_as_the_others() {
    use slean_olean::writer::{Child, Compactor, ImageGraph};
    let dir = std::env::temp_dir().join(format!("slean-pack-unrounded-{}", std::process::id()));
    std::fs::create_dir_all(&dir).unwrap();
    for m in ["Lean/Expr", "Init/Core", "Lean/Meta/Basic"] {
        let img = Image::open_module(&lib_lean().join(format!("{m}.olean"))).unwrap();
        let of = Unrounded(ImageGraph { img: &img });
        let mut to = Compactor::new(img.parts()[0].header().base_addr);
        let mut files = Vec::new();
        for (part, x) in img
            .parts()
            .iter()
            .zip(["olean", "olean.server", "olean.private"])
        {
            let h = part.header();
            let root = Child::Obj(part.root());
            let bytes = to.write_part(&of, root, &h.lean_version, &h.githash, h.flags, h.version);
            files.push(dir.join(format!("M.{x}")));
            std::fs::write(files.last().unwrap(), bytes.unwrap()).unwrap();
        }
        let cut = Image::open_chain(&files).unwrap();
        let sizes = |img: &Image| {
            let mut odd = 0;
            for part in img.parts() {
                let range = part.object_range();
                let mut at = range.start;
                while at < range.end {
                    let o = img.obj(slean_olean::Ptr(at)).unwrap();
                    odd += usize::from(o.cs_sz() == 41 || o.cs_sz() == 49);
                    at += o.aligned_size() as u64;
                }
            }
            odd
        };
        assert!(
            sizes(&cut) > 100 && sizes(&img) == 0,
            "{m}: {}",
            sizes(&cut)
        );
        let pack = |img: &Image| {
            adapter::module_pack(&slean_base::name!("M").into(), img, None, Vec::new()).unwrap()
        };
        assert!(pack(&cut) == pack(&img), "{m}");
        files.iter().for_each(|f| std::fs::remove_file(f).unwrap());
    }
    std::fs::remove_dir_all(&dir).unwrap();
}
