//! A package pack of the Lean toolchain's own module packs (`LEAN_SYSROOT`, else `lean` on
//! PATH): each module's files come back from it.

use slean_olean::image::Image;
use slean_pack::format::{Level, Ref};
use slean_pack::index::{Index, IrIndex};
use slean_pack::raw::Pack;
use slean_pack::terms::TermTables;
use slean_pack::{adapter, merge};
use std::path::{Path, PathBuf};
use std::sync::Arc;

fn lib_lean() -> PathBuf {
    let root = match std::env::var_os("LEAN_SYSROOT") {
        Some(p) => PathBuf::from(p),
        None => {
            let out = std::process::Command::new("lean")
                .arg("--print-prefix")
                .output()
                .expect("Lean toolchain not found: set LEAN_SYSROOT or put `lean` on PATH");
            PathBuf::from(String::from_utf8(out.stdout).unwrap().trim())
        }
    };
    root.join("lib").join("lean")
}

/// The module pack of `name` from the toolchain's files.
fn module_pack(lib: &Path, name: &str) -> Pack {
    let olean = lib.join(name.replace('.', "/")).with_extension("olean");
    let img = Image::open_module(&olean).unwrap();
    let sig = olean.with_extension("ir.sig");
    let ir = sig.exists().then(|| {
        let irf = olean.with_extension("ir");
        let chain = if irf.exists() {
            vec![sig.clone(), irf]
        } else {
            vec![sig.clone()]
        };
        Image::open_chain(&chain).unwrap()
    });
    let bytes = adapter::module_pack(name, &img, ir.as_ref(), Vec::new()).unwrap();
    Pack::open(Arc::new(bytes)).unwrap()
}

/// spec 017 FR68: a merge interns its packs on threads and writes the bytes one thread interning
/// them in order writes (`package`, which interns them one after another): a term several modules
/// share gets the ids of the first module holding it, whatever thread interned it first.
#[test]
fn a_merge_on_threads_writes_what_a_merge_in_order_writes() {
    let lib = lib_lean();
    let names = [
        "Prelude",
        "Coe",
        "Notation",
        "Core",
        "SizeOf",
        "Tactics",
        "SimpLemmas",
        "PropLemmas",
        "Classical",
        "ByCases",
        "Control",
        "Conv",
        "Ext",
        "GetElem",
        "Guard",
        "Hints",
        "LetFun",
        "Meta",
        "NotationExtra",
        "RCases",
        "ShareCommon",
        "SizeOfLemmas",
        "Syntax",
        "System",
        "TacticsExtra",
        "Dynamic",
        "BinderPredicates",
        "MacroTrace",
        "MetaTypes",
        "Omega",
    ];
    let packs: Vec<Pack> = names
        .iter()
        .map(|n| module_pack(&lib, &format!("Init.{n}")))
        .collect();
    let refs: Vec<&Pack> = packs.iter().collect();
    let in_order = merge::package(&refs).unwrap();
    for _ in 0..3 {
        let on_threads =
            merge::package_with_overrides(&packs, &merge::MergeOptions::default()).unwrap();
        assert!(
            on_threads == in_order,
            "the merge on threads wrote other bytes"
        );
    }
}

/// spec 035 FR13: a pack's files are given one at a time, each once written: the files, in the
/// order, that `module_files` collects, and an error of their receiver stops the writing there.
#[test]
fn a_pack_s_files_are_given_one_at_a_time() {
    let lib = lib_lean();
    let packs: Vec<Pack> = ["Init.Prelude", "Init.Coe", "Init.Notation"]
        .iter()
        .map(|n| module_pack(&lib, n))
        .collect();
    let refs: Vec<&Pack> = packs.iter().collect();
    let pkg = Pack::open(Arc::new(merge::package(&refs).unwrap())).unwrap();
    let want = adapter::module_files(&pkg).unwrap();
    let mut got = Vec::new();
    adapter::for_each_module_file(&pkg, |p, b| {
        got.push((p.module, p.level, b));
        Ok(())
    })
    .unwrap();
    assert_eq!(got.len(), want.len());
    for ((m, l, a), (p, b)) in got.iter().zip(&want) {
        assert!(
            (*m, *l) == (p.module, p.level) && a == b,
            "module {m}'s part {l}"
        );
    }
    let mut given = 0;
    let stopped = adapter::for_each_module_file(&pkg, |_, _| {
        given += 1;
        match given {
            2 => Err(adapter::Error::Write("full".into())),
            _ => Ok(()),
        }
    });
    assert!(matches!(stopped, Err(adapter::Error::Write(m)) if m == "full"));
    assert_eq!(given, 2);
}

/// spec 017 FR53, FR52: a package pack of module packs gives back each module's own files, in
/// order and byte for byte, whatever the modules' order, holds a term two modules share once,
/// and indexes its modules, constants and IR declarations by name; its compact encoding rebuilds
/// the indexes. A
/// module's free variables are names, mapped like every other name (Init.Coe after
/// Init.Prelude grew an `fvar HAnd` when they were not).
#[test]
fn a_package_pack_gives_back_its_modules_files() {
    let lib = lib_lean();
    for names in [
        &["Init.Prelude", "Init.Coe", "Init.Notation", "Init.Core"][..],
        &["Init.Coe", "Init.Prelude"],
    ] {
        let packs: Vec<Pack> = names.iter().map(|n| module_pack(&lib, n)).collect();
        let mut want = Vec::new();
        for p in &packs {
            want.extend(adapter::module_files(p).unwrap());
        }
        let refs: Vec<&Pack> = packs.iter().collect();
        let pkg = Pack::open(Arc::new(merge::package(&refs).unwrap())).unwrap();
        assert_eq!(pkg.profile, slean_pack::format::Profile::Package as u8);
        let back = adapter::module_files(&pkg).unwrap();
        assert_eq!(back.len(), want.len());
        for (i, ((pa, a), (pb, b))) in back.iter().zip(&want).enumerate() {
            // The same part (its ids are the package's).
            assert_eq!(
                (pa.level, pa.base_addr, &pa.githash, pa.is_module),
                (pb.level, pb.base_addr, &pb.githash, pb.is_module),
                "{names:?}: part {i}"
            );
            assert!(a == b, "{names:?}: part {i}'s file differs");
        }
        // A term the modules share is one row: fewer names than the module packs hold together.
        let n = |p: &Pack| TermTables::of(p).unwrap().n_names;
        assert!(n(&pkg) < packs.iter().map(n).sum::<u32>());
        // Each module's files come back from it alone, and the index finds every module and
        // constant by its name's hash.
        let mut at = 0;
        for m in 0..packs.len() as u32 {
            let own = adapter::module_files_of(&pkg, m).unwrap();
            assert!(own.iter().zip(&want[at..]).all(|((_, a), (_, b))| a == b));
            at += own.len();
        }
        assert_eq!(at, want.len());
        let tt = TermTables::of(&pkg).unwrap();
        let index = Index::of(&pkg).unwrap();
        let hash = |name: u32| tt.name(name).unwrap().hash();
        let modules = pkg.modules().unwrap();
        for m in 0..modules.len() {
            let row = modules.get(m).unwrap();
            assert!(index.modules(hash(row.name)).any(|r| r == m));
        }
        let consts = pkg.consts().unwrap();
        for c in 0..consts.len() {
            let row = consts.get(c).unwrap();
            assert!(index.consts(hash(row.name)).any(|r| r == c));
        }
        assert_eq!(index.consts(0x5eed).count(), 0);
        // Every IR declaration of every IR part is in the IR index under its name's hash.
        let ir = IrIndex::of(&pkg).unwrap();
        let values = pkg.values().unwrap();
        let fields = |v: u32| -> Vec<Ref> {
            values
                .get(v)
                .unwrap()
                .fields()
                .map(|f| f.unwrap())
                .collect()
        };
        let mut decls = 0;
        for part in adapter::part_infos(&pkg).unwrap() {
            if part.level < Level::Ir as u8 {
                continue;
            }
            for pair in fields(part.entries) {
                let Ref::Value(pair) = pair else { continue };
                let p = fields(pair);
                let (Some(Ref::Name(ext)), Some(Ref::Value(ds))) = (p.first(), p.get(1)) else {
                    continue;
                };
                if adapter_name(&tt, *ext) != "Lean.IR.declMapExt" {
                    continue;
                }
                for d in fields(*ds) {
                    let Ref::Value(d) = d else { continue };
                    let Some(Ref::Name(n)) = fields(d).first().copied() else {
                        continue;
                    };
                    assert!(ir.decls(hash(n)).any(|r| r == d));
                    decls += 1;
                }
            }
        }
        assert!(decls > 100, "{decls} IR declarations");
        // Its compact encoding leaves both indexes out and its unpack builds them again (FR52).
        let c = slean_pack::compact::encode(&pkg, 3).unwrap();
        assert_eq!(slean_pack::compact::decode(&c).unwrap(), pkg.bytes());
    }
}

/// spec 017 DEC-13: merging an existing `Profile::Package` pack with overlay `Profile::Module`
/// packs replaces shadowed modules, garbage-collects shadowed constants, and gives back every
/// surviving module's `.olean`/`.olean.server`/`.olean.private`/`.ir.sig`/`.ir` files byte for
/// byte with valid `Index`, `IrIndex`, and `LakeTraces`.
#[test]
fn package_with_overrides_replaces_real_stdlib_modules_byte_for_byte() {
    let lib = lib_lean();
    let names = ["Init.Prelude", "Init.Coe", "Init.Notation", "Init.Core"];
    let packs: Vec<Pack> = names.iter().map(|n| module_pack(&lib, n)).collect();
    let refs: Vec<&Pack> = packs.iter().collect();

    // Clean baseline package pack of all 4 modules.
    let clean = Pack::open(Arc::new(merge::package(&refs).unwrap())).unwrap();

    // Base pack of [Prelude, Coe, Notation], then overlay [Coe (shadowing), Core (new)].
    let base = Pack::open(Arc::new(merge::package(&refs[..3]).unwrap())).unwrap();
    let opts = merge::MergeOptions {
        pkg_name: Some("Init"),
        extra_traces: &Default::default(),
        preserve_records: true,
    };
    let merged_bytes =
        merge::package_with_overrides(&[&base, &packs[1], &packs[3]], &opts).unwrap();
    let merged = Pack::open(Arc::new(merged_bytes)).unwrap();

    assert_eq!(
        adapter::module_names(&merged).unwrap(),
        vec!["Init.Prelude", "Init.Notation", "Init.Coe", "Init.Core"]
    );
    assert_eq!(
        merged.consts().unwrap().len(),
        clean.consts().unwrap().len(),
        "shadowed Init.Coe constants must be garbage-collected"
    );
    for (idx, p) in packs.iter().enumerate() {
        let row = adapter::module_row_in(&merged, names[idx]).unwrap();
        let want = adapter::module_files(p).unwrap();
        let got = adapter::module_files_of(&merged, row).unwrap();
        assert_eq!(got.len(), want.len(), "module {} part count", names[idx]);
        for ((pa, a), (pb, b)) in got.iter().zip(&want) {
            assert_eq!(
                (pa.level, pa.base_addr, &pa.githash, pa.is_module),
                (pb.level, pb.base_addr, &pb.githash, pb.is_module)
            );
            assert!(a == b, "module {} part {} differs", names[idx], pa.level);
        }
    }
    // Verify Index and IrIndex work on the overridden pack too.
    let tt = TermTables::of(&merged).unwrap();
    let index = Index::of(&merged).unwrap();
    let modules = merged.modules().unwrap();
    for m in 0..modules.len() {
        let row = modules.get(m).unwrap();
        let h = tt.name(row.name).unwrap().hash();
        assert!(index.modules(h).any(|r| r == m));
    }
    let _ = IrIndex::of(&merged).unwrap();
}

/// Name `n`'s components, joined by dots.
fn adapter_name(tt: &TermTables, mut n: u32) -> String {
    let mut c = Vec::new();
    loop {
        match tt.name(n).unwrap().view() {
            slean_term::NameView::Anonymous => break,
            slean_term::NameView::Str(p, s) => {
                c.push(tt.str(s.0).unwrap().to_owned());
                n = p.0;
            }
            slean_term::NameView::Num(p, k) => {
                c.push(k.to_string());
                n = p.0;
            }
        }
    }
    c.reverse();
    c.join(".")
}
