//! Integration tests against the reference Lean toolchain's own .olean files
//! (`$LEAN_SYSROOT`, else `lean --print-prefix`; CI installs Lean v4.36.0).

use slean_base::name;
use slean_base::names::Name;
use slean_olean::closure::{find_oleans, in_library, open_closure};
use slean_olean::decode::{ConstantInfo, Decoder};
use slean_olean::image::check_child;
use slean_olean::term::TermsSink;
use slean_olean::{Image, ModuleData, Ptr};
use slean_term::decl::{InductiveVal, QuotVal};
use slean_term::{Store, Terms};
use std::path::PathBuf;

fn lib_lean() -> PathBuf {
    let stock = slean_test_env::stock_toolchain().unwrap_or_else(|e| panic!("{e}"));
    stock.join("lib/lean")
}

/// spec 017 FR2, spec 036 FR4: the toolchain's module files have its release's header, and that
/// release is the branch's (`slean_base::lean_release`): Lean v4.37.0's version, format 4.
#[test]
fn headers_are_the_toolchains() {
    let lib = lib_lean();
    // `lean --version`: `Lean (version 4.37.0, x86_64-unknown-linux-gnu, commit …, Release)`.
    let out = std::process::Command::new(lib.join("../../bin/lean"))
        .arg("--version")
        .output()
        .expect("the toolchain's lean");
    let text = String::from_utf8(out.stdout).unwrap();
    let version = text
        .split("version ")
        .nth(1)
        .and_then(|s| s.split([',', ' ']).next())
        .expect("a version")
        .to_owned();
    assert_eq!(
        version,
        slean_base::lean_release::VERSION,
        "not the branch's Lean release"
    );
    let format = 4;
    let img = Image::open_module(&lib.join("Init/Prelude.olean")).unwrap();
    assert_eq!(
        img.parts().len(),
        3,
        ".olean, .olean.server, .olean.private"
    );
    for p in img.parts() {
        assert_eq!(p.header().lean_version, version);
        assert_eq!(p.header().version, format);
    }
}

/// The least that a module's file can hold: an object whose fields are one empty array.
struct Least;

impl slean_olean::writer::ObjGraph for Least {
    type Id = usize;
    fn node(&self, id: usize) -> slean_olean::Result<slean_olean::writer::Node<'_, usize>> {
        use slean_olean::writer::{Child, Node};
        Ok(match id {
            0 => Node::Ctor {
                tag: 0,
                fields: vec![Child::Obj(1); 5],
                scalars: &[0; 8],
            },
            _ => Node::Array(vec![]),
        })
    }
}

/// spec 017 FR2: a file that another Lean wrote is refused where stock Lean refuses it, in its words. Stock Lean is asked,
/// about each of the 256 formats, all flags but the one that is slean's own, each byte of the commit, and the text of
/// the version, by which neither goes. (Of a format that slean reads, the file is a whole one: stock Lean reads on.)
#[test]
fn a_file_of_another_lean_is_refused() {
    use slean_base::lean_release::{GITHASH, VERSION};
    use slean_olean::header::{FLAG_GMP, FLAG_PACK_REFS, FORMATS, Header};
    use slean_olean::writer::{Child, Compactor};
    let whole = |format: u8| {
        // (3 is laid out as 4 is)
        let mut to = Compactor::new(0x1000_0000);
        let layout = if format == 2 { 2 } else { 4 };
        let made = to.write_part(&Least, Child::Obj(0), VERSION, GITHASH, FLAG_GMP, layout);
        let mut bytes = made.unwrap();
        bytes[5] = format;
        bytes
    };
    let ours = whole(FORMATS[0]);
    let with = |at: usize, text: &[u8]| {
        let mut b = ours.clone();
        b[at..at + text.len()].copy_from_slice(text);
        b
    };
    let formats = (0..=255).map(|v| match FORMATS.contains(&v) {
        true => (format!("format {v}"), whole(v)),
        false => (format!("format {v}"), with(5, &[v])),
    });
    let both = FLAG_GMP | FLAG_PACK_REFS;
    let flags = (0..=255)
        .filter(|&f| f != both)
        .map(|f| (format!("flags {f}"), with(6, &[f])));
    let commits = (40..80).map(|at| (format!("byte {at}"), with(at, &[ours[at] ^ 1])));
    let version = ("another version's text".to_string(), with(7, b"4.0.0"));
    let files: Vec<(String, Vec<u8>)> = formats
        .chain(flags)
        .chain(commits)
        .chain([version])
        .collect();

    let dir = std::env::temp_dir().join(format!("slean-headers-{}", std::process::id()));
    std::fs::create_dir_all(&dir).unwrap();
    let path = |k: usize| dir.join(format!("{k}.olean"));
    for (k, (_, bytes)) in files.iter().enumerate() {
        std::fs::write(path(k), bytes).unwrap();
    }
    let ask = dir.join("Ask.lean");
    let text = "import Lean
def main (args : List String) : IO Unit := do
  for k in [0:args[1]!.toNat!] do
    try
      discard <| Lean.readModuleData <| (args[0]! : System.FilePath) / s!\"{k}.olean\"
      IO.println \"read\"
    catch e => IO.println e
";
    std::fs::write(&ask, text).unwrap();
    let stock = lib_lean().join("../../bin/lean");
    let said = std::process::Command::new(stock)
        .arg("--run")
        .arg(&ask)
        // (Windows takes no command line that names them all)
        .arg(&dir)
        .arg(files.len().to_string())
        .output()
        .expect("stock Lean");
    let said = String::from_utf8(said.stdout).unwrap();
    let said: Vec<&str> = said.lines().collect();
    assert_eq!(
        said.len(),
        files.len(),
        "it ended after {:?}",
        files.get(said.len())
    );
    for (k, (what, bytes)) in files.iter().enumerate() {
        let ours = match Header::parse(bytes) {
            Ok(_) => "read".to_string(),
            Err(wrong) => wrong.at(path(k).display()),
        };
        assert_eq!(ours, said[k], "{what}");
    }
    assert!(Header::parse(&with(6, &[both])).is_ok_and(|h| h.pack_refs()));
    std::fs::remove_dir_all(&dir).unwrap();
}

/// A module's data as a Lean without the small allocator makes it: its constructors end with their last scalar, and not at a
/// whole word. Its entries are one object twice and one that says the same in whole words.
struct Unrounded;

impl slean_olean::writer::ObjGraph for Unrounded {
    type Id = usize;
    fn node(&self, id: usize) -> slean_olean::Result<slean_olean::writer::Node<'_, usize>> {
        use slean_olean::writer::{Child, Node};
        let binder = |scalars| Node::Ctor {
            tag: 0,
            fields: vec![Child::Scalar(1); 4],
            scalars,
        };
        Ok(match id {
            0 => Node::Ctor {
                tag: 0,
                fields: [1, 1, 1, 1, 2].map(Child::Obj).to_vec(),
                scalars: &[0],
            },
            1 => Node::Array(vec![]),
            2 => Node::Array([3, 4, 5].map(Child::Obj).to_vec()),
            3 | 4 => binder(&[1]),
            _ => binder(&[1, 0, 0, 0, 0, 0, 0, 0]),
        })
    }
}

/// spec 017 FR2: a constructor of 41 bytes is written with that size, room for 48 and none shared with an equal one of 48.
/// Stock Lean, which is given the file, writes the same bytes again.
#[test]
fn a_constructor_keeps_a_size_of_no_whole_words() {
    use slean_base::lean_release::{GITHASH, VERSION};
    use slean_olean::header::{FLAG_GMP, FORMATS};
    use slean_olean::writer::{Child, Compactor, base_address};
    let name: slean_base::names::Name = slean_base::name!("Unrounded").into();
    let mut to = Compactor::new(base_address(name.lean_hash()));
    let layout = if FORMATS[0] == 2 { 2 } else { 4 };
    let ours = to.write_part(
        &Unrounded,
        Child::Obj(0),
        VERSION,
        GITHASH,
        FLAG_GMP,
        layout,
    );
    let ours = ours.unwrap();

    let dir = std::env::temp_dir().join(format!("slean-unrounded-{}", std::process::id()));
    std::fs::create_dir_all(&dir).unwrap();
    let [given, again, ask] = ["Given.olean", "Again.olean", "Ask.lean"].map(|f| dir.join(f));
    std::fs::write(&given, &ours).unwrap();
    let text = "import Lean
def main (args : List String) : IO Unit := do
  let (data, _) ← Lean.readModuleData args[0]!
  Lean.saveModuleData args[1]! `Unrounded data
";
    std::fs::write(&ask, text).unwrap();
    let said = std::process::Command::new(lib_lean().join("../../bin/lean"))
        .arg("--run")
        .args([&ask, &given, &again])
        .output()
        .expect("stock Lean");
    assert!(
        said.status.success(),
        "{}",
        String::from_utf8_lossy(&said.stderr)
    );
    assert!(
        ours == std::fs::read(&again).unwrap(),
        "stock Lean writes it otherwise"
    );

    let img = Image::open_module(&again).unwrap();
    let range = img.parts()[0].object_range();
    let (mut at, mut sizes) = (range.start, Vec::new());
    while at < range.end {
        let o = img.obj(Ptr(at)).unwrap();
        if o.is_ctor() {
            sizes.push(o.cs_sz());
        }
        at += o.aligned_size() as u64;
    }
    assert_eq!(sizes, [41, 48, 49]);
    std::fs::remove_dir_all(&dir).unwrap();
}

/// Walk every object of a module chain in address order: sizes add up to each part's end and
/// every pointer goes backwards to an object start.
#[test]
fn object_walk_invariants() {
    let lib = lib_lean();
    for m in ["Init/Prelude.olean", "Init/Core.olean", "Lean/Expr.olean"] {
        let img = Image::open_module(&lib.join(m)).unwrap();
        let mut starts = std::collections::HashSet::new();
        for part in img.parts() {
            let range = part.object_range();
            let mut addr = range.start;
            while addr < range.end {
                let o = img.obj(Ptr(addr)).unwrap();
                for c in o.children() {
                    check_child(o.ptr, c).unwrap();
                    assert!(c.is_scalar() || starts.contains(&c.0), "{m}: {c:?}");
                }
                starts.insert(addr);
                addr += o.aligned_size() as u64;
            }
            assert_eq!(addr, range.end, "{m}: objects end at the part's end");
            img.obj(part.root()).unwrap();
        }
    }
}

/// spec 014 FR90: what a module's files say twice, each of stock Lean's says the same both times: the modules
/// of `Init/Data/Nat`, one of every kind of literal, and one that shows little of itself.
#[test]
fn stock_modules_say_the_same_twice() {
    let lib = lib_lean();
    let mut files = find_oleans(&lib.join("Init/Data/Nat")).unwrap();
    assert!(files.len() > 20, "{}", files.len());
    files.extend(["Init/Prelude.olean", "Lean/Expr.olean"].map(|m| lib.join(m)));
    for f in files {
        let img = Image::open_module(&f).unwrap();
        slean_olean::agree::check(&img).unwrap_or_else(|e| panic!("{}: {e}", f.display()));
    }
}

/// Every module under `Init/Data/Nat` decodes (all constants, into one shared store). The whole
/// library and Mathlib are read through stores by `xtask slean-native-corpus` at milestones
/// (debug builds are too slow for all of it in CI).
#[test]
fn decode_init_data_nat() {
    let lib = lib_lean();
    let files = find_oleans(&lib.join("Init/Data/Nat")).unwrap();
    assert!(files.len() > 20, "{} modules", files.len());
    let store = Store::new();
    let mut b = store.builder();
    let mut consts = 0;
    for f in &files {
        let img = Image::open_module(f).unwrap();
        let md = ModuleData::read(&img, img.root()).unwrap();
        let mut sink = TermsSink(&mut b);
        let mut dec = Decoder::new(&img, &mut sink);
        for &c in &md.constants {
            dec.constant(c)
                .unwrap_or_else(|e| panic!("{}: {e}", f.display()));
            consts += 1;
        }
    }
    assert!(consts > 3_000, "{consts} constants");
}

#[test]
fn prelude_contents() {
    let img = Image::open_module(&lib_lean().join("Init/Prelude.olean")).unwrap();
    let md = ModuleData::read(&img, img.root()).unwrap();
    assert!(md.is_module);
    assert!(md.imports.is_empty());
    assert!(
        md.entries_of(&img, slean_base::name!("Lean.IR.declMapExt"))
            .unwrap()
            .is_some()
    );
    let store = Store::new();
    let mut b = store.builder();
    let mut sink = TermsSink(&mut b);
    let mut dec = Decoder::new(&img, &mut sink);
    let mut found = 0;
    for &c in &md.constants {
        let ci = dec.constant(c).unwrap();
        match ci {
            ConstantInfo::Induct(InductiveVal {
                cval: ref cv,
                num_params,
                ref ctors,
                is_rec,
                ..
            }) if dec.sink.0.name_to_string(cv.name) == "Nat" => {
                assert_eq!(num_params, 0);
                assert!(is_rec);
                let ctors: Vec<_> = ctors
                    .iter()
                    .map(|n| dec.sink.0.name_to_string(*n))
                    .collect();
                assert_eq!(ctors, ["Nat.zero", "Nat.succ"]);
                found += 1;
            }
            ConstantInfo::Quot(QuotVal { cval: ref cv, .. })
                if dec.sink.0.name_to_string(cv.name) == "Quot" =>
            {
                found += 1;
            }
            _ => {}
        }
    }
    assert_eq!(found, 2);
}

/// Lean orders a closure depth-first, each module after its imports.
#[test]
fn closure_order() {
    let lib = lib_lean();
    let closure = open_closure(&in_library(&lib), &[name!("Init").into()]).unwrap();
    let names: Vec<&Name> = closure.iter().map(|m| &m.name).collect();
    assert_eq!(names.first(), Some(&&name!("Init.Prelude").into()));
    assert_eq!(names.last(), Some(&&name!("Init").into()));
    let pos: std::collections::HashMap<&Name, usize> =
        names.iter().enumerate().map(|(i, n)| (*n, i)).collect();
    for (i, m) in closure.iter().enumerate() {
        for imp in slean_olean::closure::imports_of(&m.image, &m.data).unwrap() {
            assert!(pos[&imp] < i, "{} imports later module", names[i]);
        }
    }
}

/// Re-compacting a module chain with slean's writer reproduces the files byte for byte.
/// spec 017 FR1: a module file compacted again gives back its bytes.
#[test]
fn recompact_is_byte_identical() {
    let lib = lib_lean();
    for m in [
        "Init/Prelude.olean",
        "Init/Core.olean",
        "Init/Data/Nat/Basic.olean",
    ] {
        let img = Image::open_module(&lib.join(m)).unwrap();
        let out = slean_olean::writer::recompact(&img).unwrap();
        for (part, new) in img.parts().iter().zip(&out) {
            assert!(part.bytes() == new.as_slice(), "{}", part.path().display());
        }
    }
}

/// The files of `img` written again: every constant decoded into slean-term and laid out from there, all else as it is there.
fn with_its_constants_made_again(img: &Image) -> Vec<Vec<u8>> {
    use slean_olean::encode::Encoder;
    use slean_olean::image::Ptr;
    use slean_olean::writer::{Child, Compactor, ImageGraph};
    let store = slean_term::Store::new();
    let mut b = store.builder();
    let mut parts = Vec::new();
    {
        let mut sink = slean_olean::term::TermsSink(&mut b);
        let mut dec = slean_olean::decode::Decoder::new(img, &mut sink);
        for part in img.parts() {
            let data = slean_olean::ModuleData::read(img, part.root()).unwrap();
            let its = data.constants.iter().map(|&c| dec.constant(c).unwrap());
            parts.push((part, its.collect::<Vec<_>>()));
        }
    }
    let mut to = Compactor::<Ptr>::new(img.parts()[0].header().base_addr);
    // (terms that are there once don't know which big numbers were two objects: `writer::recompact_with`)
    to.share_mpz = true;
    let mut enc = Encoder::new(&b, to);
    let file = |(part, constants): &(&slean_olean::Part, Vec<_>)| {
        let (h, o) = (part.header(), img.obj(part.root()).unwrap());
        let new = enc.to.open_part(h.version).unwrap();
        let mut words = Vec::new();
        for (i, p) in o.fields().enumerate() {
            words.push(match i {
                2 => {
                    let its = constants.iter().map(|c| enc.constant(c).unwrap());
                    let its = its.collect::<Vec<_>>();
                    enc.array(&its).unwrap()
                }
                _ if p.is_scalar() => p.0,
                _ => enc.to.compact(&ImageGraph { img }, Child::Obj(p)).unwrap(),
            });
        }
        let root = enc.ctor(o.tag(), &words, o.scalars()).unwrap();
        enc.to
            .close_part(new, root, &h.lean_version, &h.githash, h.flags)
    };
    parts.iter().map(file).collect()
}

/// Decoding every constant into slean-term and encoding it back (computed fields included)
/// reproduces the files, up to the identity of equal bignums, which hash-consing erases.
/// spec 017 FR1: decoding and re-encoding gives back the bytes.
#[test]
fn typed_round_trip_is_byte_identical() {
    let lib = lib_lean();
    for m in [
        "Init/Prelude.olean",
        "Init/Core.olean",
        "Init/GrindInstances/Ring/UInt.olean",
        "Lean/Expr.olean",
    ] {
        let img = Image::open_module(&lib.join(m)).unwrap();
        let out = with_its_constants_made_again(&img);
        let reference = slean_olean::writer::recompact_with(&img, true).unwrap();
        for ((part, new), r) in img.parts().iter().zip(&out).zip(&reference) {
            assert!(r == new, "{}", part.path().display());
        }
    }
}

/// The kernel input of a closure refers only backwards: every constant a record mentions
/// belongs to an earlier record (or to the record itself, or to its unsafe/partial block),
/// inductive blocks carry their constructors and recursors, and `Quot` precedes `Quot.mk`.
#[test]
fn closure_decls_refer_backwards() {
    use slean_term::decl::{ConstantInfo as K, ExportDecl};
    use slean_term::{ExprId, ExprView, NameId};
    use std::collections::HashSet;
    let search = in_library(&lib_lean());
    let closure = open_closure(&search, &[name!("Init.Core").into()]).unwrap();
    let infos = slean_olean::decls::closure_infos(&closure).unwrap();
    let t = &infos.store;
    let input = slean_olean::decls::order_decls(t, &infos.infos, &|_, _, _| {}, &|_| true).unwrap();
    let total: usize = closure.iter().map(|m| m.data.constants.len()).sum();
    let mut seen: HashSet<NameId> = HashSet::new();
    let mut count = 0;
    let consts_of = |e: ExprId, out: &mut HashSet<NameId>| {
        let mut stack = vec![e];
        let mut visited = HashSet::new();
        while let Some(e) = stack.pop() {
            if !visited.insert(e) {
                continue;
            }
            match t.expr_view(e) {
                ExprView::Const(n, _) => {
                    out.insert(n);
                }
                ExprView::App(f, a) => stack.extend([f, a]),
                ExprView::Lam(_, x, b, _) | ExprView::Pi(_, x, b, _) => stack.extend([x, b]),
                ExprView::Let(_, x, v, b, _) => stack.extend([x, v, b]),
                ExprView::MData(_, b) => stack.push(b),
                ExprView::Proj(s, _, b) => {
                    out.insert(s);
                    stack.push(b);
                }
                _ => {}
            }
        }
    };
    for d in &input.decls[..] {
        let mut own: HashSet<NameId> = HashSet::new();
        let mut refs: HashSet<NameId> = HashSet::new();
        let mut infos: Vec<K> = Vec::new();
        match d {
            ExportDecl::Constant(c) => infos.push(c.clone()),
            ExportDecl::Inductive { types, ctors, recs } => {
                assert!(!types.is_empty());
                let all: Vec<NameId> = types.iter().map(|x| x.cval.name).collect();
                assert_eq!(types[0].all, all, "block types in `all` order");
                let want: Vec<NameId> = types.iter().flat_map(|x| x.ctors.clone()).collect();
                let got: Vec<NameId> = ctors.iter().map(|c| c.cval.name).collect();
                assert_eq!(want, got, "constructors of {}", t.name_to_string(all[0]));
                assert!(
                    recs.len() >= types.len(),
                    "recursors of {}",
                    t.name_to_string(all[0])
                );
                infos.extend(types.iter().cloned().map(K::Induct));
                infos.extend(ctors.iter().cloned().map(K::Ctor));
                infos.extend(recs.iter().cloned().map(K::Rec));
            }
        }
        for c in &infos {
            own.insert(c.name());
            if let K::Defn(v) = c {
                own.extend(v.all.iter().copied());
            }
            consts_of(c.cval().ty, &mut refs);
            if let Some(v) = c.value() {
                consts_of(v, &mut refs);
            }
            if let K::Rec(r) = c {
                for rule in &r.rules {
                    consts_of(rule.rhs, &mut refs);
                }
            }
        }
        for r in &refs {
            assert!(
                seen.contains(r) || own.contains(r),
                "{} refers to {} before its record",
                t.name_to_string(infos[0].name()),
                t.name_to_string(*r)
            );
        }
        count += infos.len();
        seen.extend(
            own.iter()
                .copied()
                .filter(|n| infos.iter().any(|c| c.name() == *n)),
        );
    }
    assert_eq!(count + input.duplicates.len(), total);
    let pos = |s: &str| {
        input
            .decls
            .iter()
            .position(|d| matches!(d, ExportDecl::Constant(c) if t.name_to_string(c.name()) == s))
            .unwrap()
    };
    assert!(pos("Quot") < pos("Quot.mk"));
    assert!(pos("Quot") < pos("Quot.lift") && pos("Quot") < pos("Quot.ind"));
}

/// spec 003 FR18 (perf-sat's fuzzing): a damaged `.olean` whose string declares a size near
/// `usize::MAX` is refused when its names and constants are decoded, never a panic on the
/// overflow.
#[test]
fn a_string_size_past_the_region_is_refused() {
    let path =
        std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join("tests/data/huge-string-size.olean");
    let mut bytes = std::fs::read(&path).unwrap();
    // (every branch's tests read it, as a file of its own release: spec 017 FR2)
    bytes[40..80].copy_from_slice(slean_base::lean_release::GITHASH.as_bytes());
    let part = slean_olean::image::Part::from_vec(path.clone(), bytes);
    let refused = match part.and_then(|p| Image::from_parts(vec![p])) {
        Err(_) => true,
        Ok(img) => match ModuleData::read(&img, img.root()) {
            Err(_) => true,
            Ok(md) => {
                let store = Store::new();
                let mut b = store.builder();
                let mut sink = TermsSink(&mut b);
                let mut dec = Decoder::new(&img, &mut sink);
                let all_names = md
                    .const_names
                    .iter()
                    .chain(&md.extra_const_names)
                    .chain(md.imports.iter().map(|i| &i.module))
                    .chain(md.entries.iter().map(|e| &e.0));
                let names: Vec<bool> = all_names.map(|&n| dec.name(n).is_err()).collect();
                let consts: Vec<bool> = md
                    .constants
                    .iter()
                    .map(|&c| dec.constant(c).is_err())
                    .collect();
                names.into_iter().chain(consts).any(|e| e)
            }
        },
    };
    assert!(refused);
}

/// spec 017 FR22's region reading (perf-corpus-lake: compfiles' Usa2011P4, `2 ^ 2 ^ n`): a bignum
/// of 64 KiB or more, whose 16-bit header size Lean's compactor writes modulo 2^16, is read back
/// whole, its size taken from its limb count.
#[test]
fn a_bignum_past_64_kib_reads_back() {
    use slean_olean::writer::{Child, Compactor, Node, ObjGraph};
    struct Big(Vec<u64>);
    impl ObjGraph for Big {
        type Id = u32;
        fn node(&self, _: u32) -> slean_olean::Result<Node<'_, u32>> {
            Ok(Node::Mpz(false, self.0.clone()))
        }
    }
    let limbs: Vec<u64> = (0..9000u64)
        .map(|i| i.wrapping_mul(0x9e37_79b9_7f4a_7c15) | 1)
        .collect();
    let mut c = Compactor::new(0x1000_0000);
    let bytes = c
        .write_part(
            &Big(limbs.clone()),
            Child::Obj(0),
            slean_base::lean_release::VERSION,
            slean_base::lean_release::GITHASH,
            slean_olean::header::FLAG_GMP,
            4,
        )
        .unwrap();
    let part = slean_olean::image::Part::from_vec(PathBuf::from("Big.olean"), bytes).unwrap();
    let root = part.root();
    let img = Image::from_parts(vec![part]).unwrap();
    let (neg, back) = img.obj(root).unwrap().mpz_limbs().unwrap();
    assert!(!neg);
    assert_eq!(back, limbs);
}

/// spec 003 FR18 (perf-sat's fuzzing): a part whose closure table claims more entries
/// than its file holds is refused before any room is made for them (up to 34 GB asked for).
#[test]
fn a_closure_table_longer_than_its_file_is_refused() {
    use slean_olean::writer::{Child, Compactor, Node, ObjGraph};
    struct One;
    impl ObjGraph for One {
        type Id = u32;
        fn node(&self, _: u32) -> slean_olean::Result<Node<'_, u32>> {
            Ok(Node::String(b"x", 1))
        }
    }
    let mut bytes = Compactor::new(0x1000_0000)
        .write_part(
            &One,
            Child::Obj(0),
            slean_base::lean_release::VERSION,
            slean_base::lean_release::GITHASH,
            slean_olean::header::FLAG_GMP,
            4,
        )
        .unwrap();
    assert!(slean_olean::image::Part::from_vec(PathBuf::from("A.olean"), bytes.clone()).is_ok());
    // `num_closure_offsets`, right after the data: every entry it claims missing.
    let n = bytes.len() - 8;
    bytes[n..n + 4].copy_from_slice(&u32::MAX.to_le_bytes());
    let err = slean_olean::image::Part::from_vec(PathBuf::from("A.olean"), bytes)
        .err()
        .expect("refused")
        .to_string();
    assert!(
        err.contains("a closure table longer than its file"),
        "{err}"
    );
}
