//! Unit tests of `slean_lean::server::server::references`.

use lean_obj::{LString, Obj, Value};
use lean_types::init::system::file_path::{FilePath, FilePathApi};
use lean_types::lean::data::lsp::internal::{ImportInfoApi, LocationApi, RefInfoApi};
use lean_types::lean::server::references::IleanApi;
use lean_types::prelude::*;

/// A `TreeMap`'s entries, in order.
fn entries(m: &Obj) -> Vec<(Obj, Obj)> {
    slean_rt::containers::tree_map::raw::foldl(m, Vec::new(), |mut v, k, x| {
        v.push((k.clone(), x.clone()));
        v
    })
}

/// A location's four positions and its parent declaration.
fn location(l: &lean_types::lean::data::lsp::internal::Location) -> (Vec<u64>, String) {
    let n = |x: &lean_obj::Nat| x.to_u64().unwrap();
    (
        vec![
            n(l.start_pos_line()),
            n(l.start_pos_character()),
            n(l.end_pos_line()),
            n(l.end_pos_character()),
        ],
        l.parent_decl().as_str().to_owned(),
    )
}

/// spec 031 FR118: a module's `.ilean` its pack holds loads from its tree, and a `.ilean` file
/// from its text parsed into the same tree, without Lean's JSON: version, module, direct imports,
/// references (constants and locals, in their order; a definition or none; usages with and without
/// their parent declaration) and declarations.
#[test]
fn a_held_ilean_loads_from_its_tree() {
    let json = r#"{"decls":{"Lib.A.f":[1,4,1,5,1,0,1,25],"Lib.A.g":[6,0,7,2,6,4,6,9]},"directImports":[["Init",false,false,true],["Lib.B",true,true,false]],"module":"Lib.A","references":[[0,"Init.Prelude","Nat"],{"definition":null,"usages":[[1,8,1,11],[2,3,2,6,"Lib.A.f"]]},[0,"Lib.A","Lib.A.f"],{"definition":[1,4,1,5],"usages":[[3,0,3,1,"Lib.A.g"]]},[1,"Lib.A","_uniq.12"],{"definition":[3,1,3,2],"usages":[]}],"version":6}"#;
    let of_tree = |t: slean_pack::ilean::Tree<'_>| {
        slean_lean::data::data::lsp::ilean_json::ilean_of_tree(&t).is_some()
    };
    assert_eq!(
        slean_pack::ilean::with_text_tree(json.as_bytes(), of_tree),
        Some(true),
        "built from its tree, not from Lean's JSON"
    );
    let d = std::env::temp_dir().join(format!("slean-ilean-load-{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&d);
    let held = d.join("build/lib/lean/Lib");
    std::fs::create_dir_all(&held).unwrap();
    // A module pack holding it (spec 017 FR62).
    let pack = slean_pack::write::to_bytes(
        slean_pack::format::Profile::Module,
        "t",
        &[
            slean_pack::write::Section {
                kind: slean_pack::format::SectionKind::Str,
                level: 0,
                rows: 1,
                bytes: vec![7u8; 10],
            },
            slean_pack::ilean::module_section(&slean_base::name!("Lib.A").into(), json.as_bytes()),
            slean_pack::lake_traces::slot_section(),
        ],
    )
    .0;
    std::fs::write(held.join("A.slean"), pack).unwrap();
    let loose = d.join("loose");
    std::fs::create_dir_all(&loose).unwrap();
    std::fs::write(loose.join("A.ilean"), json).unwrap();
    for at in [held.join("A.ilean"), loose.join("A.ilean")] {
        let path = FilePath::mk(LString::new(&at.to_string_lossy()));
        let i = slean_lean::server::server::references::ilean_load(&path)
            .map_err(|_| "load failed")
            .unwrap();
        check(&i);
    }
    let _ = std::fs::remove_dir_all(&d);
}

/// The `Ilean` of the test's `.ilean`.
fn check(i: &lean_types::lean::server::references::Ilean) {
    assert_eq!(i.version().to_u64(), Some(6));
    assert_eq!(
        slean_init::core_data::init::data::to_string::name::name_to_string(
            i.module().clone(),
            true
        )
        .as_str(),
        "Lib.A"
    );
    let imports: Vec<(String, bool, bool, bool)> = i
        .direct_imports()
        .iter()
        .map(|x| {
            (
                x.module().as_str().to_owned(),
                x.is_private(),
                x.is_all(),
                x.is_meta(),
            )
        })
        .collect();
    assert_eq!(
        imports,
        [
            ("Init".to_owned(), false, false, true),
            ("Lib.B".to_owned(), true, true, false)
        ]
    );
    type Refs = Vec<(String, Option<(Vec<u64>, String)>, Vec<(Vec<u64>, String)>)>;
    let refs: Refs = entries(i.references().as_obj())
        .into_iter()
        .map(|(k, v)| {
            use lean_types::lean::data::lsp::internal::{RefIdent, RefIdentView, RefInfo};
            let k = match RefIdent::cast_ref(&k).view() {
                RefIdentView::Const {
                    module_name,
                    ident_name,
                } => {
                    format!("c {} {}", module_name.as_str(), ident_name.as_str())
                }
                RefIdentView::Fvar { module_name, id } => {
                    format!("f {} {}", module_name.as_str(), id.as_str())
                }
                _ => unreachable!(),
            };
            let info = RefInfo::cast_ref(&v);
            (
                k,
                info.definition_q().get().map(location),
                info.usages().iter().map(location).collect(),
            )
        })
        .collect();
    let s = |x: &str| x.to_owned();
    assert_eq!(
        refs,
        [
            (
                s("c Init.Prelude Nat"),
                None,
                vec![(vec![1, 8, 1, 11], s("")), (vec![2, 3, 2, 6], s("Lib.A.f"))]
            ),
            (
                s("c Lib.A Lib.A.f"),
                Some((vec![1, 4, 1, 5], s(""))),
                vec![(vec![3, 0, 3, 1], s("Lib.A.g"))]
            ),
            (
                s("f Lib.A _uniq.12"),
                Some((vec![3, 1, 3, 2], s(""))),
                vec![]
            ),
        ]
    );
    let decls: Vec<String> = entries(i.decls().as_obj())
        .into_iter()
        .map(|(k, _)| LString::cast_ref(&k).as_str().to_owned())
        .collect();
    assert_eq!(decls, ["Lib.A.f", "Lib.A.g"]);
}

/// spec 043 FR12: which identifiers become one, and which of a class, is as in Lean, for random lists of pairs: long chains, classes that join,
/// pairs that come again, and classes with several constants, where the order of Lean's hash set says which one, thousands of these in one list, too. (The proof,
/// proofs/CombinedIdents.lean, takes Lean's maps as given; this asks official Lean's.)
#[test]
fn identifiers_become_one_as_in_lean() {
    use lean_types::lean::data::lsp::internal::{RefIdent, RefIdentApi, RefIdentView};
    use slean_lean::server::server::references::classes::Classes;
    use std::io::Write as _;
    let Some(stock) = slean_test_env::stock_lean() else {
        return;
    };
    let mut random = slean_base::random::Random::new(20_261_226);
    let mut lists: Vec<Vec<String>> = Vec::new();
    for _ in 0..4_000 {
        let (pairs, names) = (1 + random.below(60_usize), 1 + random.below(40_usize));
        let constants = random.below(5_u64);
        let mut last = "v0".to_string();
        let list = (0..pairs).flat_map(|_| {
            let mut name = || {
                let kind = if random.chance(constants, 12) {
                    'c'
                } else {
                    'v'
                };
                format!("{kind}{}", random.below(names))
            };
            let (a, b) = (name(), name());
            // (a chain, as each step of a long proof makes one)
            let a = match a.len() % 2 == 0 {
                true => std::mem::replace(&mut last, b.clone()),
                false => a,
            };
            [a, b]
        });
        lists.push(list.collect());
    }
    // (and many small classes beside one another, of a variable and two constants each, their pairs in any order and either way round)
    for classes in [1, 2, 7, 40, 300, 20_000] {
        let pairs = (0..classes).flat_map(|k| {
            let constant = |i| format!("c{}", 2 * k + i);
            [0, 1].map(|i| [constant(i), format!("v{k}")])
        });
        let mut pairs: Vec<[String; 2]> = pairs.collect();
        random.shuffle(&mut pairs);
        for pair in pairs.iter_mut().filter(|_| random.chance(1, 4)) {
            pair.reverse();
        }
        lists.push(pairs.concat());
    }
    let dir = std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join("tests/unit");
    let mut lean = std::process::Command::new(stock.join("bin/lean"))
        .args(["--run", "server_references_classes.lean"])
        .current_dir(dir)
        .stdin(std::process::Stdio::piped())
        .stdout(std::process::Stdio::piped())
        .spawn()
        .expect("official Lean runs");
    let text: String = lists.iter().map(|l| l.join(" ") + "\n").collect();
    let mut to = lean.stdin.take().unwrap();
    let writes = slean_base::thread::spawn(move || to.write_all(text.as_bytes()).unwrap());
    let out = lean.wait_with_output().unwrap();
    writes.join().unwrap();
    assert!(out.status.success());
    let said = String::from_utf8(out.stdout).unwrap();
    let said: Vec<&str> = said.lines().collect();
    assert_eq!(said.len(), lists.len());
    let ident = |name: &String| {
        let (m, n) = (LString::new("M"), LString::new(name));
        match name.starts_with('c') {
            true => RefIdent::r#const(m, n),
            false => RefIdent::fvar(m, n),
        }
    };
    let (mut other, mut constants) = (0, 0);
    let began = std::time::Instant::now();
    for (list, said) in lists.iter().zip(said) {
        let mut classes = Classes::default();
        for pair in list.chunks(2) {
            let (a, b) = (
                classes.number(&ident(&pair[0])),
                classes.number(&ident(&pair[1])),
            );
            classes.join(a, b);
        }
        let all = classes.becomes();
        let becomes = |name: &String| {
            let id = classes.number(&ident(name));
            if all[id] == id {
                return "-".to_string();
            }
            match classes.ident(all[id]).view() {
                RefIdentView::Const { ident_name, .. } => ident_name.as_str().to_string(),
                RefIdentView::Fvar { id, .. } => id.as_str().to_string(),
                _ => unreachable!(),
            }
        };
        let ours: Vec<String> = list.iter().map(becomes).collect();
        assert_eq!(ours.join(" "), said, "{list:?}");
        other += ours.iter().filter(|b| *b != "-").count();
        let several = ours
            .iter()
            .zip(list)
            .filter(|(b, x)| b.starts_with('c') && x.starts_with('c'));
        constants += several.count();
    }
    assert!(
        other > 20_000 && constants > 2_000,
        "{other} become another one, {constants} of them constants"
    );
    // (4,000 classes took 27 s, each of them a pass over the entries of all)
    let took = began.elapsed().as_secs();
    assert!(took < 30, "{took} s");
}

/// spec 043 FR12, spec 010 FR84: identifiers are told apart by their bytes, as Lean compares strings, also where these are no UTF-8 and two read as
/// the same text. And what's said of a class says something else once another one joined it.
#[test]
fn identifiers_that_read_alike_stay_two() {
    use lean_types::lean::data::lsp::internal::{RefIdent, RefIdentApi};
    use slean_lean::server::server::references::classes::Classes;
    let fvar = |id: &[u8]| RefIdent::fvar(LString::new("M"), LString::from_bytes(id));
    let constant = |id: &str| RefIdent::r#const(LString::new("M"), LString::new(id));
    let (a, b) = (fvar(b"x\xff"), fvar(b"x\xfe"));
    assert_eq!(
        LString::from_bytes(b"x\xff").as_str(),
        LString::from_bytes(b"x\xfe").as_str()
    );
    let mut classes = Classes::default();
    let [a, b, c, d, v, w] = [a, b, constant("c"), constant("d"), fvar(b"v"), fvar(b"w")]
        .map(|ident| classes.number(&ident));
    assert_ne!(a, b);
    // `c` and `d` mean `v`: Lean's set of the class has them in one order, whatever is asked first.
    classes.join(c, v);
    classes.join(d, v);
    let all = [c, d, v].map(|x| classes.becomes()[x]);
    assert!(all == [c; 3] || all == [d; 3], "one of `c` and `d` stays");
    // Then `v` means `w`, and `w` the constant `e`, which all of them become.
    let e = classes.number(&constant("e"));
    classes.join(v, w);
    classes.join(w, e);
    assert_eq!([c, d, v, w, e].map(|x| classes.becomes()[x]), [e; 5]);
}

/// spec 043 FR12: a command below an edit counts its variables on from where the edited commands stop now. Those of the commands above are as
/// they were, and nobody knows what became of those of the edited commands. A number is one of any size (spec 002 FR35).
#[test]
fn variables_below_an_edit_have_other_numbers() {
    use lean_obj::Nat;
    use lean_types::init::meta_types::{NameGenerator, NameGeneratorApi as _};
    use lean_types::init::prelude::{Name, NameApi as _};
    use slean_lean::server::server::references::moved::Numbers;
    let generator = |prefix: &str, idx: &str| {
        let prefix = Name::str(Name::anonymous(), LString::new(prefix));
        NameGenerator::mk(prefix, Nat::from_decimal(idx.as_bytes()).unwrap())
    };
    let numbers = |of: [&str; 3]| {
        let of = of.map(|idx| generator("_uniq", idx));
        Numbers::new(of.each_ref()).unwrap()
    };
    let is = |numbers: &Numbers, id: &str, now: Option<&str>| {
        let said = numbers.now(&LString::new(id));
        assert_eq!(said.as_ref().map(LString::as_str), now, "{id}");
    };
    // The edited commands had the numbers 10 to 19, and have 10 to 24 now.
    let more = numbers(["10", "20", "25"]);
    for (id, now) in [
        ("_uniq.9", Some("_uniq.9")),
        ("_uniq.10", None),
        ("_uniq.19", None),
        ("_uniq.20", Some("_uniq.25")),
        ("_uniq.123", Some("_uniq.128")),
        // A theorem's proof that's elaborated beside the rest counts below a number of its command's.
        ("_uniq.20.3", Some("_uniq.25.3")),
        ("_uniq.19.20", None),
        ("_uniq.9.20", Some("_uniq.9.20")),
        // One that a program named itself.
        ("mine.20", Some("mine.20")),
        ("_uniq.x", Some("_uniq.x")),
        ("_uniq", Some("_uniq")),
        ("_uniqs.20", Some("_uniqs.20")),
        (
            "_uniq.18446744073709551616",
            Some("_uniq.18446744073709551621"),
        ),
    ] {
        is(&more, id, now);
    }
    let fewer = numbers(["10", "20", "10"]);
    is(&fewer, "_uniq.20", Some("_uniq.10"));
    is(&fewer, "_uniq.31.7", Some("_uniq.21.7"));
    // Commands that don't count alike.
    let [a, b] = ["_uniq", "mine"].map(|prefix| generator(prefix, "10"));
    assert!(Numbers::new([&a, &a, &b]).is_none() && Numbers::new([&a, &b, &a]).is_none());
    // One that a program among the edited ones has set back, then or now.
    let less = generator("_uniq", "9");
    assert!(Numbers::new([&a, &less, &a]).is_none() && Numbers::new([&a, &a, &less]).is_none());
}
