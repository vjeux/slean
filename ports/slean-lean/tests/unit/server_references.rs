//! Unit tests of `slean_lean::server::server::references`.

use lean_obj::{LString, Obj, Value};
use lean_types::init::system::file_path::{FilePath, FilePathApi};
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
