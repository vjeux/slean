//! An export file's constants as Lean's objects: `LeanExport.parseStream`'s `ExportedEnv` (the
//! constants by name, and their order), what `lake check` and `lake comparator` judge
//! (slean-lake's `Lake.CLI.Check`). The file is read by slean-olean's parallel reader, the one
//! `leanchecker --from-export` checks with (spec 014 FR16), and its declarations' constants are
//! encoded as the kernel encodes the constants it generates ([`crate::nbe_bridge`]).

use crate::nbe_bridge::Enc;
use lean_obj::LArray;
use lean_types::init::prelude::Name;
use lean_types::lean::declaration::ConstantInfo as LInfo;
use lean_types::lean_export::parse::ExportedEnv;
use lean_types::lean_std::data::hash_map::basic::HashMap;
use lean_types::prelude::*;
use slean_base::hash::table::FxHashMap;
use slean_kernel::walk::Walk;
use slean_olean::ndjson::{Export, ExportFile, ReadOptions};
use slean_rt::containers::HashMapExt;
use slean_term::decl::ConstantInfo;
use slean_term::{ExprView, NameId, Terms as _};

/// The export `file`, with its binders' names: Lean's objects have them.
fn whole(file: &ExportFile) -> Result<Export, String> {
    let opts = ReadOptions {
        defer_index: false,
        skip_binder_names: false,
    };
    file.read(slean_base::concurrency::budget(), opts)
        .map_err(|e| e.to_string())
}

fn unfit() -> String {
    "a term Lean's objects do not hold (a projection index past 2^32)".into()
}

/// What a declaration of an export rests on, as Lean's objects ([`up_to`]).
pub struct UpTo {
    /// The constants of each earlier declaration that it reaches, in the file's order, and of those that the kernel
    /// knows by their names.
    pub earlier: Vec<Vec<LInfo>>,
    /// Its own.
    pub own: Vec<LInfo>,
}

/// The declaration `last` of the export `file`, and what it rests on: enough to check it again, and to print its terms.
pub fn up_to(file: &ExportFile, last: usize) -> Result<UpTo, String> {
    let export = whole(file)?;
    let Some((own, before)) = export.decls.get(..=last).and_then(|d| d.split_last()) else {
        return Err(format!("no declaration #{last} any more"));
    };
    let mut terms = slean_term::Local::new(&export.store);
    let known = slean_kernel::names::Names::new(&mut terms).all();
    let mut enc = Enc::new(&terms);
    let own = own.constants();
    let mut at: FxHashMap<NameId, usize> = FxHashMap::default();
    for (k, d) in before.iter().enumerate() {
        at.extend(d.constants().iter().map(|c| (c.name(), k)));
    }
    let mut reached = vec![None; before.len()];
    let mut names = known;
    names.extend(own.iter().flat_map(|c| c.names().copied()));
    let exprs: Vec<_> = own.iter().flat_map(|c| c.exprs()).collect();
    let mut walk: Walk = Walk::over(&exprs);
    loop {
        while let Some(n) = names.pop() {
            let found = at
                .get(&n)
                .and_then(|&k| Some((reached.get_mut(k)?, before.get(k)?)));
            if let Some((r @ None, d)) = found {
                let constants = r.insert(d.constants());
                for c in constants {
                    names.extend(c.names());
                    c.exprs().for_each(|e| walk.also(e));
                }
            }
        }
        let Some(e) = walk.next(&terms, |_, _| true) else {
            break;
        };
        match terms.expr_view(e) {
            ExprView::Const(n, _) | ExprView::Proj(n, _, _) => names.push(n),
            _ => {}
        }
    }
    let mut objects = |cs: Vec<ConstantInfo>| -> Result<Vec<LInfo>, String> {
        let each = cs.iter().map(|c| enc.constant(c).ok_or_else(unfit));
        each.collect()
    };
    let own = objects(own)?;
    let earlier = reached.into_iter().flatten().map(objects);
    Ok(UpTo {
        earlier: earlier.collect::<Result<_, _>>()?,
        own,
    })
}

/// The constants of the export `file`, by name and in the order the file declares them (an
/// inductive block's types, then its constructors, then its recursors), or why it is no export:
/// a line the reader refuses, a constant declared twice (`Duplicate declaration: <name>`, as
/// `parseStream` says, with `Name.toString` for `name_str`), or a term Lean's objects do not hold.
pub fn read(file: &ExportFile, name_str: impl Fn(&Name) -> String) -> Result<ExportedEnv, String> {
    let export = whole(file)?;
    let terms = slean_term::Local::new(&export.store);
    let mut enc = Enc::new(&terms);
    let mut map: HashMap<Name, LInfo> = HashMap::empty();
    let mut order: Vec<Name> = Vec::with_capacity(export.decls.len());
    let mut add = |c: ConstantInfo| -> Result<(), String> {
        let info = enc.constant(&c).ok_or_else(unfit)?;
        let name = enc.name(c.cval().name);
        if map.contains(&name) {
            return Err(format!("Duplicate declaration: {}", name_str(&name)));
        }
        map = std::mem::replace(&mut map, HashMap::empty()).insert(name.clone(), info);
        order.push(name);
        Ok(())
    };
    for d in export.decls {
        d.into_constants().into_iter().try_for_each(&mut add)?;
    }
    Ok(ExportedEnv::mk(map, LArray::from_vec(order)))
}

#[cfg(test)]
mod tests {
    use super::*;
    use lean_obj::LString;
    use lean_types::lean::declaration::ConstantInfoView;
    use lean_types::lean::expr::ExprView;
    use lean_types::lean::level::LevelView;

    /// Axioms `T : Prop` and `t : T` and a theorem `th : T := t`, with `extra` lines after them.
    fn export(name: &str, extra: &str) -> std::path::PathBuf {
        let path = std::env::temp_dir().join(format!(
            "slean-exported-env-{name}-{}.ndjson",
            std::process::id()
        ));
        let text = format!(
            r#"{{"meta":{{}}}}
{{"in":1,"str":{{"pre":0,"str":"T"}}}}
{{"in":2,"str":{{"pre":0,"str":"t"}}}}
{{"in":3,"str":{{"pre":0,"str":"th"}}}}
{{"ie":0,"sort":0}}
{{"const":{{"name":1,"us":[]}},"ie":1}}
{{"const":{{"name":2,"us":[]}},"ie":2}}
{{"axiom":{{"isUnsafe":false,"levelParams":[],"name":1,"type":0}}}}
{{"axiom":{{"isUnsafe":false,"levelParams":[],"name":2,"type":1}}}}
{{"thm":{{"all":[3],"levelParams":[],"name":3,"type":1,"value":2}}}}
{extra}"#
        );
        std::fs::write(&path, text).expect("write the export");
        path
    }

    fn name(s: &str) -> Name {
        Name::str(Name::anonymous(), LString::new(s))
    }

    /// spec 014 FR16: `lake check` and `lake comparator` read an export with the parallel reader
    /// `leanchecker --from-export` checks with, into Lean's objects: every constant by its name,
    /// in the file's order, a theorem's value the term the file wrote; a constant declared twice
    /// is refused with `LeanExport.parseStream`'s message.
    #[test]
    fn an_exports_constants_are_lean_objects_in_the_files_order() {
        let path = export("ok", "");
        let env = read(
            &ExportFile::open(&path).expect("the file"),
            crate::name::name_to_string,
        );
        let _ = std::fs::remove_file(&path);
        let env = env.expect("an export");
        let order: Vec<Name> = env.const_order().iter().cloned().collect();
        assert!(order == vec![name("T"), name("t"), name("th")]);
        let th = env.const_map().get(&name("th")).expect("th is declared");
        let ConstantInfoView::ThmInfo { val } = th.view() else {
            panic!("th is a theorem");
        };
        let ExprView::Const { decl_name, .. } = val.value().view() else {
            panic!("th's value is a constant");
        };
        assert!(*decl_name == name("t"));
        // Metadata, whatever its map in the file: an empty map, as `parseStream` makes it.
        let noted = export(
            "metadata",
            r#"{"in":4,"str":{"pre":0,"str":"u"}}
{"ie":3,"mdata":{"data":{"k":{"bool":true}},"expr":1}}
{"axiom":{"isUnsafe":false,"levelParams":[],"name":4,"type":3}}
"#,
        );
        let env = read(
            &ExportFile::open(&noted).expect("the file"),
            crate::name::name_to_string,
        );
        let _ = std::fs::remove_file(&noted);
        let env = env.expect("an export");
        let u = env.const_map().get(&name("u")).expect("u is declared");
        let ConstantInfoView::AxiomInfo { val } = u.view() else {
            panic!("u is an axiom");
        };
        let ExprView::Mdata { data_0, expr } = val.to_constant_val().r#type().view() else {
            panic!("u's type has metadata");
        };
        assert!(data_0.entries().is_nil());
        assert!(
            matches!(expr.view(), ExprView::Const { decl_name, .. } if *decl_name == name("T"))
        );
        let dup = export(
            "dup",
            "{\"axiom\":{\"isUnsafe\":false,\"levelParams\":[],\"name\":2,\"type\":1}}\n",
        );
        let r = read(
            &ExportFile::open(&dup).expect("the file"),
            crate::name::name_to_string,
        );
        let _ = std::fs::remove_file(&dup);
        assert_eq!(r.err().as_deref(), Some("Duplicate declaration: t"));
    }

    /// spec 014 FR20: an export's names are the file's own. A store that the kernel's bridge fills marks a root
    /// string that begins with a NUL with one more, and an export's store marks none. Read as marked, an axiom
    /// called `propext` with a NUL in front was `propext` itself, so `lake check` permitted it, whatever it says.
    #[test]
    fn a_nul_in_front_of_an_exports_name_is_the_names_own() {
        let path = export(
            "nul",
            r#"{"in":4,"str":{"pre":0,"str":"\u0000propext"}}
{"in":5,"str":{"pre":0,"str":"propext"}}
{"in":6,"str":{"pre":0,"str":"\u0000"}}
{"in":7,"str":{"pre":4,"str":"\u0000x"}}
{"axiom":{"isUnsafe":false,"levelParams":[],"name":4,"type":1}}
{"axiom":{"isUnsafe":false,"levelParams":[],"name":5,"type":1}}
{"axiom":{"isUnsafe":false,"levelParams":[],"name":6,"type":1}}
{"axiom":{"isUnsafe":false,"levelParams":[],"name":7,"type":1}}
"#,
        );
        let env = read(
            &ExportFile::open(&path).expect("the file"),
            crate::name::name_to_string,
        );
        let _ = std::fs::remove_file(&path);
        let env = env.expect("an export");
        let order: Vec<Name> = env.const_order().iter().skip(3).cloned().collect();
        let made_up = name("\0propext");
        let below = Name::str(made_up.clone(), LString::new("\0x"));
        assert!(order == vec![made_up, name("propext"), name("\0"), below]);
    }

    /// spec 014 FR20: nor does a name that is no axiom's lose its NUL: a theorem's, a universe parameter's where it
    /// is declared and where it is used, a binder's.
    #[test]
    fn no_name_of_an_export_loses_its_nul() {
        let path = export(
            "nuls",
            r#"{"in":4,"str":{"pre":0,"str":"\u0000th"}}
{"in":5,"str":{"pre":0,"str":"\u0000u"}}
{"in":6,"str":{"pre":0,"str":"\u0000x"}}
{"in":7,"str":{"pre":0,"str":"f"}}
{"il":1,"param":5}
{"ie":3,"sort":1}
{"forallE":{"binderInfo":"default","body":3,"name":6,"type":3},"ie":4}
{"thm":{"all":[4],"levelParams":[],"name":4,"type":1,"value":2}}
{"axiom":{"isUnsafe":false,"levelParams":[5],"name":7,"type":4}}
"#,
        );
        let env = read(
            &ExportFile::open(&path).expect("the file"),
            crate::name::name_to_string,
        );
        let _ = std::fs::remove_file(&path);
        let env = env.expect("an export");
        let order: Vec<Name> = env.const_order().iter().skip(2).cloned().collect();
        assert!(order == vec![name("th"), name("\0th"), name("f")]);
        let f = env.const_map().get(&name("f")).expect("f is declared");
        let ConstantInfoView::AxiomInfo { val } = f.view() else {
            panic!("f is an axiom");
        };
        let f = val.to_constant_val();
        let params: Vec<Name> = f.level_params().iter().cloned().collect();
        assert!(params == vec![name("\0u")]);
        let ExprView::ForallE {
            binder_name,
            binder_type,
            ..
        } = f.r#type().view()
        else {
            panic!("f's type is a function type");
        };
        assert!(*binder_name == name("\0x"));
        let ExprView::Sort { u } = binder_type.view() else {
            panic!("its argument is a type");
        };
        let LevelView::Param { a0: p } = u.view() else {
            panic!("of the declared universe");
        };
        assert!(*p == name("\0u"));
    }
}
