//! spec 002 FR19: performs a registration of the builtin registry (lean-obj's `builtin`, filled by
//! `#[builtin_term_elab]`, `#[builtin_tactic]`, `#[builtin_doc]` and the like) when a module's
//! `init!` step reaches it, in place of the original's `_regBuiltin…` init entry.

use lean_calls::lean::declaration_range::{BUILTIN_DECL_RANGES, add_builtin_declaration_ranges};
use lean_calls::lean::doc_string::extension::{BUILTIN_DOC_STRINGS, add_builtin_doc_string};
use lean_calls::lean::keyed_decls_attribute::add_builtin;
use lean_obj::builtin::{BuiltinData, BuiltinEntry, BuiltinPos, BuiltinTable};
use lean_obj::{LString, Nat, Obj, Value};
use lean_types::init::prelude::{Name, NameApi};
use lean_types::lean::data::declaration_range::{
    DeclarationRange, DeclarationRangeApi, DeclarationRanges, DeclarationRangesApi,
};
use lean_types::lean::data::position::{Position, PositionApi};
use lean_types::lean::keyed_decls_attribute::KeyedDeclsAttribute;

/// The `Name` of a printed name (a component of digits only is a number, as Lean prints one).
fn name(s: &str) -> Name {
    let mut n = Name::anonymous();
    for p in s.split('.') {
        n = match p.parse::<u64>() {
            Ok(k) if !p.is_empty() => Name::num(n, Nat::from_u64(k)),
            _ => Name::str(n, LString::new(p)),
        };
    }
    n
}

/// The attribute's `KeyedDeclsAttribute`.
fn table(t: BuiltinTable) -> &'static KeyedDeclsAttribute<Obj> {
    match t {
        BuiltinTable::TermElab => {
            lean_calls::lean::elab::term::term_elab_m::TERM_ELAB_ATTRIBUTE.get()
        }
        BuiltinTable::Tactic => lean_calls::lean::elab::tactic::basic::TACTIC_ELAB_ATTRIBUTE.get(),
        BuiltinTable::CommandElab => lean_calls::lean::elab::command::COMMAND_ELAB_ATTRIBUTE.get(),
    }
}

/// `{ pos, charUtf16, endPos, endCharUtf16 }` of a range's start and end.
fn range((start, end): (BuiltinPos, BuiltinPos)) -> DeclarationRange {
    let pos = |p: BuiltinPos| Position::mk(Nat::from_u64(p.0), Nat::from_u64(p.1));
    DeclarationRange::mk(
        pos(start),
        Nat::from_u64(start.2),
        pos(end),
        Nat::from_u64(end.2),
    )
}

/// The value with its object graph multi-threaded (`lean_obj::Shared`): what a registration stores
/// in a builtin table is read from every thread, as the originals' closed terms (persistent
/// objects) are.
fn shared<T: Value>(v: T) -> T {
    lean_obj::Shared::new(v).into_inner()
}

/// What the original registered at `decl` in the builtin `IO.Ref (NameMap _)` global `map`.
fn registered(map: &Obj, decl: &Name) -> Option<Obj> {
    let m = lean_obj::monad::LeanRef::<Obj>::new(map.clone())
        .expect("a builtin IO.Ref")
        .get();
    let cmp =
        |a: &Obj, b: &Obj| lean_containers::name::quick_cmp(Name::cast_ref(a), Name::cast_ref(b));
    lean_containers::tree_map::raw::get_entry(&cmp, &m, decl.as_obj()).map(|(_, v)| v.clone())
}

/// Performs the entry's registration (`Err`: the `IO.Error`). In check mode
/// (`SLEAN_BUILTIN_CHECK`) a doc string or declaration ranges must equal what the original, run
/// first, registered.
pub fn run(e: &BuiltinEntry) -> Result<(), Obj> {
    let decl = shared(name(e.decl));
    let checking = lean_obj::builtin::checking();
    let r = match &e.data {
        BuiltinData::Keyed {
            table: t,
            key,
            boxed,
            arity,
        } => {
            let value = shared(lean_obj::builtin::decl_closure(boxed, *arity));
            add_builtin(table(*t), shared(name(key)), decl, value.into_obj())
        }
        BuiltinData::DocString { doc } => {
            let doc = shared(LString::new(doc));
            if checking {
                let original = registered(BUILTIN_DOC_STRINGS.get(), &decl);
                let ours = doc.clone().into_obj();
                lean_obj::builtin::check(e.module, e.decl, "doc string", original.as_ref(), &ours);
            }
            add_builtin_doc_string(decl, doc)
        }
        BuiltinData::DeclRange {
            range: r,
            selection: s,
        } => {
            let ranges = shared(DeclarationRanges::mk(range(*r), range(*s)));
            if checking {
                let original = registered(BUILTIN_DECL_RANGES.get(), &decl);
                let ours = ranges.clone().into_obj();
                let what = "declaration ranges";
                lean_obj::builtin::check(e.module, e.decl, what, original.as_ref(), &ours);
            }
            add_builtin_declaration_ranges(decl, ranges)
        }
    };
    r.map(|_| ()).map_err(|e| e.into_obj())
}
