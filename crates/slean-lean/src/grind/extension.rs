//! Port of Lean v4.36.0's `src/Lean/Meta/Tactic/Grind/Extension.lean`, its state updates:
//! `CasesTypes.insert`, `SymbolPriorities.insert`, `ExtensionState.addEntry` (run for every
//! `[grind]` entry when an environment extension is imported or extended) and
//! `throwNotMarkedWithGrindAttribute`, and `mkExtension` (the extension's registration).
//!
//! Safe code over lean-types views and lean-containers; entries from export!.

use crate::grind::handles::Res;
use crate::m;
use lean_containers::phash_map::PersistentHashMapExt;
use lean_containers::phash_set::PersistentHashSetExt;
use lean_obj::{Nat, Obj, Value};
use lean_types::Boxed;
use lean_types::init::prelude::Name;
use lean_types::lean::data::persistent_hash_map::PersistentHashMap;
use lean_types::lean::data::persistent_hash_set::PersistentHashSet;
use lean_types::lean::meta::tactic::grind::extension::{
    CasesTypes, CasesTypesApi, Entry, EntryView, ExtensionState, ExtensionStateApi,
    SymbolPriorities, SymbolPrioritiesApi,
};
use lean_types::lean::meta::tactic::grind::theorems::Theorems;
use lean_types::monad::CoreM;
use lean_types::prelude::*;

/// `CasesTypes.insert s declName eager`.
pub fn cases_types_insert(s: CasesTypes, decl_name: Name, eager: bool) -> CasesTypes {
    let map = PersistentHashMap::<Name, Boxed<bool>>::from_obj(s.cases_map().clone());
    CasesTypes::mk(map.insert(decl_name, Boxed::new(eager)).into_obj())
}

/// `SymbolPriorities.insert s declName prio`.
pub fn symbol_priorities_insert(
    s: SymbolPriorities,
    decl_name: Name,
    prio: Nat,
) -> SymbolPriorities {
    let map = PersistentHashMap::<Name, Nat>::from_obj(s.map().clone());
    SymbolPriorities::mk(map.insert(decl_name, prio).into_obj())
}

fn name_set_insert(s: &Obj, n: &Name) -> Obj {
    PersistentHashSet::<Name>::from_obj(s.clone())
        .insert(n.clone())
        .into_obj()
}

/// `ExtensionState.addEntry s e`.
pub fn extension_state_add_entry(s: ExtensionState, e: Entry) -> ExtensionState {
    match e.view() {
        EntryView::Cases { decl_name, eager } => {
            let ct = s.cases_types().clone();
            s.with_cases_types(cases_types_insert(ct, decl_name.clone(), eager))
        }
        EntryView::Ext { decl_name } => {
            let set = name_set_insert(s.ext_thms(), decl_name);
            s.with_ext_thms(set)
        }
        EntryView::FunCC { decl_name } => {
            // `funCC` is a `NameSet` (`Std.TreeSet Name Name.quickCmp`).
            use lean_containers::TreeSetExt;
            let set = s
                .fun_cc()
                .clone()
                .insert(lean_containers::name::quick_cmp, decl_name.clone());
            s.with_fun_cc(set)
        }
        EntryView::Ematch { thm } => {
            let inst =
                crate::lean_globals::lean::meta::tactic::grind::extension::INST_THEOREM_LIKE_E_MATCH_THEOREM
                    .get()
                    .clone();
            let thms = Theorems::<Obj>::from_obj(s.ematch().as_obj().clone());
            let thms = crate::grind::theorems::insert(
                Value::from_obj(inst.into_obj()),
                thms,
                thm.clone().into_obj(),
            );
            s.with_ematch(Value::from_obj(thms.into_obj()))
        }
        EntryView::Inj { thm } => {
            let inst = crate::lean_globals::lean::meta::tactic::grind::extension::INST_THEOREM_LIKE_INJECTIVE_THEOREM.get().clone();
            let thms = Theorems::<Obj>::from_obj(s.inj().as_obj().clone());
            let thms = crate::grind::theorems::insert(
                Value::from_obj(inst.into_obj()),
                thms,
                thm.clone().into_obj(),
            );
            s.with_inj(Value::from_obj(thms.into_obj()))
        }
    }
}

/// `throwNotMarkedWithGrindAttribute declName`.
pub fn throw_not_marked_with_grind_attribute(m: &mut CoreM<'_>, decl_name: Name) -> Res<Obj> {
    let msg = m!(
        "`",
        crate::data::vocab::message_format::of_const_name_port(decl_name, false),
        "` is not marked with the `[grind]` attribute"
    );
    use crate::core::rt::core_m::CoreOps;
    use crate::core::rt::trace::TraceM;
    let r = m.ref_();
    let msg = m.add_message_context(msg)?;
    Err(lean_types::lean::exception::Exception::error(r, msg))
}

slean_version::if_ge_4_37! {
    mod v437_paps {
        lean_obj::import! {
            /// `addImportedGlobals mkInitial ofOLeanEntry addImportedEntry` over its three erased types.
            pub pap fn add_imported_globals(
                sigma: lean_obj::Obj,
                alpha: lean_obj::Obj,
                beta: lean_obj::Obj,
                mk_initial: lean_obj::Obj,
                of_o_lean_entry: lean_obj::Obj,
                add_imported_entry: lean_obj::Obj,
            ) -> lean_obj::closure::Closure = "l_Lean_ScopedEnvExtension_addImportedGlobals___boxed" / 9;
            /// v4.37's compiled `mkExtension._lam_3`: `pure initial`.
            pub pap fn pure_initial(initial: lean_obj::Obj) -> lean_obj::closure::Closure = "l_Lean_Meta_Grind_mkExtension___lam__3___boxed" / 2;
            /// v4.37's compiled `mkExtension._lam_2`: `fun _ a => pure a`.
            pub pap fn of_o_lean_entry() -> lean_obj::closure::Closure = "l_Lean_Meta_Grind_mkExtension___lam__2___boxed" / 4;
        }
    }
}

lean_obj::import! {
    /// `ExtensionState.addEntry` as a closure (the entry is Rust's).
    pap fn add_entry_closure() -> lean_obj::closure::Closure = "l_Lean_Meta_Grind_ExtensionState_addEntry" / 2;
    /// `mkExtension`'s `exportEntry?` (`_lam_0`).
    pap fn export_entry_closure() -> lean_obj::closure::Closure = "l_Lean_Meta_Grind_mkExtension___lam__0___boxed" / 2;
    /// `mkExtension`'s `finalizeImport` (`_lam_1`, `id`).
    pap fn finalize_import_closure() -> lean_obj::closure::Closure = "l_Lean_Meta_Grind_mkExtension___lam__1___boxed" / 1;
}

/// `({} : ExtensionState)`: every table empty.
fn empty_extension_state() -> ExtensionState {
    use lean_containers::TreeSetExt as _;
    use lean_types::lean::meta::tactic::grind::theorems::TheoremsApi as _;
    let phm = || PersistentHashMap::<Name, Obj>::empty().into_obj();
    let theorems = || Theorems::<Obj>::mk(phm(), phm(), phm(), phm());
    ExtensionState::mk(
        CasesTypes::from_obj(phm()),
        phm(),
        lean_types::lean_std::data::tree_set::basic::TreeSet::empty(),
        Theorems::from_obj(theorems().into_obj()),
        Theorems::from_obj(theorems().into_obj()),
    )
}

/// `mkExtension`'s `exportEntry?` (`_lam_0`): an annotation on a private declaration only in the
/// private part of the `.olean`, others uniformly.
pub fn mk_extension_lam_0(_env: &Obj, e: Obj) -> Obj {
    use lean_types::lean::environment::{OLeanEntries, OLeanEntriesApi as _};
    use lean_types::lean::meta::tactic::grind::extension::{
        EMatchTheoremApi as _, InjectiveTheoremApi as _,
    };
    use lean_types::lean::meta::tactic::grind::theorems::OriginView;
    let entry = Entry::from_obj(e.clone());
    let origin_decl = |o: &lean_types::lean::meta::tactic::grind::theorems::Origin| match o.view() {
        OriginView::Decl { decl_name } => decl_name.clone(),
        _ => ::lean_obj::retype(slean_init::core_data::init::prelude::panic(
            &lean_types::init::prelude::Inhabited::mk(::lean_obj::retype(Name::anonymous())),
            lean_obj::LString::new(
                "PANIC at Lean.Meta.Grind.mkExtension Lean.Meta.Tactic.Grind.Extension:203:17: unreachable code has been reached",
            ),
        )),
    };
    let decl_name = match entry.view() {
        EntryView::Inj { thm } => origin_decl(thm.origin()),
        EntryView::Ematch { thm } => origin_decl(thm.origin()),
        EntryView::Ext { decl_name } | EntryView::FunCC { decl_name } => decl_name.clone(),
        EntryView::Cases { decl_name, .. } => decl_name.clone(),
        EntryView::_Phantom(..) => unreachable!(),
    };
    // `.uniform (some e)`: one `some e` at every level, as Lean builds it.
    let some_e = lean_types::Option::<Obj>::some(e);
    if crate::core::private_name::is_private_name(&decl_name) {
        OLeanEntries::mk(
            lean_types::Option::none(),
            lean_types::Option::none(),
            some_e,
        )
        .into_obj()
    } else {
        OLeanEntries::mk(some_e.clone(), some_e.clone(), some_e).into_obj()
    }
}

/// `mkExtension`'s `finalizeImport` (`_lam_1`): `id`.
pub fn mk_extension_lam_1(s: &Obj) -> Obj {
    s.clone()
}

/// `mkExtension name`: the `[grind]` extension registered as a simple scoped environment
/// extension over `ExtensionState.addEntry` from the empty state, annotations on private
/// declarations exported privately.
pub fn mk_extension(name: Name) -> Result<Obj, lean_types::init::system::io_error::Error> {
    // v4.37's descriptor has `importGlobals`, built as the compiled `mkExtension` builds its default
    // (`addImportedGlobals (pure initial) (fun _ a => pure a) addImportedEntry`): closures over
    // compiled code, which a compacted snapshot (`--incr-header-save`) can hold where a Rust
    // closure is an external object it refuses.
    let descr = slean_version::if_else_ge_4_37!({
        {
            use lean_types::lean::scoped_env_extension::{
                SimpleScopedEnvExtensionDescr, SimpleScopedEnvExtensionDescrApi as _,
            };
            let add = add_entry_closure().into_obj();
            let initial = empty_extension_state();
            let import_globals = v437_paps::add_imported_globals(
                Obj::boxed(0),
                Obj::boxed(0),
                Obj::boxed(0),
                v437_paps::pure_initial(initial.clone().into_obj()).into_obj(),
                v437_paps::of_o_lean_entry().into_obj(),
                add.clone(),
            )
            .into_obj();
            SimpleScopedEnvExtensionDescr::<Entry, ExtensionState>::mk(
                name,
                add.clone(),
                add,
                initial,
                finalize_import_closure().into_obj(),
                export_entry_closure().into_obj(),
                false,
                false,
                lean_types::Option::none(),
                import_globals,
            )
        }
    } else {
        lean_types::compat::simple_scoped_env_ext_descr_mk::<Entry, ExtensionState>(
            name,
            add_entry_closure().into_obj(),
            empty_extension_state(),
            finalize_import_closure().into_obj(),
            export_entry_closure().into_obj(),
            false,
            false,
            lean_types::Option::none(),
        )
    });
    crate::env::scoped_env_extension::register_simple_scoped_env_extension(
        ::lean_obj::Value::from_obj(::lean_obj::Value::into_obj(descr)),
    )
}
