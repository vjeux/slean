//! Port of Lean v4.36.0's `src/Lean/Meta/Tactic/Grind/Extension.lean`, its state updates:
//! `CasesTypes.insert`, `SymbolPriorities.insert`, `ExtensionState.addEntry` (run for every
//! `[grind]` entry when an environment extension is imported or extended) and
//! `throwNotMarkedWithGrindAttribute`. `mkExtension` (the extension's registration) stays Lean's.
//!
//! Safe code over lean-types views and lean-containers; entries from export!.

use crate::handles::Res;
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
use slean_core::m;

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
                lean_calls::lean::meta::tactic::grind::extension::INST_THEOREM_LIKE_E_MATCH_THEOREM
                    .get()
                    .clone();
            let thms = Theorems::<Obj>::from_obj(s.ematch().as_obj().clone());
            let thms = crate::theorems::insert(
                Value::from_obj(inst.into_obj()),
                thms,
                thm.clone().into_obj(),
            );
            s.with_ematch(Value::from_obj(thms.into_obj()))
        }
        EntryView::Inj { thm } => {
            let inst = lean_calls::lean::meta::tactic::grind::extension::INST_THEOREM_LIKE_INJECTIVE_THEOREM.get().clone();
            let thms = Theorems::<Obj>::from_obj(s.inj().as_obj().clone());
            let thms = crate::theorems::insert(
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
        lean_calls::lean::message::of_const_name(decl_name, false),
        "` is not marked with the `[grind]` attribute"
    );
    use slean_core::rt::core_m::CoreOps;
    use slean_core::rt::trace::TraceM;
    let r = m.ref_();
    let msg = m.add_message_context(msg)?;
    Err(lean_types::lean::exception::Exception::error(r, msg))
}
