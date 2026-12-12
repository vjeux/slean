//! Startup code of the server and widget modules (spec 002 FR24): `builtin_initialize`/`initialize`
//! blocks the oracle's all-Rust finish line lists as init steps. Ported by compiler-ir (the
//! coordinator's reassignment of runtime's remaining init steps, Dec 11).

use lean_obj::Obj;
use lean_types::init::system::io_error::Error as IoError;

/// `src/Lean/Server/Rpc/Deriving.lean`'s `initialize registerDerivingHandler ``RpcEncodable
/// deriveInstance; registerTraceClass `Elab.Deriving.RpcEncodable`: its `initFn` (the handler the
/// pap of the ported `deriveInstance`'s boxed entry, `ref` the initFn's own name), FR25/FR26.
pub fn init_fn_rpc_encodable_deriving() -> Result<Obj, IoError> {
    use lean_obj::Value as _;
    let s = |p: &[&str]| lean_obj::Shared::new(slean_core::rt::names::name(p)).into_inner();
    lean_calls::lean::elab::deriving::basic::register_deriving_handler(
        s(&["Lean", "Server", "RpcEncodable"]),
        lean_obj::Shared::new(rpc_encodable_derive_instance().into_obj()).into_inner(),
    )?;
    slean_core::rt::trace::register_trace_classes(
        &[("Elab.Deriving.RpcEncodable", false)],
        slean_core::rt::names::hygienic_private_name(
            &["Lean", "Server", "Rpc", "Deriving"],
            &["Lean", "Server", "RpcEncodable", "initFn"],
            198155338,
            2,
        ),
    )
}

lean_obj::import! {
    pap fn rpc_encodable_derive_instance() -> lean_obj::closure::Closure = "l___private_Lean_Server_Rpc_Deriving_0__Lean_Server_RpcEncodable_deriveInstance___boxed" / 4;
}

type Hash = lean_types::Boxed<u64>;

fn cmp_hash(a: &Hash, b: &Hash) -> std::cmp::Ordering {
    use lean_types::BoxedApi as _;
    a.get().cmp(&b.get())
}

/// `src/Lean/Widget/UserWidget.lean`'s `private builtin_initialize moduleRegistry : ModuleRegistry ←
/// registerSimplePersistentEnvExtension { addImportedFn := fun xss => xss.foldl (Array.foldl (fun s
/// n => s.insert n.1 n.2)) ∅, addEntryFn := fun s n => s.insert n.1 n.2, toArrayFn := fun es =>
/// es.toArray }`: its `initFn`, the callbacks the paps of the exported lambdas (FR26).
pub fn init_fn_module_registry() -> Result<Obj, IoError> {
    use lean_obj::Value as _;
    use lean_types::OptionApi as _;
    use lean_types::lean::env_extension::{
        SimplePersistentEnvExtensionDescr, SimplePersistentEnvExtensionDescrApi as _,
    };
    use lean_types::lean::environment::{AsyncMode, AsyncModeApi as _};
    let shared = |o: Obj| lean_obj::Shared::new(o).into_inner();
    let descr = SimplePersistentEnvExtensionDescr::<Obj, Obj>::mk(
        lean_obj::Shared::new(slean_data::data::options::private_name(
            "Lean.Widget.UserWidget",
            "Lean.Widget.moduleRegistry",
        ))
        .into_inner(),
        shared(module_registry_add_entry().into_obj()),
        shared(module_registry_add_imported(lean_obj::Nat::from_u64(0).into_obj()).into_obj()),
        shared(module_registry_to_array().into_obj()),
        lean_types::Option::none(),
        AsyncMode::main_only(),
        lean_types::Option::none(),
        false,
    );
    let inhabited = lean_types::init::prelude::Inhabited::<Obj>::from_obj(Obj::boxed(1));
    lean_calls::lean::env_extension::register_simple_persistent_env_extension(
        &inhabited,
        lean_obj::Shared::new(descr).into_inner(),
    )
    .map(lean_obj::Value::into_obj)
}

/// `moduleRegistry`'s `addEntryFn := fun s n => s.insert n.1 n.2` (`initFn._lam_0`).
pub fn module_registry_lam_0(s: Obj, n: Obj) -> Obj {
    use lean_containers::TreeMapExt as _;
    use lean_types::ProdApi as _;
    let n = lean_types::Prod::<Hash, Obj>::from_obj(n);
    lean_types::lean_std::data::tree_map::basic::TreeMap::<Hash, Obj>::from_obj(s)
        .insert(cmp_hash, n.fst().clone(), n.snd().clone())
        .into_obj()
}

/// `moduleRegistry`'s `toArrayFn := fun es => es.toArray` (`initFn._lam_1`).
pub fn module_registry_lam_1(es: Obj) -> Obj {
    use lean_obj::Value as _;
    use lean_types::containers::ListApi as _;
    lean_obj::LArray::from_iter(lean_types::List::<Obj>::from_obj(es).iter().cloned()).into_obj()
}

/// `moduleRegistry`'s `addImportedFn` (`initFn._lam_2`, the fold's start index the closed term's
/// fixed `0`): every imported entry inserted into `∅`.
pub fn module_registry_lam_2(start: &Obj, xss: &Obj) -> Obj {
    use lean_containers::TreeMapExt as _;
    use lean_obj::Value as _;
    use lean_types::ProdApi as _;
    let start = lean_obj::Nat::cast_ref(start).to_u64().unwrap_or(u64::MAX) as usize;
    let mut s =
        lean_types::lean_std::data::tree_map::basic::TreeMap::<Hash, Obj>::from_obj(Obj::boxed(1));
    for xs in lean_obj::LArray::<lean_obj::LArray<Obj>>::cast_ref(xss)
        .iter()
        .skip(start)
    {
        for n in xs.iter() {
            let n = lean_types::Prod::<Hash, Obj>::cast_ref(n);
            s = s.insert(cmp_hash, n.fst().clone(), n.snd().clone());
        }
    }
    s.into_obj()
}

/// `src/Lean/Widget/UserWidget.lean`'s `private builtin_initialize panelWidgetsExt :
/// PanelWidgetsExt ← registerSimpleScopedEnvExtension { addEntry := fun s (h, n) => s.insert h
/// (.global n :: s.getD h []), initial := .empty }`: its `initFn`.
pub fn init_fn_panel_widgets_ext() -> Result<Obj, IoError> {
    use lean_obj::Value as _;
    use lean_types::OptionApi as _;
    use lean_types::lean::scoped_env_extension::{
        SimpleScopedEnvExtensionDescr, SimpleScopedEnvExtensionDescrApi as _,
    };
    let descr = SimpleScopedEnvExtensionDescr::<Obj, Obj>::mk(
        slean_data::data::options::private_name(
            "Lean.Widget.UserWidget",
            "Lean.Widget.panelWidgetsExt",
        ),
        panel_widgets_add_entry().into_obj(),
        Obj::boxed(1),
        panel_widgets_finalize_import().into_obj(),
        panel_widgets_export_entry().into_obj(),
        false,
        false,
        lean_types::Option::none(),
    );
    lean_calls::lean::scoped_env_extension::register_simple_scoped_env_extension(
        lean_obj::Shared::new(descr).into_inner(),
    )
}

/// `panelWidgetsExt`'s `addEntry := fun s (h, n) => s.insert h (.global n :: s.getD h [])`
/// (`initFn._lam_0`).
pub fn panel_widgets_ext_lam_0(s: Obj, e: Obj) -> Obj {
    use lean_containers::TreeMapExt as _;
    use lean_types::ProdApi as _;
    use lean_types::containers::ListApi as _;
    use lean_types::lean::widget::user_widget::{
        PanelWidgetsExtEntry, PanelWidgetsExtEntryApi as _,
    };
    let e = lean_types::Prod::<Hash, lean_types::init::prelude::Name>::from_obj(e);
    let s = lean_types::lean_std::data::tree_map::basic::TreeMap::<
        Hash,
        lean_types::List<PanelWidgetsExtEntry>,
    >::from_obj(s);
    let old = s
        .get(cmp_hash, e.fst())
        .cloned()
        .unwrap_or_else(lean_types::List::nil);
    let l = lean_types::List::cons(PanelWidgetsExtEntry::global(e.snd().clone()), old);
    s.insert(cmp_hash, e.fst().clone(), l).into_obj()
}

/// `panelWidgetsExt`'s `exportEntry?`, the default (`initFn._lam_1`): the entry at every `.olean`
/// level.
pub fn panel_widgets_ext_lam_1(_s: &Obj, e: Obj) -> Obj {
    use lean_types::OptionApi as _;
    use lean_types::lean::environment::{OLeanEntries, OLeanEntriesApi as _};
    let s = lean_types::Option::<Obj>::some(e);
    OLeanEntries::<lean_types::Option<Obj>>::mk(s.clone(), s.clone(), s).into_obj()
}

/// `panelWidgetsExt`'s `finalizeImport := id` (`initFn._lam_2`).
pub fn panel_widgets_ext_lam_2(s: &Obj) -> Obj {
    s.clone()
}

lean_obj::import! {
    pap fn module_registry_add_entry() -> lean_obj::closure::Closure = "l___private_Lean_Widget_UserWidget_0__Lean_Widget_initFn___lam__0_00___x40_Lean_Widget_UserWidget_925824488____hygCtx___hyg_2_" / 2;
    pap fn module_registry_to_array() -> lean_obj::closure::Closure = "l___private_Lean_Widget_UserWidget_0__Lean_Widget_initFn___lam__1_00___x40_Lean_Widget_UserWidget_925824488____hygCtx___hyg_2_" / 1;
    pap fn module_registry_add_imported(start: Obj) -> lean_obj::closure::Closure = "l___private_Lean_Widget_UserWidget_0__Lean_Widget_initFn___lam__2_00___x40_Lean_Widget_UserWidget_925824488____hygCtx___hyg_2____boxed" / 2;
    pap fn panel_widgets_add_entry() -> lean_obj::closure::Closure = "l___private_Lean_Widget_UserWidget_0__Lean_Widget_initFn___lam__0_00___x40_Lean_Widget_UserWidget_1015473889____hygCtx___hyg_2_" / 2;
    pap fn panel_widgets_export_entry() -> lean_obj::closure::Closure = "l___private_Lean_Widget_UserWidget_0__Lean_Widget_initFn___lam__1_00___x40_Lean_Widget_UserWidget_1015473889____hygCtx___hyg_2____boxed" / 2;
    pap fn panel_widgets_finalize_import() -> lean_obj::closure::Closure = "l___private_Lean_Widget_UserWidget_0__Lean_Widget_initFn___lam__2_00___x40_Lean_Widget_UserWidget_1015473889____hygCtx___hyg_2____boxed" / 1;
}
