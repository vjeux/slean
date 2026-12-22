//! Startup code of this crate's modules: their `register_builtin_option`s' `initFn`s (each
//! registers the option and returns it; `ref := decl_name%`, the option's constant in its
//! namespace). Ported by compiler-ir for the modules' owners (the coordinator's startup work).

// src/Lean/Widget/Diff.lean
crate::builtin_options! {
    namespace "Lean.Widget";
    private "Lean.Widget.Diff";
    #[lean_obj::lean_export("_private.Lean.Widget.Diff.0.Lean.Widget.initFn._@.Lean.Widget.Diff.2925400476._hygCtx._hyg.4", io, boxed)] init_fn_show_tactic_diff = "showTacticDiff": Bool = true,
        "When true, interactive goals for tactics will be decorated with diffing information. ";
}

// The server modules' references and trace classes (the oracle's finish-line init steps): their
// `initFn`s.

fn mk_ref(v: lean_obj::Obj) -> Result<lean_obj::Obj, lean_types::init::system::io_error::Error> {
    Ok(lean_obj::monad::LeanRef::<lean_obj::Obj>::alloc(v)
        .as_obj()
        .clone())
}

/// `builtin_initialize registerTraceClass `mepo` (src/Lean/LibrarySuggestions/MePo.lean):
/// `inherited := false`, `ref := decl_name%` (the `initFn`'s own name).
#[lean_obj::lean_export(
    "_private.Lean.LibrarySuggestions.MePo.0.Lean.LibrarySuggestions.MePo.initFn._@.Lean.LibrarySuggestions.MePo.1610293474._hygCtx._hyg.2",
    io,
    boxed,
    types(ret = "()")
)]
pub fn init_fn_trace_class_mepo() -> Result<lean_obj::Obj, lean_types::init::system::io_error::Error>
{
    crate::data::util::trace::register_trace_class(
        crate::core::rt::names::name(&["mepo"]),
        false,
        crate::core::rt::names::hygienic_private_name(
            &["Lean", "LibrarySuggestions", "MePo"],
            &["Lean", "LibrarySuggestions", "MePo", "initFn"],
            1610293474,
            2,
        ),
    )
}

/// `builtin_initialize symbolFrequencyMapRef : SharedCache (NameMap Nat) ← IO.mkRef none`
/// (src/Lean/LibrarySuggestions/SymbolFrequency.lean:36).
#[lean_obj::lean_export(
    "_private.Lean.LibrarySuggestions.SymbolFrequency.0.Lean.LibrarySuggestions.initFn._@.Lean.LibrarySuggestions.SymbolFrequency.2647866048._hygCtx._hyg.2",
    io,
    boxed
)]
pub fn init_fn_symbol_frequency_map_ref()
-> Result<lean_obj::Obj, lean_types::init::system::io_error::Error> {
    mk_ref(lean_obj::Obj::boxed(0))
}

/// `builtin_initialize importedRelevantConstantsRef : SharedCache (Array (Name × Array Name)) ←
/// IO.mkRef none` (src/Lean/LibrarySuggestions/SymbolFrequency.lean:32).
#[lean_obj::lean_export(
    "_private.Lean.LibrarySuggestions.SymbolFrequency.0.Lean.LibrarySuggestions.initFn._@.Lean.LibrarySuggestions.SymbolFrequency.1417651138._hygCtx._hyg.2",
    io,
    boxed
)]
pub fn init_fn_imported_relevant_constants_ref()
-> Result<lean_obj::Obj, lean_types::init::system::io_error::Error> {
    mk_ref(lean_obj::Obj::boxed(0))
}

/// `private builtin_initialize importsLoadedRef : IO.Ref Bool ← IO.mkRef false`
/// (src/Lean/Server/FileWorker.lean:368).
#[lean_obj::lean_export(
    "_private.Lean.Server.FileWorker.0.Lean.Server.FileWorker.initFn._@.Lean.Server.FileWorker.1535841126._hygCtx._hyg.2",
    io,
    boxed
)]
pub fn init_fn_imports_loaded_ref()
-> Result<lean_obj::Obj, lean_types::init::system::io_error::Error> {
    mk_ref(lean_obj::Obj::boxed(0))
}

/// The empty persistent hash map (an entries node of nulls).
fn empty_persistent_hash_map_ref()
-> Result<lean_obj::Obj, lean_types::init::system::io_error::Error> {
    mk_ref(slean_rt::containers::phash_map::raw::mk_empty_entries())
}

/// `builtin_initialize requestHandlers : IO.Ref (PersistentHashMap String RequestHandler) ←
/// IO.mkRef {}` (src/Lean/Server/Requests.lean:292).
#[lean_obj::lean_export(
    "_private.Lean.Server.Requests.0.Lean.Server.initFn._@.Lean.Server.Requests.3846811639._hygCtx._hyg.2",
    io,
    boxed
)]
pub fn init_fn_request_handlers() -> Result<lean_obj::Obj, lean_types::init::system::io_error::Error>
{
    empty_persistent_hash_map_ref()
}

/// `builtin_initialize statefulRequestHandlers : IO.Ref (PersistentHashMap String
/// StatefulRequestHandler) ← IO.mkRef {}` (src/Lean/Server/Requests.lean:423).
#[lean_obj::lean_export(
    "_private.Lean.Server.Requests.0.Lean.Server.initFn._@.Lean.Server.Requests.2517033524._hygCtx._hyg.2",
    io,
    boxed
)]
pub fn init_fn_stateful_request_handlers()
-> Result<lean_obj::Obj, lean_types::init::system::io_error::Error> {
    empty_persistent_hash_map_ref()
}

/// `private builtin_initialize builtinRpcProcedures : IO.Ref (PHashMap Name RpcProcedure) ←
/// IO.mkRef {}` (src/Lean/Server/Rpc/RequestHandling.lean:24).
#[lean_obj::lean_export(
    "_private.Lean.Server.Rpc.RequestHandling.0.Lean.Server.initFn._@.Lean.Server.Rpc.RequestHandling.475519820._hygCtx._hyg.2",
    io,
    boxed
)]
pub fn init_fn_builtin_rpc_procedures()
-> Result<lean_obj::Obj, lean_types::init::system::io_error::Error> {
    empty_persistent_hash_map_ref()
}

/// `private builtin_initialize builtinModulesRef : IO.Ref (Std.TreeMap UInt64 (Name × Module)) ←
/// IO.mkRef ∅` (src/Lean/Widget/UserWidget.lean:38): the empty tree map (its leaf,
/// `box(1)`).
#[lean_obj::lean_export(
    "_private.Lean.Widget.UserWidget.0.Lean.Widget.initFn._@.Lean.Widget.UserWidget.2402277489._hygCtx._hyg.2",
    io,
    boxed
)]
pub fn init_fn_builtin_modules_ref()
-> Result<lean_obj::Obj, lean_types::init::system::io_error::Error> {
    mk_ref(lean_obj::Obj::boxed(1))
}

/// `instance : ToString RefcountKind` (src/Lean/Compiler/IR/EmitLLVM.lean:154): `inc` or `dec`,
/// the method of the instance abi-gen's constants build.
#[lean_obj::lean_export("Lean.IR.EmitLLVM.instToStringRefcountKind._lam_0", boxed)]
pub fn inst_to_string_refcount_kind_lam_0(x: u8) -> lean_obj::Obj {
    use lean_obj::Value as _;
    lean_obj::LString::new(if x == 0 { "inc" } else { "dec" }).into_obj()
}

/// Rpc/Basic.lean:86, `builtin_initialize freshWithRpcRefId : IO.Ref USize ← IO.mkRef 1`: its
/// `initFn` (the `USize` boxed in the ref).
#[lean_obj::lean_export(
    "_private.Lean.Server.Rpc.Basic.0.Lean.Server.initFn._@.Lean.Server.Rpc.Basic.1605303199._hygCtx._hyg.2",
    io,
    boxed
)]
pub fn init_fn_fresh_with_rpc_ref_id()
-> Result<lean_obj::Obj, lean_types::init::system::io_error::Error> {
    use lean_types::containers::BoxedApi as _;
    mk_ref(lean_obj::Value::into_obj(lean_types::Boxed::<usize>::new(
        1,
    )))
}
