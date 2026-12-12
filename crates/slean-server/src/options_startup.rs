//! Startup code of this crate's modules: their `register_builtin_option`s' `initFn`s (each
//! registers the option and returns it; `ref := decl_name%`, the option's constant in its
//! namespace). Ported by compiler-ir for the modules' owners (the coordinator's startup work).

// src/Lean/Widget/Diff.lean
slean_data::builtin_options! {
    namespace "Lean.Widget";
    private "Lean.Widget.Diff";
    init_fn_show_tactic_diff = "showTacticDiff": Bool = true,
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
pub fn init_fn_trace_class_mepo() -> Result<lean_obj::Obj, lean_types::init::system::io_error::Error>
{
    lean_calls::lean::util::trace::register_trace_class(
        slean_core::rt::names::name(&["mepo"]),
        false,
        slean_core::rt::names::hygienic_private_name(
            &["Lean", "LibrarySuggestions", "MePo"],
            &["Lean", "LibrarySuggestions", "MePo", "initFn"],
            1610293474,
            2,
        ),
    )
}

/// `builtin_initialize symbolFrequencyMapRef : SharedCache (NameMap Nat) ← IO.mkRef none`
/// (src/Lean/LibrarySuggestions/SymbolFrequency.lean:36).
pub fn init_fn_symbol_frequency_map_ref()
-> Result<lean_obj::Obj, lean_types::init::system::io_error::Error> {
    mk_ref(lean_obj::Obj::boxed(0))
}

/// `builtin_initialize importedRelevantConstantsRef : SharedCache (Array (Name × Array Name)) ←
/// IO.mkRef none` (src/Lean/LibrarySuggestions/SymbolFrequency.lean:32).
pub fn init_fn_imported_relevant_constants_ref()
-> Result<lean_obj::Obj, lean_types::init::system::io_error::Error> {
    mk_ref(lean_obj::Obj::boxed(0))
}

/// `private builtin_initialize importsLoadedRef : IO.Ref Bool ← IO.mkRef false`
/// (src/Lean/Server/FileWorker.lean:368).
pub fn init_fn_imports_loaded_ref()
-> Result<lean_obj::Obj, lean_types::init::system::io_error::Error> {
    mk_ref(lean_obj::Obj::boxed(0))
}

/// The empty persistent hash map (an entries node of nulls).
fn empty_persistent_hash_map_ref()
-> Result<lean_obj::Obj, lean_types::init::system::io_error::Error> {
    mk_ref(lean_containers::phash_map::raw::mk_empty_entries())
}

/// `builtin_initialize requestHandlers : IO.Ref (PersistentHashMap String RequestHandler) ←
/// IO.mkRef {}` (src/Lean/Server/Requests.lean:292).
pub fn init_fn_request_handlers() -> Result<lean_obj::Obj, lean_types::init::system::io_error::Error>
{
    empty_persistent_hash_map_ref()
}

/// `builtin_initialize statefulRequestHandlers : IO.Ref (PersistentHashMap String
/// StatefulRequestHandler) ← IO.mkRef {}` (src/Lean/Server/Requests.lean:423).
pub fn init_fn_stateful_request_handlers()
-> Result<lean_obj::Obj, lean_types::init::system::io_error::Error> {
    empty_persistent_hash_map_ref()
}

/// `private builtin_initialize builtinRpcProcedures : IO.Ref (PHashMap Name RpcProcedure) ←
/// IO.mkRef {}` (src/Lean/Server/Rpc/RequestHandling.lean:24).
pub fn init_fn_builtin_rpc_procedures()
-> Result<lean_obj::Obj, lean_types::init::system::io_error::Error> {
    empty_persistent_hash_map_ref()
}

/// `private builtin_initialize builtinModulesRef : IO.Ref (Std.TreeMap UInt64 (Name × Module)) ←
/// IO.mkRef ∅` (src/Lean/Widget/UserWidget.lean:38): the empty tree map (its leaf,
/// `box(1)`).
pub fn init_fn_builtin_modules_ref()
-> Result<lean_obj::Obj, lean_types::init::system::io_error::Error> {
    mk_ref(lean_obj::Obj::boxed(1))
}

/// `instance : ToString RefcountKind` (src/Lean/Compiler/IR/EmitLLVM.lean:154): `inc` or `dec`,
/// the method of the instance abi-gen's constants build.
pub fn inst_to_string_refcount_kind_lam_0(x: u8) -> lean_obj::Obj {
    use lean_obj::Value as _;
    lean_obj::LString::new(if x == 0 { "inc" } else { "dec" }).into_obj()
}

/// Rpc/Basic.lean:86, `builtin_initialize freshWithRpcRefId : IO.Ref USize ← IO.mkRef 1`: its
/// `initFn` (the `USize` boxed in the ref).
pub fn init_fn_fresh_with_rpc_ref_id()
-> Result<lean_obj::Obj, lean_types::init::system::io_error::Error> {
    use lean_types::containers::BoxedApi as _;
    mk_ref(lean_obj::Value::into_obj(lean_types::Boxed::<usize>::new(
        1,
    )))
}
