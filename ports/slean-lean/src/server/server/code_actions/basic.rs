//! Port of `Lean.Server.CodeActions.Basic` (`src/Lean/Server/CodeActions/Basic.lean`): code
//! action providers and their evaluation (the request handlers are elaborator core's). The
//! attribute registration and the providers' extension and reference are startup code
//! (compiler-ir's); its `Coe` and `FileSource` instances are built here, the derived ones are
//! lean-derive's.

use lean_obj::monad::LeanRef;
use lean_obj::{LString, Nat, Obj, Value};
use lean_types::init::prelude::{ExceptView, Name};
use lean_types::init::system::io_error::Error as IoError;
use lean_types::lean::data::lsp::code_actions::CodeAction;
use lean_types::lean_std::data::tree_map::basic::TreeMap;
use lean_types::prelude::*;

/// `Lean.Server.CodeAction.getFileSource! ca`: the document of the code action's resolve data;
/// panics without one.
#[lean_obj::lean_export("Lean.Server.CodeAction.getFileSource!")]
pub fn code_action_get_file_source_bang(ca: CodeAction) -> LString {
    let r: Result<LString, LString> = match ca.data_q().get() {
        None => Err(LString::new(&format!(
            "no data param on code action {}",
            ca.title().as_str()
        ))),
        Some(data) => {
            match ::lean_types::lean::server::code_actions::basic::lean_server_inst_from_json_code_action_resolve_data_from_json::<crate::data::derive_rt::Rt>(
                data.clone(),
            )
            .view()
            {
                ExceptView::Ok { a0 } => Ok(a0.params().text_document().uri().clone()),
                ExceptView::Error { a0 } => Err(a0.clone()),
                _ => unreachable!(),
            }
        }
    };
    match r {
        Ok(uri) => uri,
        Err(e) => {
            let msg = slean_init::system::init::util::mk_panic_message_with_decl(
                &LString::new("Lean.Server.CodeActions.Basic"),
                &LString::new("Lean.Server.CodeAction.getFileSource!"),
                Nat::small(47),
                Nat::small(22),
                &e,
            );
            lean_types::externs::init::prelude::panic_core::<LString>(
                &lean_types::init::prelude::Inhabited::from_obj(LString::new("").into_obj()),
                msg,
            )
        }
    }
}

/// `Lean.Server.addBuiltinCodeActionProvider decl provider` (IO).
#[lean_obj::lean_export(
    "Lean.Server.addBuiltinCodeActionProvider",
    io,
    boxed,
    types(ret = "()")
)]
pub fn add_builtin_code_action_provider(decl: Name, provider: Obj) -> Result<Obj, IoError> {
    let r = LeanRef::<TreeMap<Name, Obj>>::new(
        crate::lean_globals::lean::server::code_actions::basic::BUILTIN_CODE_ACTION_PROVIDERS
            .get()
            .clone(),
    )
    .expect("builtinCodeActionProviders is an IO.Ref");
    r.modify(|m| {
        use slean_rt::containers::tree_map::TreeMapExt;
        m.insert(slean_rt::containers::name::quick_cmp, decl, provider)
    });
    Ok(Obj::boxed(0))
}

// The module's constants and instances, built here (spec 002 FR16).

lean_obj::import! {
    pap fn code_action_get_file_source_bang_pap() -> lean_obj::closure::Closure = "l_Lean_Server_CodeAction_getFileSource_x21" / 1;
}

/// `Lean.Server.instCoeCodeActionLazyCodeAction`: `⟨fun c => { eager := c }⟩`.
#[lean_obj::lean_export(
    "Lean.Server.instCoeCodeActionLazyCodeAction",
    module = "Lean.Server.CodeActions.Basic"
)]
pub fn inst_coe_code_action_lazy_code_action()
-> lean_types::init::coe::Coe<lean_types::lean::server::code_actions::basic::LazyCodeAction> {
    let f = lean_obj::closure::Closure::from_fn_with(vec![], 1, |_, mut a| {
        // `{ eager := c }`: `lazy?` none.
        Obj::new_ctor(0, [a.remove(0), Obj::boxed(0)], 0).finish()
    });
    lean_types::init::coe::Coe::from_obj(f.into_obj())
}

/// `Lean.Server.instFileSourceCodeAction`: `CodeAction.getFileSource!`.
#[lean_obj::lean_export(
    "Lean.Server.instFileSourceCodeAction",
    module = "Lean.Server.CodeActions.Basic"
)]
pub fn inst_file_source_code_action() -> lean_types::lean::server::file_source::FileSource<
    lean_types::lean::data::lsp::code_actions::CodeAction,
> {
    lean_types::lean::server::file_source::FileSource::from_obj(
        code_action_get_file_source_bang_pap().into_obj(),
    )
}

// ## Evaluating providers

fn code_action_provider_name() -> Name {
    crate::server::support::name(&["Lean", "Server", "CodeActionProvider"])
}

/// `Lean.Server.evalCodeActionProviderUnsafe declName` (monad-generic, over the caller's
/// dictionaries): `evalConstCheck CodeActionProvider ``CodeActionProvider declName`.
#[lean_obj::lean_export("_private.Lean.Server.CodeActions.Basic.0.Lean.Server.evalCodeActionProviderUnsafe", erased = [0], red_arg(x1, x2, x3, x4, x5))]
pub fn eval_code_action_provider_unsafe(
    inst_env: lean_types::lean::environment::MonadEnv<Obj>,
    inst_opts: lean_types::lean::data::options::MonadOptions<Obj>,
    inst_err: lean_types::lean::exception::MonadError<Obj>,
    inst_monad: lean_types::init::prelude::Monad<Obj>,
    decl_name: Name,
) -> Obj {
    crate::env::monad_env::eval_const_check_m(
        inst_monad,
        inst_env,
        inst_err,
        inst_opts,
        code_action_provider_name(),
        decl_name,
    )
}

/// `private builtin_initialize builtinCodeActionProviders : IO.Ref (NameMap CodeActionProvider) ←
/// IO.mkRef ∅`: its `initFn`.
#[lean_obj::lean_export(
    "_private.Lean.Server.CodeActions.Basic.0.Lean.Server.initFn._@.Lean.Server.CodeActions.Basic.2573400817._hygCtx._hyg.2",
    io,
    boxed
)]
pub fn init_fn_builtin_code_action_providers() -> Result<Obj, IoError> {
    use slean_rt::containers::TreeMapExt as _;
    Ok(
        LeanRef::<Obj>::alloc(TreeMap::<Name, Obj>::empty().into_obj())
            .as_obj()
            .clone(),
    )
}
