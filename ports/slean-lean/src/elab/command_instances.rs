//! Port of the closed instances of Lean v4.35.0's `src/Lean/Elab/Command.lean` (Copyright
//! Microsoft Corporation, Apache 2.0), each the value its compiled initializer builds. Module
//! handed to meta-match by frontend (Dec 11).

use lean_obj::closure::Closure;
use lean_obj::{LeanLazy, Obj, Value};
use lean_types::init::prelude::{Inhabited, Name};
use lean_types::lean::exception::{Exception, ExceptionApi};
use lean_types::monad::CommandFamily;
use lean_types::prelude::*;

/// `LinterStateSpec := ⟨Unit, ⟨()⟩⟩` (the type erased).
#[lean_obj::lean_export("Lean.Elab.Command.LinterStateSpec", module = "Lean.Elab.Command")]
pub fn linter_state_spec() -> Obj {
    lean_types::Prod::<Obj, Obj>::new(Obj::boxed(0), Obj::boxed(0)).into_obj()
}

/// `instInhabitedLinterState := LinterStateSpec.2`.
#[lean_obj::lean_export(
    "Lean.Elab.Command.instInhabitedLinterState",
    module = "Lean.Elab.Command"
)]
pub fn inst_inhabited_linter_state() -> Inhabited<Obj> {
    Inhabited::from_obj(
        lean_types::Prod::<Obj, Obj>::from_obj(linter_state_spec())
            .snd()
            .clone(),
    )
}

static DEFAULT_EXCEPTION: LeanLazy<Exception> = LeanLazy::new(|| {
    Exception::error(
        lean_types::init::prelude::Syntax::missing(),
        crate::lean_globals::lean::message::INST_INHABITED_MESSAGE_DATA_DEFAULT
            .get()
            .clone(),
    )
});

/// `instInhabitedCommandElabM : Inhabited (CommandElabM α) := ⟨throw default⟩`: an action
/// throwing `Exception.error .missing default`.
#[lean_obj::lean_export("Lean.Elab.Command.instInhabitedCommandElabM", erased = [0])]
pub fn inst_inhabited_command_elab_m() -> Inhabited<Obj> {
    let act = Closure::from_monadic_fn_with::<CommandFamily>(
        vec![DEFAULT_EXCEPTION.get().clone().into_obj()],
        0,
        |_, caps, _| Err(caps[0].take()),
    );
    Inhabited::from_obj(act.into_obj())
}

/// `instTypeNameMacroExpandedSnapshot`: the type's name (`TypeName` is a structure of one field).
#[lean_obj::lean_export(
    "Lean.Elab.Command.instTypeNameMacroExpandedSnapshot",
    module = "Lean.Elab.Command"
)]
pub fn inst_type_name_macro_expanded_snapshot() -> Name {
    slean_init::core_data::init::prelude::name_mk_str4(
        lean_obj::LString::new("Lean"),
        lean_obj::LString::new("Elab"),
        lean_obj::LString::new("Command"),
        lean_obj::LString::new("MacroExpandedSnapshot"),
    )
}

mod paps {
    lean_obj::import! {
        pub pap fn lift_term_elab_m() -> lean_obj::closure::Closure = "l_Lean_Elab_Command_liftTermElabM___boxed" / 5;
    }
}

/// `instMonadEvalTermElabMCommandElabM := ⟨liftTermElabM⟩` (`MonadEval` is a structure of one
/// field).
#[lean_obj::lean_export(
    "Lean.Elab.Command.instMonadEvalTermElabMCommandElabM",
    module = "Lean.Elab.Command"
)]
pub fn inst_monad_eval_term_elab_m_command_elab_m() -> Obj {
    paps::lift_term_elab_m().into_obj()
}

// ---- the dictionaries over `CommandElabM`'s own `pure` and `bind` ----

mod dict_imports {
    lean_obj::import! {
        /// `StateRefT'.instMonad._redArg`.
        pub fn state_ref_inst_monad(m: lean_obj::Obj) -> lean_obj::Obj = "l_StateRefT_x27_instMonad___redArg";
    }

    lean_obj::import! {
        /// `instMonadEIO._redArg`.
        pub fn inst_monad_eio(a0: lean_obj::Obj) -> lean_obj::Obj = "l_instMonadEIO";
    }

    lean_obj::import! {
        /// `ReaderT.instFunctorOfMonad`'s `map` over the inner functor.
        pub pap fn reader_map(f: lean_obj::Obj) -> lean_obj::closure::Closure = "l_ReaderT_instFunctorOfMonad___redArg___lam__0" / 6;
        /// `ReaderT.instFunctorOfMonad`'s `mapConst` over the inner functor.
        pub pap fn reader_map_const(f: lean_obj::Obj) -> lean_obj::closure::Closure = "l_ReaderT_instFunctorOfMonad___redArg___lam__1" / 6;
        /// `ReaderT.instApplicativeOfMonad`'s `seqRight` over the inner one.
        pub pap fn reader_seq_right(f: lean_obj::Obj) -> lean_obj::closure::Closure = "l_ReaderT_instApplicativeOfMonad___redArg___lam__1" / 6;
        /// `ReaderT.instApplicativeOfMonad`'s `seqLeft` over the inner one.
        pub pap fn reader_seq_left(f: lean_obj::Obj) -> lean_obj::closure::Closure = "l_ReaderT_instApplicativeOfMonad___redArg___lam__3" / 6;
        /// `ReaderT.instApplicativeOfMonad`'s `seq` over the inner one.
        pub pap fn reader_seq(f: lean_obj::Obj) -> lean_obj::closure::Closure = "l_ReaderT_instApplicativeOfMonad___redArg___lam__4" / 6;
        pub pap fn get_curr_macro_scope() -> lean_obj::closure::Closure = "l_Lean_Elab_Command_getCurrMacroScope___boxed" / 3;
        pub pap fn with_fresh_macro_scope() -> lean_obj::closure::Closure = "l_Lean_Elab_Command_withFreshMacroScope___boxed" / 5;
    }
}

/// `StateRefT' Command.State (EIO Exception)`'s monad, whose functor and applicative operations
/// `ReaderT` lifts.
static BASE_MONAD: LeanLazy<Obj> = LeanLazy::new(|| {
    dict_imports::state_ref_inst_monad(dict_imports::inst_monad_eio(lean_obj::Obj::boxed(0)))
});

/// `instMonadCommandElabM := let i := inferInstanceAs (Monad CommandElabM); { pure := i.pure,
/// bind := i.bind }`: `ReaderT`'s functor and applicative operations over the base monad, with
/// `pure` and `bind` of their own (as the compiled instance has them).
#[lean_obj::lean_export(
    "Lean.Elab.Command.instMonadCommandElabM",
    module = "Lean.Elab.Command"
)]
pub fn inst_monad_command_elab_m() -> lean_types::init::prelude::Monad<Obj> {
    use lean_types::init::prelude::{
        Applicative, ApplicativeApi, Functor, FunctorApi, Monad, MonadApi,
    };
    let base = Monad::<Obj>::cast_ref(BASE_MONAD.get());
    let app = base.to_applicative();
    let functor = app.to_functor().clone().into_obj();
    let functor = Functor::<Obj>::mk(
        dict_imports::reader_map(functor.clone()).into_obj(),
        dict_imports::reader_map_const(functor).into_obj(),
    );
    // `pure a`.
    let pure = Closure::from_monadic_fn_with::<CommandFamily>(vec![], 2, |_, _, mut args| {
        Ok(args.pop().expect("the value"))
    });
    // `x >>= f`.
    let bind = Closure::from_monadic_fn_with::<CommandFamily>(vec![], 4, |m, _, args| {
        let mut args = args.into_iter().skip(2);
        let (x, f) = (
            args.next().expect("the action"),
            args.next().expect("the continuation"),
        );
        let a = Closure::from_obj(x).into_call(m, Vec::new())?;
        Closure::from_obj(f).into_call(m, vec![a])
    });
    let app = Applicative::<Obj>::mk(
        functor,
        Value::from_obj(pure.into_obj()),
        Value::from_obj(dict_imports::reader_seq(app.to_seq().clone().into_obj()).into_obj()),
        Value::from_obj(
            dict_imports::reader_seq_left(app.to_seq_left().clone().into_obj()).into_obj(),
        ),
        Value::from_obj(
            dict_imports::reader_seq_right(app.to_seq_right().clone().into_obj()).into_obj(),
        ),
    );
    Monad::<Obj>::mk(app, Value::from_obj(bind.into_obj()))
}

/// `instAddMessageContextCommandElabM := ⟨addMessageContextPartial⟩`.
#[lean_obj::lean_export(
    "Lean.Elab.Command.instAddMessageContextCommandElabM",
    module = "Lean.Elab.Command"
)]
pub fn inst_add_message_context_command_elab_m() -> Obj {
    use crate::core::rt::log::LogM as _;
    Closure::from_monadic_fn_with::<CommandFamily>(vec![], 1, |m, _, mut args| {
        let msg =
            lean_types::lean::message::MessageData::from_obj(args.pop().expect("the message"));
        m.log_add_message_context(msg)
            .map(Value::into_obj)
            .map_err(Value::into_obj)
    })
    .into_obj()
}

/// `instAddErrorMessageContextCommandElabM`'s `add ref msg`: the reference improved by the macro
/// stack, the message in its context and with the macro stack.
#[lean_obj::lean_export(
    "Lean.Elab.Command.instAddErrorMessageContextCommandElabM",
    module = "Lean.Elab.Command"
)]
pub fn inst_add_error_message_context_command_elab_m() -> Obj {
    use crate::core::rt::log::LogM as _;
    use lean_types::lean::elab::command::ContextApi as _;
    Closure::from_monadic_fn_with::<CommandFamily>(vec![], 2, |m, _, mut args| {
        let msg =
            lean_types::lean::message::MessageData::from_obj(args.pop().expect("the message"));
        let r = lean_types::init::prelude::Syntax::from_obj(args.pop().expect("the reference"));
        let macro_stack = m.ctx().macro_stack().clone();
        let r = crate::elab::util::get_better_ref(&r, &macro_stack);
        let msg = m.log_add_message_context(msg).map_err(Value::into_obj)?;
        let act = crate::elab::util::add_macro_stack_red_arg(
            inst_monad_command_elab_m().into_obj(),
            crate::lean_globals::lean::elab::command::INST_MONAD_OPTIONS_COMMAND_ELAB_M
                .get()
                .clone()
                .into_obj(),
            msg.into_obj(),
            macro_stack.into_obj(),
        );
        let msg = Closure::from_obj(act).into_call(m, Vec::new())?;
        Ok(lean_types::Prod::<Obj, Obj>::new(r.into_obj(), msg).into_obj())
    })
    .into_obj()
}

/// `instMonadQuotationCommandElabM`: `getCurrMacroScope := Command.getCurrMacroScope`,
/// `getContext := do (← read).quotContext?.getDM getMainModule` and `withFreshMacroScope :=
/// Command.withFreshMacroScope`, over `MonadRef CommandElabM`.
#[lean_obj::lean_export(
    "Lean.Elab.Command.instMonadQuotationCommandElabM",
    module = "Lean.Elab.Command"
)]
pub fn inst_monad_quotation_command_elab_m() -> lean_types::init::prelude::MonadQuotation<Obj> {
    use lean_types::init::prelude::{MonadQuotation, MonadQuotationApi};
    use lean_types::lean::elab::command::ContextApi as _;
    let get_context =
        Closure::from_monadic_fn_with::<CommandFamily>(vec![], 0, |m, _, _| {
            match m.ctx().quot_context_q().get() {
                Some(n) => Ok(n.clone().into_obj()),
                None => crate::elab::command::get_main_module(m)
                    .map(Value::into_obj)
                    .map_err(Value::into_obj),
            }
        });
    MonadQuotation::<Obj>::mk(
        crate::elab::command::inst_monad_ref_command_elab_m(),
        dict_imports::get_curr_macro_scope().into_obj(),
        get_context.into_obj(),
        dict_imports::with_fresh_macro_scope().into_obj(),
    )
}

/// `instToSnapshotTreeMacroExpandedSnapshot`'s `toSnapshotTreeM s := return ⟨← s.toSnapshot.transform,
/// ← s.next.mapM (·.transform)⟩` (`ToSnapshotTreeM` reads the transformation).
#[lean_obj::lean_export(
    "Lean.Elab.Command.instToSnapshotTreeMacroExpandedSnapshot",
    module = "Lean.Elab.Command"
)]
pub fn inst_to_snapshot_tree_macro_expanded_snapshot() -> Obj {
    Closure::from_fn_with(vec![], 2, |_, mut args| {
        use lean_types::lean::elab::command::{MacroExpandedSnapshot, MacroExpandedSnapshotApi};
        use lean_types::lean::language::basic::{
            SnapshotTree, SnapshotTreeApi, SnapshotTreeTransform,
        };
        let trans = SnapshotTreeTransform::from_obj(args.pop().expect("the transformation"));
        let s = MacroExpandedSnapshot::from_obj(args.pop().expect("the snapshot"));
        let element = crate::elab::language::basic::snapshot_transform(s.to_snapshot().clone(), &trans);
        let next: Vec<_> = s
            .next()
            .iter()
            .map(|t| {
                Value::from_obj(crate::elab::language::basic::task_transform(
                    Value::from_obj(
                        crate::lean_globals::lean::language::basic::INST_TO_SNAPSHOT_TREE_DYNAMIC_SNAPSHOT
                            .get()
                            .clone()
                            .into_obj(),
                    ),
                    Value::from_obj(t.clone().into_obj()),
                    &trans,
                ))
            })
            .collect();
        SnapshotTree::mk(Value::from_obj(element), lean_obj::LArray::from_vec(next)).into_obj()
    })
    .into_obj()
}

/// `instMonadCommandElabM`'s `pure a` (its `_lam_0`, `ReaderT`'s over `EIO`): `a`.
#[lean_obj::lean_export("Lean.Elab.Command.instMonadCommandElabM._lam_0", erased = [0], via = "Lean.Elab.Command.CommandElabM", boxed)]
pub fn inst_monad_command_elab_m_lam_0(
    _m: &mut lean_types::monad::CommandM<'_>,
    a: Obj,
) -> Result<Obj, Exception> {
    Ok(a)
}

/// `instMonadCommandElabM`'s `x >>= f` (its `_lam_1`): `x`, then `f` on its value.
#[lean_obj::lean_export("Lean.Elab.Command.instMonadCommandElabM._lam_1", erased = [0, 1], via = "Lean.Elab.Command.CommandElabM", boxed)]
pub fn inst_monad_command_elab_m_lam_1(
    m: &mut lean_types::monad::CommandM<'_>,
    x: Obj,
    f: Obj,
) -> Result<Obj, Exception> {
    let a = Closure::from_obj(x).into_call(m, Vec::new());
    let a = a.map_err(Exception::from_obj)?;
    let r = Closure::from_obj(f).into_call(m, vec![a]);
    r.map_err(Exception::from_obj)
}
