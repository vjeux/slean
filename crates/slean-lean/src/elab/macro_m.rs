//! `MacroM` (`ReaderT Macro.Context (EStateM Macro.Exception Macro.State)`, Lean v4.36.0
//! `src/Init/Prelude.lean`, Copyright Microsoft Corporation, Apache 2.0) for ports of macros:
//! entries take the context and the state and return an `EStateM.Result`; the port threads the
//! state through [`MacroM`] and calls compiled `MacroM` functions with [`MacroM::call`].

#![forbid(unsafe_code)]

use lean_obj::{LString, Nat, Value};
use lean_types::init::prelude::{
    Context, ContextApi, Exception as MacroException, ExceptionApi, ExceptionView, Name,
    Result as EResult, ResultApi, ResultView, State, StateApi, Syntax,
};

/// A `MacroM` computation's result before its state is attached.
pub type MResult<T> = core::result::Result<T, MacroException>;

/// The context and the threaded state of a running `MacroM` computation.
pub struct MacroM {
    pub ctx: Context,
    st: Option<State>,
}

impl MacroM {
    /// Starts from an entry's context and state.
    pub fn new(ctx: &Context, st: State) -> Self {
        MacroM {
            ctx: ctx.clone(),
            st: Some(st),
        }
    }

    /// The entry's result: the value or the exception, with the final state.
    pub fn finish<T: Value>(self, r: MResult<T>) -> EResult<MacroException, State, T> {
        let st = self.st.expect("MacroM state");
        match r {
            Ok(v) => EResult::ok(v, st),
            Err(e) => EResult::error(e, st),
        }
    }

    fn state(&self) -> &State {
        self.st.as_ref().expect("MacroM state")
    }

    /// `getRef`.
    pub fn r#ref(&self) -> Syntax {
        self.ctx.r#ref().clone()
    }

    /// `getMainModule` (`Macro.Context.quotContext`).
    pub fn main_module(&self) -> Name {
        self.ctx.quot_context().clone()
    }

    /// `getCurrMacroScope`.
    pub fn curr_macro_scope(&self) -> Nat {
        self.ctx.curr_macro_scope().clone()
    }

    /// The context of a quotation run now.
    pub fn quot(&self) -> crate::elab::quot::Quot {
        crate::elab::quot::Quot::new(&self.r#ref(), self.main_module(), self.curr_macro_scope())
    }

    /// `withRef ref x`: `x` with the reference `replaceRef ref ctx.ref`.
    pub fn with_ref<T>(
        &mut self,
        r#ref: &Syntax,
        f: impl FnOnce(&mut MacroM) -> MResult<T>,
    ) -> MResult<T> {
        let saved = self.ctx.clone();
        let new_ref = slean_init::core_data::init::prelude::replace_ref(r#ref, saved.r#ref());
        self.ctx = saved.clone().with_ref(new_ref);
        let r = f(self);
        self.ctx = saved;
        r
    }

    /// `withFreshMacroScope x`: `x` in a fresh macro scope (the state's next one).
    pub fn with_fresh_macro_scope<T>(
        &mut self,
        f: impl FnOnce(&mut MacroM) -> MResult<T>,
    ) -> MResult<T> {
        let st = self.st.take().expect("MacroM state");
        let fresh = st.macro_scope().clone();
        let next = Nat::small(fresh.to_small().expect("macro scope") + 1);
        self.st = Some(st.with_macro_scope(next));
        let saved = self.ctx.clone();
        self.ctx = saved.clone().with_curr_macro_scope(fresh);
        let r = f(self);
        self.ctx = saved;
        r
    }

    /// Runs a compiled `MacroM` function given the context and the state.
    pub fn call<T: Value>(
        &mut self,
        f: impl FnOnce(&Context, State) -> EResult<MacroException, State, T>,
    ) -> MResult<T> {
        let st = self.st.take().expect("MacroM state");
        let r = f(&self.ctx, st);
        match r.view() {
            ResultView::Ok { a0, a1 } => {
                self.st = Some(a1.clone());
                Ok(a0.clone())
            }
            ResultView::Error { a0, a1 } => {
                self.st = Some(a1.clone());
                Err(a0.clone())
            }
            ResultView::_Phantom(never, _) => match never {},
        }
    }

    /// `Macro.throwUnsupported`.
    pub fn throw_unsupported<T>(&self) -> MResult<T> {
        Err(MacroException::unsupported_syntax())
    }

    /// `Macro.throwErrorAt ref msg`.
    pub fn throw_error_at<T>(&self, r#ref: &Syntax, msg: &str) -> MResult<T> {
        Err(MacroException::error(r#ref.clone(), LString::new(msg)))
    }

    /// `Macro.throwError msg`: at the current reference.
    pub fn throw_error<T>(&self, msg: &str) -> MResult<T> {
        self.throw_error_at(&self.r#ref(), msg)
    }
}

/// Whether a macro exception is `unsupportedSyntax`.
pub fn is_unsupported(e: &MacroException) -> bool {
    matches!(e.view(), ExceptionView::UnsupportedSyntax)
}

#[allow(dead_code)]
fn _state_unused(m: &MacroM) -> &State {
    m.state()
}
