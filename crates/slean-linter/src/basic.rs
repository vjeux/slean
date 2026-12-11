//! Port of Lean v4.36.0's `src/Lean/Linter/Basic.lean` (Copyright Lean FRO, Apache 2.0) on
//! lean-obj's safe API: `withSetOptionIn`, which the linters wrap their `run` in, so that
//! `set_option ... in cmd` lints `cmd` under the option.

#![forbid(unsafe_code)]

use lean_obj::{LString, Obj, Value};
use lean_types::init::prelude::{Name, NameApi, Syntax, SyntaxView};
use lean_types::lean::exception::Exception;
use lean_types::monad::CommandM;
use lean_types::prelude::*;

fn name(parts: &[&str]) -> Name {
    parts
        .iter()
        .fold(Name::anonymous(), |p, s| Name::str(p, LString::new(s)))
}

lean_obj::import! {
    /// `elabSetOption id val` at `CommandElabM`, as compiled `withSetOptionIn` specializes it.
    fn elab_set_option(m: &mut CommandM<'_>, id: Syntax, val: Syntax) -> Result<Obj, Exception> =
        "l_Lean_Elab_elabSetOption___at___00Lean_withSetOptionIn_spec__0"(id, val, m..2);
}

fn arg(stx: &Syntax, i: usize) -> Syntax {
    match stx.view() {
        SyntaxView::Node { args, .. } => {
            args.iter().nth(i).cloned().unwrap_or_else(Syntax::missing)
        }
        _ => Syntax::missing(),
    }
}

fn kind(stx: &Syntax) -> Name {
    lean_calls::init::prelude::get_kind(stx.clone())
}

/// `enableInfoTree flag`.
fn enable_info_tree(m: &mut CommandM<'_>, flag: bool) {
    use lean_types::lean::elab::command::StateApi as _;
    use lean_types::lean::elab::info_tree::types::InfoStateApi as _;
    m.state().update(|s| {
        let st = s.info_state().clone().with_enabled(flag);
        s.with_info_state(st)
    });
}

/// `withSetOptionIn cmd stx`: for `set_option o v in cmd'`, `cmd'` checked (recursively) under the
/// option, set with info trees disabled and errors ignored; otherwise `cmd stx`.
pub fn with_set_option_in(m: &mut CommandM<'_>, cmd: &Obj, stx: Syntax) -> Result<Obj, Exception> {
    let set_option = kind(&stx) == name(&["Lean", "Parser", "Command", "in"])
        && kind(&arg(&stx, 0)) == name(&["Lean", "Parser", "Command", "set_option"]);
    if !set_option {
        return lean_obj::closure::Closure::from_obj(cmd.clone())
            .call(m, vec![stx.into_obj()])
            .map_err(Exception::from_obj);
    }
    let inner = arg(&stx, 2);
    with_set_option_scope(m, &arg(&stx, 0), |m| with_set_option_in(m, cmd, inner))
}

/// `let opts ← withEnableInfoTree false try (·.1) <$> elabSetOption so[1] so[3] catch _ =>
/// getOptions; withScope ({ · with opts }) x`: `x` under the options of the `set_option` command
/// `so` (`withSetOptionIn`, and the missing-docs linter's `in` handler).
pub fn with_set_option_scope(
    m: &mut CommandM<'_>,
    so: &Syntax,
    x: impl FnOnce(&mut CommandM<'_>) -> Result<Obj, Exception>,
) -> Result<Obj, Exception> {
    use lean_types::lean::elab::command::StateApi as _;
    use lean_types::lean::elab::command::scope::ScopeApi as _;
    use lean_types::lean::elab::info_tree::types::InfoStateApi as _;
    let saved = m.with_state(|s| s.info_state().enabled());
    let opts = lean_obj::except::try_finally(
        m,
        |m| {
            enable_info_tree(m, false);
            lean_obj::except::try_catch_runtime(
                m,
                |m| {
                    let r = elab_set_option(m, arg(so, 1), arg(so, 3))?;
                    Ok(match r.ctor() {
                        Some(c) => c.field(0).clone(),
                        None => Obj::boxed(0),
                    })
                },
                |m, _| {
                    Ok(m.with_state(|s| {
                        s.scopes()
                            .iter()
                            .next()
                            .map(|sc| sc.opts().clone().into_obj())
                            .unwrap_or_else(|| Obj::boxed(0))
                    }))
                },
            )
        },
        |m| {
            enable_info_tree(m, saved);
            Ok(())
        },
    )?;
    let opts = lean_types::lean::data::options::Options::from_obj(opts);
    // `withScope ({ · with opts }) x`
    let scopes: Vec<lean_types::lean::elab::command::scope::Scope> =
        m.with_state(|s| s.scopes().iter().cloned().collect());
    let Some(h) = scopes.first().cloned() else {
        return x(m);
    };
    let tail = lean_types::List::from_vec(scopes[1..].to_vec());
    lean_obj::except::try_finally(
        m,
        |m| {
            let new_head = h.clone().with_opts(opts);
            let new_scopes = lean_types::List::cons(new_head, tail.clone());
            m.state().update(|s| s.with_scopes(new_scopes));
            x(m)
        },
        |m| {
            let old = lean_types::List::cons(h.clone(), tail.clone());
            m.state().update(|s| s.with_scopes(old));
            Ok(())
        },
    )
}

/// Port entry of `withSetOptionIn`.
pub mod entries {
    use super::*;

    /// `Lean.withSetOptionIn`.
    pub fn with_set_option_in(
        m: &mut CommandM<'_>,
        cmd: Obj,
        stx: Syntax,
    ) -> Result<Obj, Exception> {
        super::with_set_option_in(m, &cmd, stx)
    }
}
