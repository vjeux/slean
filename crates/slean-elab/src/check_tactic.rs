//! Port of Lean v4.36.0's `src/Lean/Elab/CheckTactic.lean` (Copyright (c) 2024 Lean FRO, LLC,
//! Apache 2.0; author Joe Hendrix): the `#check_simp` macros. `elabCheckTactic` and
//! `elabCheckTacticFailure` stay compiled for now.

use crate::macro_m::{MResult, MacroM};
use crate::quot::{arg, is_of_kind, name};
use lean_obj::LeanLazy;
use lean_types::init::prelude::{
    Context, Exception as MacroException, ExceptionApi, Name, Result as EResult, State, Syntax,
};

static CHECK_SIMP: LeanLazy<Name> = LeanLazy::new(|| name(&["Lean", "Parser", "checkSimp"]));
static CHECK_SIMP_FAILURE: LeanLazy<Name> =
    LeanLazy::new(|| name(&["Lean", "Parser", "checkSimpFailure"]));
static CHECK_TACTIC: LeanLazy<Name> = LeanLazy::new(|| name(&["Lean", "Parser", "checkTactic"]));
static CHECK_TACTIC_FAILURE: LeanLazy<Name> =
    LeanLazy::new(|| name(&["Lean", "Parser", "checkTacticFailure"]));
static SIMP: LeanLazy<Name> = LeanLazy::new(|| name(&["Lean", "Parser", "Tactic", "simp"]));
static OPT_CONFIG: LeanLazy<Name> =
    LeanLazy::new(|| name(&["Lean", "Parser", "Tactic", "optConfig"]));

/// `simp` (the tactic, as the quotations write it).
fn q_simp(m: &MacroM) -> Syntax {
    let q = m.quot();
    q.node(
        SIMP.get().clone(),
        vec![
            q.atom("simp"),
            q.node(OPT_CONFIG.get().clone(), vec![q.null(vec![])]),
            q.null(vec![]),
            q.null(vec![]),
            q.null(vec![]),
            q.null(vec![]),
        ],
    )
}

/// `expandCheckSimp`: `#check_simp t ~> exp` is `#check_tactic t ~> exp by simp`.
pub fn expand_check_simp(
    stx: Syntax,
    ctx: &Context,
    st: State,
) -> EResult<MacroException, State, Syntax> {
    let m = MacroM::new(ctx, st);
    let r: MResult<Syntax> = (|| {
        // `(#check_simp $t ~> $exp)`
        if !is_of_kind(&stx, CHECK_SIMP.get()) {
            return Err(MacroException::unsupported_syntax());
        }
        let (t, exp) = (arg(&stx, 1), arg(&stx, 3));
        let q = m.quot();
        // `(command|#check_tactic $t ~> $exp by simp)`
        Ok(q.node(
            CHECK_TACTIC.get().clone(),
            vec![
                q.atom("#check_tactic"),
                t,
                q.atom("~>"),
                exp,
                q.atom("by"),
                q_simp(&m),
            ],
        ))
    })();
    m.finish(r)
}

/// `expandCheckSimpFailure`: `#check_simp t !~>` is `#check_tactic_failure t by simp`.
pub fn expand_check_simp_failure(
    stx: Syntax,
    ctx: &Context,
    st: State,
) -> EResult<MacroException, State, Syntax> {
    let m = MacroM::new(ctx, st);
    let r: MResult<Syntax> = (|| {
        // `(#check_simp $t !~>)`
        if !is_of_kind(&stx, CHECK_SIMP_FAILURE.get()) {
            return Err(MacroException::unsupported_syntax());
        }
        let t = arg(&stx, 1);
        let q = m.quot();
        // `(command|#check_tactic_failure $t by simp)`
        Ok(q.node(
            CHECK_TACTIC_FAILURE.get().clone(),
            vec![q.atom("#check_tactic_failure"), t, q.atom("by"), q_simp(&m)],
        ))
    })();
    m.finish(r)
}
