//! `Lean.Elab.Tactic.FalseOrByContra` (`Lean/Elab/Tactic/FalseOrByContra.lean`):
//! `MVarId.falseOrByContra` and the `false_or_by_contra` tactic.

use crate::meta::basic::{MetaOps, TransparencyMode};
use crate::meta::imports::MetaResult;
use crate::tactic::calls;
use crate::tactic::elab::tactic::basic::lift_meta_tactic1;
use crate::tactic::elab::tactic::elab_term::throw_unsupported_syntax;
use crate::tactic::meta::tactic::apply::apply_const;
use crate::tactic::meta::tactic::intro::{intro1, intro1p};
use crate::tactic::meta::tactic::util::get_type;
use crate::tactic::names;
use crate::tactic::runtime::TacticResult;
use crate::tactic::syntax;
use lean_obj::LeanStatic;
use lean_types::List;
use lean_types::init::prelude::{Name, Syntax};
use lean_types::lean::expr::{ExprView, MVarId};
use lean_types::monad::{MetaM, TacticM};
use lean_types::prelude::*;

static KIND: LeanStatic<Name> = LeanStatic::new();
static NAME_FALSE: LeanStatic<Name> = LeanStatic::new();
static NAME_NOT: LeanStatic<Name> = LeanStatic::new();
static NAME_CLASSICAL_BY_CONTRADICTION: LeanStatic<Name> = LeanStatic::new();
static NAME_DECIDABLE_BY_CONTRADICTION: LeanStatic<Name> = LeanStatic::new();
static NAME_FALSE_ELIM: LeanStatic<Name> = LeanStatic::new();

fn dotted(parts: &[&str]) -> Name {
    parts.iter().fold(names::anonymous(), |n, s| {
        lean_types::init::prelude::Name::str(n, lean_obj::LString::new(s))
    })
}

/// The module's closed terms, built once at initialization.
pub fn init() {
    KIND.set(dotted(&["Lean", "Parser", "Tactic", "falseOrByContra"]));
    NAME_FALSE.set(names::simple("False"));
    NAME_NOT.set(names::simple("Not"));
    NAME_CLASSICAL_BY_CONTRADICTION.set(dotted(&["Classical", "byContradiction"]));
    NAME_DECIDABLE_BY_CONTRADICTION.set(dotted(&["Decidable", "byContradiction"]));
    NAME_FALSE_ELIM.set(dotted(&["False", "elim"]));
}

/// `observing`-free `try some <$> g.applyConst c catch _ => pure none` (MetaM's `try` does not
/// backtrack).
fn try_apply_const(m: &mut MetaM<'_>, g: &MVarId, c: &Name) -> MetaResult<Option<List<MVarId>>> {
    lean_obj::except::try_catch(
        m,
        |m| {
            apply_const(
                m,
                g,
                c,
                &crate::tactic::meta::tactic::apply::default_config(),
            )
            .map(Some)
        },
        |_, _| Ok(None),
    )
}

fn goals(gs: &List<MVarId>) -> Vec<MVarId> {
    gs.iter().cloned().collect()
}

/// `panic! "expected at most one subgoal"`, the action itself.
fn more_than_one(m: &mut MetaM<'_>, line: usize, col: usize) -> MetaResult<Option<MVarId>> {
    let (decl, module) = (
        "Lean.MVarId.falseOrByContra",
        "Lean.Elab.Tactic.FalseOrByContra",
    );
    let msg = "expected at most one subgoal";
    crate::meta::imports::panic_meta(m, decl, module, line, col, msg)
}

/// `g.falseOrByContra useClassical`: the goal turned into `False`, introducing a negated or
/// universally quantified target and, for a proposition, proving it by contradiction.
pub fn false_or_by_contra(
    m: &mut MetaM<'_>,
    g: &MVarId,
    use_classical: Option<bool>,
) -> MetaResult<Option<MVarId>> {
    let ty = get_type(m, g)?;
    let ty = m.with_transparency(TransparencyMode::Reducible, |m| m.whnf(ty))?;
    let is_const = |e: &lean_types::lean::expr::Expr, n: &Name| matches!(e.view(), ExprView::Const { decl_name, .. } if decl_name == n);
    match ty.view() {
        ExprView::Const { decl_name, .. } if decl_name == NAME_FALSE.get() => {
            return Ok(Some(g.clone()));
        }
        ExprView::ForallE { .. } => {
            let (_, g2) = m.with_transparency(TransparencyMode::Default, |m| intro1p(m, g))?;
            return false_or_by_contra(m, &g2, use_classical);
        }
        ExprView::App { r#fn, .. } if is_const(r#fn, NAME_NOT.get()) => {
            let (_, g2) = m.with_transparency(TransparencyMode::Default, |m| intro1p(m, g))?;
            return false_or_by_contra(m, &g2, use_classical);
        }
        _ => {}
    }
    let gs = if calls::is_prop(m, ty.clone())? {
        match use_classical {
            Some(true) => Some(apply_const(
                m,
                g,
                NAME_CLASSICAL_BY_CONTRADICTION.get(),
                &crate::tactic::meta::tactic::apply::default_config(),
            )?),
            Some(false) => try_apply_const(m, g, NAME_DECIDABLE_BY_CONTRADICTION.get())?,
            None => match try_apply_const(m, g, NAME_DECIDABLE_BY_CONTRADICTION.get())? {
                Some(gs) => Some(gs),
                None => Some(apply_const(
                    m,
                    g,
                    NAME_CLASSICAL_BY_CONTRADICTION.get(),
                    &crate::tactic::meta::tactic::apply::default_config(),
                )?),
            },
        }
    } else {
        None
    };
    match gs.as_ref().map(goals) {
        Some(v) if v.is_empty() => Ok(None),
        Some(v) if v.len() == 1 => Ok(Some(intro1(m, &v[0])?.1)),
        Some(_) => more_than_one(m, 61, 16),
        None => {
            let gs = goals(&apply_const(
                m,
                g,
                NAME_FALSE_ELIM.get(),
                &crate::tactic::meta::tactic::apply::default_config(),
            )?);
            match gs.len() {
                0 => Ok(None),
                1 => Ok(Some(gs[0].clone())),
                _ => more_than_one(m, 66, 13),
            }
        }
    }
}

/// `elabFalseOrByContra`: `false_or_by_contra`.
pub fn elab_false_or_by_contra(t: &mut TacticM<'_>, stx: &Syntax) -> TacticResult<()> {
    if !syntax::is_node_of(stx, KIND.get(), 1) {
        return throw_unsupported_syntax();
    }
    lift_meta_tactic1(t, |m, g| false_or_by_contra(m, &g, None))
}

/// Entries for the generated exports (`ports.txt`): Lean's ABI shapes over the functions above.
pub mod exports {
    use super::*;
    use lean_types::{Boxed, BoxedApi, Option as LOption};

    pub fn false_or_by_contra(
        m: &mut MetaM<'_>,
        g: MVarId,
        use_classical: &LOption<Boxed<bool>>,
    ) -> MetaResult<LOption<MVarId>> {
        crate::tactic::init_ports();
        let uc = use_classical.get().map(|b| b.get());
        Ok(match super::false_or_by_contra(m, &g, uc)? {
            Some(g) => LOption::some(g),
            None => LOption::none(),
        })
    }

    #[lean_obj::builtin_tactic(
        "Lean.Parser.Tactic.falseOrByContra",
        decl = "Lean.MVarId.elabFalseOrByContra",
        lean_src = "Lean/Elab/Tactic/FalseOrByContra.lean:62",
        range = "62:0-64:52",
        selection = "62:4-62:23"
    )]
    #[lean_obj::lean_export("Lean.MVarId.elabFalseOrByContra", boxed)]
    pub fn elab_false_or_by_contra(t: &mut TacticM<'_>, stx: Syntax) -> TacticResult<()> {
        crate::tactic::init_ports();
        super::elab_false_or_by_contra(t, &stx)
    }
}
