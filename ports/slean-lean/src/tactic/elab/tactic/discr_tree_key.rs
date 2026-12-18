//! Port of Lean v4.37.0's `Lean.Elab.Tactic.DiscrTreeKey` (Lean/Elab/Tactic/DiscrTreeKey.lean):
//! the discrimination-tree keys `#discr_tree_key` and `#discr_tree_simp_key` print.
//!
//! Not ported yet (the compiled originals run): the two command elaborators (CommandElabM).

use crate::meta::basic::MetaOps;
use crate::meta::imports::MetaResult;
use crate::tactic::syntax;
use lean_obj::closure::Closure;
use lean_obj::{LArray, LeanStatic, Value};
use lean_types::init::prelude::{Name, Syntax};
use lean_types::lean::expr::Expr;
use lean_types::lean::meta::discr_tree::types::Key;
use lean_types::monad::{MetaFamily, MetaM, TermM};
use lean_types::prelude::*;

/// `mkPath e` (no `noIndex` at arguments).
fn mk_path(m: &mut MetaM<'_>, e: Expr) -> MetaResult<LArray<Key>> {
    crate::meta::discr_tree::main::mk_path(m, e, false)
}

/// `mkKey e simp`: the keys of `e`'s conclusion (with `simp`, of its left-hand side as `simp`
/// indexes it, under `simp`'s global configuration).
pub fn mk_key(m: &mut MetaM<'_>, e: &Expr, simp: bool) -> MetaResult<LArray<Key>> {
    let e = e.clone();
    let (_, _, ty) = m.with_transparency(crate::meta::basic::TransparencyMode::Reducible, |m| {
        crate::tactic::calls::forall_meta_telescope_reducing(m, e, None)
    })?;
    let ty = crate::meta::meta_basic::exports::whnf_r(m, ty)?;
    if !simp {
        return mk_path(m, ty);
    }
    let x = Closure::from_monadic_fn_with::<MetaFamily>(vec![ty.into_obj()], 0, |m, c, _| {
        let ty = Expr::cast_ref(&c[0]);
        let r = (|| -> MetaResult<LArray<Key>> {
            if let Some(p) = crate::data::util::recognizers::eq_q(ty).get() {
                return mk_path(m, p.snd().fst().clone());
            }
            if let Some(p) = crate::data::util::recognizers::iff_q(ty).get() {
                return mk_path(m, p.fst().clone());
            }
            if let Some(p) = crate::data::util::recognizers::ne_q(ty).get() {
                let (lhs, rhs) = (p.snd().fst().clone(), p.snd().snd().clone());
                let eq = crate::meta::app_builder::exports::mk_eq(m, lhs, rhs)?;
                return mk_path(m, eq);
            }
            if let Some(p) = crate::data::util::recognizers::not_q(ty).get() {
                return mk_path(m, p.clone());
            }
            mk_path(m, ty.clone())
        })();
        r.map(|k| k.into_obj()).map_err(|e| e.into_obj())
    });
    ::lean_obj::retype_result(
        crate::simp::simp_theorems::exports::with_simp_global_config(m, x.into_obj()),
    )
}

/// `getType t`: the type of the local or global constant `t` names, else of the term `t`.
pub fn get_type(t: &mut TermM<'_>, stx: &Syntax) -> MetaResult<Expr> {
    if slean_init::core_data::init::prelude::syntax_is_ident(stx) {
        let id = slean_init::core_data::init::prelude::syntax_get_id(stx);
        let lctx = t.inner().lctx().clone();
        if let Some(ldecl) =
            crate::data::vocab::local_context::find_from_user_name_q(&lctx, &id).get()
        {
            return Ok(crate::data::vocab::local_context::ty(ldecl));
        }
        let core = t.inner_mut().inner_mut();
        let n = crate::elab::info_tree::main::realize_global_const_no_overload_with_info_entry(
            core,
            stx.clone(),
            lean_types::Option::none(),
        )?;
        {
            use lean_types::lean::linter::deprecated::{DeprecationHint, DeprecationHintApi as _};
            crate::elab::linter::deprecated::check_deprecated_at(
                t.inner_mut(),
                stx,
                &n,
                DeprecationHint::ident(),
            )?;
        }
        return crate::tactic::calls::const_type(t.inner(), &n);
    }
    crate::elab::term::term_elab_m::elab_term(
        t,
        stx.clone(),
        lean_types::Option::none(),
        true,
        true,
    )
}

/// `evalDiscrTreeKeyCmd` / `evalDiscrTreeSimpKeyCmd`: `#discr_tree_key t` and
/// `#discr_tree_simp_key t`, the key of `t`'s type logged as a pattern.
fn eval_key_cmd(
    c: &mut lean_types::monad::CommandM<'_>,
    stx: &Syntax,
    kind: &'static LeanStatic<Name>,
    simp: bool,
) -> MetaResult<()> {
    crate::tactic::elab::deriving::util::cmd::lift_term(
        c,
        vec![stx.clone().into_obj()],
        move |t, caps| {
            let stx = Syntax::cast_ref(&caps[0]);
            if !syntax::is_node_of(stx, kind.get(), 2) {
                return crate::tactic::elab::tactic::elab_term::throw_unsupported_syntax();
            }
            let ty = get_type(t, &syntax::arg(stx, 1))?;
            let keys = mk_key(t.inner_mut(), &ty, simp)?;
            let msg = crate::meta::discr_tree::basic::exports::keys_as_pattern(
                t.inner_mut().inner_mut(),
                keys,
            )?;
            crate::core::rt::log::log_info(t, msg)?;
            Ok(crate::tactic::elab::deriving::util::cmd::unit())
        },
    )
    .map(drop)
}

/// `evalDiscrTreeKeyCmd`.
pub fn eval_discr_tree_key_cmd(
    c: &mut lean_types::monad::CommandM<'_>,
    stx: &Syntax,
) -> MetaResult<()> {
    eval_key_cmd(c, stx, &KIND_KEY_CMD, false)
}

/// `evalDiscrTreeSimpKeyCmd`.
pub fn eval_discr_tree_simp_key_cmd(
    c: &mut lean_types::monad::CommandM<'_>,
    stx: &Syntax,
) -> MetaResult<()> {
    eval_key_cmd(c, stx, &KIND_SIMP_KEY_CMD, true)
}

static KIND_KEY_CMD: LeanStatic<Name> = LeanStatic::new();
static KIND_SIMP_KEY_CMD: LeanStatic<Name> = LeanStatic::new();

/// The module's closed terms, built once at initialization.
pub fn init() {
    KIND_KEY_CMD.set(crate::tactic::elab::deriving::dotted(&[
        "Lean",
        "Parser",
        "discrTreeKeyCmd",
    ]));
    KIND_SIMP_KEY_CMD.set(crate::tactic::elab::deriving::dotted(&[
        "Lean",
        "Parser",
        "discrTreeSimpKeyCmd",
    ]));
}

/// Exported entry points (Lean's ABI shapes; generated exports call these).
pub mod exports {
    use super::*;

    #[lean_obj::builtin_command_elab(
        "Lean.Parser.discrTreeKeyCmd",
        decl = "Lean.Elab.Tactic.DiscrTreeKey.evalDiscrTreeKeyCmd",
        lean_src = "Lean/Elab/Tactic/DiscrTreeKey.lean:49"
    )]
    #[lean_obj::lean_export("Lean.Elab.Tactic.DiscrTreeKey.evalDiscrTreeKeyCmd", boxed)]
    pub fn eval_discr_tree_key_cmd(
        c: &mut lean_types::monad::CommandM<'_>,
        stx: Syntax,
    ) -> MetaResult<()> {
        crate::tactic::init_ports();
        super::eval_discr_tree_key_cmd(c, &stx)
    }

    #[lean_obj::builtin_command_elab(
        "Lean.Parser.discrTreeSimpKeyCmd",
        decl = "Lean.Elab.Tactic.DiscrTreeKey.evalDiscrTreeSimpKeyCmd",
        lean_src = "Lean/Elab/Tactic/DiscrTreeKey.lean:58"
    )]
    #[lean_obj::lean_export("Lean.Elab.Tactic.DiscrTreeKey.evalDiscrTreeSimpKeyCmd", boxed)]
    pub fn eval_discr_tree_simp_key_cmd(
        c: &mut lean_types::monad::CommandM<'_>,
        stx: Syntax,
    ) -> MetaResult<()> {
        crate::tactic::init_ports();
        super::eval_discr_tree_simp_key_cmd(c, &stx)
    }

    #[lean_obj::lean_export(
        "_private.Lean.Elab.Tactic.DiscrTreeKey.0.Lean.Elab.Tactic.DiscrTreeKey.mkKey",
        boxed
    )]
    pub fn mk_key(m: &mut MetaM<'_>, e: Expr, simp: bool) -> MetaResult<LArray<Key>> {
        crate::tactic::init_ports();
        super::mk_key(m, &e, simp)
    }

    #[lean_obj::lean_export(
        "_private.Lean.Elab.Tactic.DiscrTreeKey.0.Lean.Elab.Tactic.DiscrTreeKey.getType",
        boxed
    )]
    pub fn get_type(
        t: &mut TermM<'_>,
        stx: lean_types::init::prelude::TSyntax,
    ) -> MetaResult<Expr> {
        crate::tactic::init_ports();
        super::get_type(t, &Syntax::from_obj(stx.into_obj()))
    }
}
