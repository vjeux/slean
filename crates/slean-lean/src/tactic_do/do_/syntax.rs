//! `Lean.Elab.Tactic.Do.Syntax` (`Lean/Elab/Tactic/Do/Syntax.lean`): the `Std.Do` notation's
//! elaborator for Hoare triples `⦃P⦄ x ⦃Q⦄` and the `⇓`/`⇓?` postcondition delaborators.

use crate::m;
use crate::meta::basic::MetaOps;
use crate::tactic_do::util::arg;
use crate::tactic_do_name;
use lean_obj::LString;
use lean_types::init::prelude::{Syntax, SyntaxApi};
use lean_types::lean::core_m::ContextApi as CoreContextApi;
use lean_types::lean::exception::Exception;
use lean_types::lean::expr::{Expr, ExprApi, ExprView};
use lean_types::lean::level::Level;
use lean_types::monad::TermM;
use lean_types::prelude::*;
use lean_types::{List, Option as LOption};

tactic_do_name! {
    KIND_FUN = "Lean.Parser.Term.fun",
    KIND_BASIC_FUN = "Lean.Parser.Term.basicFun",
    KIND_APP = "Lean.Parser.Term.app",
    KIND_GROUP = "group",
    KIND_NULL = "null",
    KIND_NO_THROW = "Std.Do.term_⇓_=>_",
    KIND_MAY_THROW = "Std.Do.term_⇓?_=>_",
    POST_COND_NO_THROW = "Std.Do.PostCond.noThrow",
    POST_COND_MAY_THROW = "Std.Do.PostCond.mayThrow",
    KIND_TRIPLE = "Std.Do.triple",
    KIND_SPRED = "Std.Do.termSpred(_)",
    ASSERTION = "Std.Do.Assertion",
    POST_COND = "Std.Do.PostCond",
    TRIPLE = "Std.Do.Triple",
    POST_SHAPE = "Std.Do.PostShape",
    WP = "Std.Do.WP",
}

/// `withRef ref x` in `TermElabM`: `x` with the core context's reference at `ref` (when it has a
/// position).
fn with_ref_term<R>(m: &mut TermM<'_>, r: &Syntax, f: impl FnOnce(&mut TermM<'_>) -> R) -> R {
    let core_ctx = m.inner().inner().ctx().clone();
    let new_ref = slean_init::core_data::init::prelude::replace_ref(r, core_ctx.r#ref());
    let core_ctx = core_ctx.with_ref(new_ref);
    m.with_inner(|meta| meta.map_inner(|core| core.rebind(&core_ctx)), f)
}

fn konst(n: &lean_types::init::prelude::Name, us: Vec<Level>) -> Expr {
    crate::data::vocab::expr::mk_const(n.clone(), List::from_vec(us))
}

/// What `elabTriple` learns about the program: its levels, monad, value type, the postcondition
/// shape metavariable, the `WP` instance and the elaborated program.
struct ProgInfo {
    u: Level,
    v: Level,
    mon: Expr,
    alpha: Expr,
    ps: Expr,
    inst: Expr,
    x: Expr,
}

/// `elabTriple` (`@[builtin_term_elab triple]`): `⦃P⦄ x ⦃Q⦄` elaborated as `Triple x P Q`, the
/// postcondition shape found first through `WP`'s out-parameter so that `P` and `Q` elaborate
/// against `Assertion ps` and `PostCond α ps`.
pub fn elab_triple(
    m: &mut TermM<'_>,
    stx: &Syntax,
    _expected_type_q: Option<&Expr>,
) -> Result<Expr, Exception> {
    if !slean_init::core_data::init::prelude::syntax_is_of_kind(stx.clone(), KIND_TRIPLE.get()) {
        return crate::tactic::elab::tactic::elab_term::throw_unsupported_syntax();
    }
    let p = arg(stx, 1);
    let x = arg(stx, 3);
    let q = arg(stx, 5);
    let pi = with_ref_term(m, &x, |m| -> Result<ProgInfo, Exception> {
        let x_e =
            crate::elab::term::term_elab_m::elab_term(m, x.clone(), LOption::none(), true, true)?;
        let ty = m.inner_mut().infer_type(x_e.clone())?;
        crate::elab::term::term_elab_m::try_postpone_if_mvar(m, ty.clone())?;
        let ty = m.inner_mut().instantiate_mvars(ty);
        let (mon, alpha) = match crate::data::vocab::expr::consume_mdata(&ty).view() {
            ExprView::App { r#fn, arg } => (r#fn.clone(), arg.clone()),
            _ => {
                return crate::tactic::meta::tactic::util::throw_error(
                    m.inner_mut(),
                    m!(
                        "Type of ",
                        x_e.clone(),
                        " is not a type application: ",
                        ty.clone()
                    ),
                );
            }
        };
        let lu = crate::tactic::calls::get_level(m.inner_mut(), alpha.clone())?;
        let Some(u) = crate::data::vocab::level::dec(&lu).get().cloned() else {
            return crate::tactic::meta::tactic::util::throw_error(
                m.inner_mut(),
                m!("Wrong level 0 ", ty.clone()),
            );
        };
        let lv = crate::tactic::calls::get_level(m.inner_mut(), ty.clone())?;
        let Some(v) = crate::data::vocab::level::dec(&lv).get().cloned() else {
            return crate::tactic::meta::tactic::util::throw_error(
                m.inner_mut(),
                m!("Wrong level 0 ", ty.clone()),
            );
        };
        let ps = crate::tactic::calls::mk_fresh_expr_mvar(
            m.inner_mut(),
            konst(POST_SHAPE.get(), vec![u.clone()]),
            lean_types::lean::metavar_context::MetavarKind::Natural,
            lean_types::init::prelude::Name::anonymous(),
        )?;
        let wp_ty = Expr::app(
            Expr::app(konst(WP.get(), vec![u.clone(), v.clone()]), mon.clone()),
            ps.clone(),
        );
        let inst = crate::tactic::calls::synth_instance(m.inner_mut(), wp_ty)?;
        Ok(ProgInfo {
            u,
            v,
            mon,
            alpha,
            ps,
            inst,
            x: x_e,
        })
    })?;
    let core_ctx = m.inner().inner().ctx().clone();
    let info = slean_init::core_data::init::prelude::source_info_from_ref(core_ctx.r#ref(), false);
    let spred = slean_init::core_data::init::prelude::syntax_node3(
        info.clone(),
        KIND_SPRED.get().clone(),
        Syntax::atom(info.clone(), LString::new("spred(")),
        p,
        Syntax::atom(info, LString::new(")")),
    );
    let p_ty = Expr::app(konst(ASSERTION.get(), vec![pi.u.clone()]), pi.ps.clone());
    let p_e = crate::elab::term::term_elab_m::elab_term(m, spred, LOption::some(p_ty), true, true)?;
    let q_ty = Expr::app(
        Expr::app(konst(POST_COND.get(), vec![pi.u.clone()]), pi.alpha.clone()),
        pi.ps.clone(),
    );
    let q_e = crate::elab::term::term_elab_m::elab_term(m, q, LOption::some(q_ty), true, true)?;
    Ok(crate::data::vocab::expr::mk_app7(
        konst(TRIPLE.get(), vec![pi.u, pi.v]),
        pi.mon,
        pi.ps,
        pi.inst,
        pi.alpha,
        pi.x,
        p_e,
        q_e,
    ))
}

/// `unexpandPostCondNoThrow`/`unexpandPostCondMayThrow`: the delaborated argument `fun xs* => e`
/// shown as `⇓ xs* => e` (`⇓?` for `mayThrow`, `e` unpacked from `spred`), any other argument as
/// the application of the constant.
fn unexpand_post_cond(
    m: &mut lean_types::monad::DelabM<'_>,
    kind: &lean_types::init::prelude::Name,
    arrow: &str,
    konst_name: &lean_types::init::prelude::Name,
) -> Result<lean_types::init::prelude::TSyntax, Exception> {
    use lean_types::init::prelude::{TSyntax, TSyntaxApi};
    let t = crate::pp::delab_basic::with_app_arg(m, crate::pp::delab_basic::delab)?;
    let ts = t.raw().clone();
    let fun_parts =
        if slean_init::core_data::init::prelude::syntax_is_of_kind(ts.clone(), KIND_FUN.get()) {
            let b = arg(&ts, 1);
            if slean_init::core_data::init::prelude::syntax_is_of_kind(
                b.clone(),
                KIND_BASIC_FUN.get(),
            ) && slean_init::core_data::init::prelude::syntax_matches_null(
                arg(&b, 1),
                &lean_obj::Nat::small(0),
            ) {
                Some((arg(&b, 0), arg(&b, 3)))
            } else {
                None
            }
        } else {
            None
        };
    let core_ctx = m.inner().inner().ctx().clone();
    let info = slean_init::core_data::init::prelude::source_info_from_ref(core_ctx.r#ref(), false);
    match fun_parts {
        Some((xs, e)) => {
            let xs: Vec<Syntax> = slean_init::core_data::init::prelude::syntax_get_args(&xs)
                .iter()
                .cloned()
                .collect();
            let e = spred_unpack(m, TSyntax::mk(e));
            let node = |k: &lean_types::init::prelude::Name, args: Vec<Syntax>| {
                Syntax::node(info.clone(), k.clone(), lean_obj::LArray::from_vec(args))
            };
            let stx = slean_init::core_data::init::prelude::syntax_node5(
                info.clone(),
                kind.clone(),
                node(KIND_GROUP.get(), vec![]),
                Syntax::atom(info.clone(), LString::new(arrow)),
                node(KIND_NULL.get(), xs),
                Syntax::atom(info.clone(), LString::new("=>")),
                e.raw().clone(),
            );
            Ok(TSyntax::mk(stx))
        }
        None => {
            let ident = slean_init::core_data::init::meta::defs::mk_ident(konst_name.clone());
            let args = slean_init::core_data::init::prelude::syntax_node1(
                info.clone(),
                KIND_NULL.get().clone(),
                ts,
            );
            Ok(TSyntax::mk(
                slean_init::core_data::init::prelude::syntax_node2(
                    info,
                    KIND_APP.get().clone(),
                    ident.raw().clone(),
                    args,
                ),
            ))
        }
    }
}

/// `unexpandPostCondNoThrow` (`@[builtin_delab PostCond.noThrow]`).
pub fn unexpand_post_cond_no_throw(
    m: &mut lean_types::monad::DelabM<'_>,
) -> Result<lean_types::init::prelude::TSyntax, Exception> {
    unexpand_post_cond(m, KIND_NO_THROW.get(), "⇓", POST_COND_NO_THROW.get())
}

/// `unexpandPostCondMayThrow` (`@[builtin_delab PostCond.mayThrow]`).
pub fn unexpand_post_cond_may_throw(
    m: &mut lean_types::monad::DelabM<'_>,
) -> Result<lean_types::init::prelude::TSyntax, Exception> {
    unexpand_post_cond(m, KIND_MAY_THROW.get(), "⇓?", POST_COND_MAY_THROW.get())
}

pub mod exports {
    use super::*;

    #[lean_obj::builtin_delab(
        "PostCond.noThrow",
        decl = "_private.Lean.Elab.Tactic.Do.Syntax.0.Std.Do.unexpandPostCondNoThrow",
        lean_src = "Lean/Elab/Tactic/Do/Syntax.lean:20"
    )]
    #[lean_obj::lean_export(
        "_private.Lean.Elab.Tactic.Do.Syntax.0.Std.Do.unexpandPostCondNoThrow",
        boxed
    )]
    pub fn unexpand_post_cond_no_throw(
        m: &mut lean_types::monad::DelabM<'_>,
    ) -> Result<lean_types::init::prelude::TSyntax, Exception> {
        crate::tactic_do::util::init();
        super::unexpand_post_cond_no_throw(m)
    }

    #[lean_obj::builtin_delab(
        "PostCond.mayThrow",
        decl = "_private.Lean.Elab.Tactic.Do.Syntax.0.Std.Do.unexpandPostCondMayThrow",
        lean_src = "Lean/Elab/Tactic/Do/Syntax.lean:29"
    )]
    #[lean_obj::lean_export(
        "_private.Lean.Elab.Tactic.Do.Syntax.0.Std.Do.unexpandPostCondMayThrow",
        boxed
    )]
    pub fn unexpand_post_cond_may_throw(
        m: &mut lean_types::monad::DelabM<'_>,
    ) -> Result<lean_types::init::prelude::TSyntax, Exception> {
        crate::tactic_do::util::init();
        super::unexpand_post_cond_may_throw(m)
    }

    #[lean_obj::builtin_term_elab(
        "Std.Do.triple",
        decl = "_private.Lean.Elab.Tactic.Do.Syntax.0.Std.Do.elabTriple",
        lean_src = "Lean/Elab/Tactic/Do/Syntax.lean:37"
    )]
    #[lean_obj::lean_export("_private.Lean.Elab.Tactic.Do.Syntax.0.Std.Do.elabTriple", boxed, red_arg(x0, x2 borrowed, x3 borrowed, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, void), red_arg_boxed)]
    pub fn elab_triple(
        m: &mut TermM<'_>,
        stx: Syntax,
        expected_type_q: &LOption<Expr>,
    ) -> Result<Expr, Exception> {
        crate::tactic_do::util::init();
        super::elab_triple(m, &stx, expected_type_q.get())
    }
}

// ---- `SPred.Notation.unpack` (Std/Do/SPred/Notation/Basic.lean) ----

tactic_do_name! {
    UNPACK_SPRED = "Std.Do.termSpred(_)",
    UNPACK_PAREN = "Lean.Parser.Term.paren",
    UNPACK_ITE = "termIfThenElse",
    UNPACK_FUN = "Lean.Parser.Term.fun",
    UNPACK_BASIC_FUN = "Lean.Parser.Term.basicFun",
    UNPACK_TYPE_ASCRIPTION = "Lean.Parser.Term.typeAscription",
    UNPACK_HYGIENIC_LPAREN = "Lean.Parser.Term.hygienicLParen",
    UNPACK_HYGIENE_INFO = "hygieneInfo",
    UNPACK_NULL = "null",
    UNPACK_NS_NOTATION = "Std.Do.SPred.Notation",
    UNPACK_NS_PRETTY_PRINTER = "Lean.PrettyPrinter",
    UNPACK_NS_PARSER = "Lean.Parser",
    UNPACK_NS_MACRO = "Lean.Macro",
    UNPACK_NS_LEAN = "Lean",
}

/// The quotation context of `unpack`'s results: `SourceInfo.fromRef ref` and the monad's main
/// module and macro scope (the hygiene of `(`'s `hygieneInfo`).
struct UnpackQuot {
    info: lean_types::init::prelude::SourceInfo,
    main_module: lean_types::init::prelude::Name,
    scope: lean_obj::Nat,
}

impl UnpackQuot {
    fn atom(&self, v: &str) -> Syntax {
        Syntax::atom(self.info.clone(), LString::new(v))
    }
    fn node(&self, k: &lean_types::init::prelude::Name, args: Vec<Syntax>) -> Syntax {
        Syntax::node(
            self.info.clone(),
            k.clone(),
            lean_obj::LArray::from_vec(args),
        )
    }
    /// The quotation's `(` (`hygienicLParen`): its `hygieneInfo` identifier carries the
    /// namespaces open at the quotation (`namespace Std.Do`, `open Lean Macro Parser
    /// PrettyPrinter`).
    fn lparen(&self) -> Syntax {
        use lean_types::init::prelude::Preresolved;
        let opens = [
            UNPACK_NS_NOTATION.get(),
            UNPACK_NS_PRETTY_PRINTER.get(),
            UNPACK_NS_PARSER.get(),
            UNPACK_NS_MACRO.get(),
            UNPACK_NS_LEAN.get(),
        ]
        .iter()
        .map(|ns| Preresolved::namespace((*ns).clone()))
        .collect();
        let ident = Syntax::ident(
            self.info.clone(),
            slean_init::core_data::init::prelude::string_to_raw_substring_prime(LString::new("")),
            slean_init::core_data::init::prelude::add_macro_scope(
                self.main_module.clone(),
                lean_types::init::prelude::Name::anonymous(),
                self.scope.clone(),
            ),
            List::from_vec(opens),
        );
        let hyg = self.node(UNPACK_HYGIENE_INFO.get(), vec![ident]);
        self.node(UNPACK_HYGIENIC_LPAREN.get(), vec![self.atom("("), hyg])
    }
}

/// `stx[0]` is the quotation pattern's `(`: a `hygienicLParen` whose `hygieneInfo` is an
/// anonymous identifier.
fn is_hygienic_lparen(stx: &Syntax) -> bool {
    let lp = arg(stx, 0);
    if !slean_init::core_data::init::prelude::syntax_is_of_kind(
        lp.clone(),
        UNPACK_HYGIENIC_LPAREN.get(),
    ) {
        return false;
    }
    let hyg = arg(&lp, 1);
    slean_init::core_data::init::prelude::syntax_is_of_kind(hyg.clone(), UNPACK_HYGIENE_INFO.get())
        && slean_init::core_data::init::prelude::syntax_matches_ident(
            &arg(&hyg, 0),
            &lean_types::init::prelude::Name::anonymous(),
        )
}

fn unpack_go(q: &UnpackQuot, stx: Syntax) -> Syntax {
    if slean_init::core_data::init::prelude::syntax_is_of_kind(stx.clone(), UNPACK_SPRED.get()) {
        // `spred($P) => $P`
        return arg(&stx, 1);
    }
    if slean_init::core_data::init::prelude::syntax_is_of_kind(stx.clone(), UNPACK_PAREN.get()) {
        // `(($P)) => (($(← unpack P)))`
        if !is_hygienic_lparen(&stx) {
            return stx;
        }
        let p = unpack_go(q, arg(&stx, 1));
        return q.node(UNPACK_PAREN.get(), vec![q.lparen(), p, q.atom(")")]);
    }
    if slean_init::core_data::init::prelude::syntax_is_of_kind(stx.clone(), UNPACK_ITE.get()) {
        // `(if $c then $t else $e) => (if $c then $(← unpack t) else $(← unpack e))`
        let c = arg(&stx, 1);
        let t = unpack_go(q, arg(&stx, 3));
        let e = unpack_go(q, arg(&stx, 5));
        return q.node(
            UNPACK_ITE.get(),
            vec![q.atom("if"), c, q.atom("then"), t, q.atom("else"), e],
        );
    }
    if slean_init::core_data::init::prelude::syntax_is_of_kind(stx.clone(), UNPACK_FUN.get()) {
        // `(fun $xs* => $b) => (fun $xs* => $(← unpack b))`
        let b = arg(&stx, 1);
        if !slean_init::core_data::init::prelude::syntax_is_of_kind(
            b.clone(),
            UNPACK_BASIC_FUN.get(),
        ) || !slean_init::core_data::init::prelude::syntax_matches_null(
            arg(&b, 1),
            &lean_obj::Nat::small(0),
        ) {
            return stx;
        }
        let xs: Vec<Syntax> = slean_init::core_data::init::prelude::syntax_get_args(&arg(&b, 0))
            .iter()
            .cloned()
            .collect();
        let body = unpack_go(q, arg(&b, 3));
        let basic = q.node(
            UNPACK_BASIC_FUN.get(),
            vec![
                q.node(UNPACK_NULL.get(), xs),
                q.node(UNPACK_NULL.get(), Vec::new()),
                q.atom("=>"),
                body,
            ],
        );
        return q.node(UNPACK_FUN.get(), vec![q.atom("fun"), basic]);
    }
    if slean_init::core_data::init::prelude::syntax_is_of_kind(
        stx.clone(),
        UNPACK_TYPE_ASCRIPTION.get(),
    ) {
        // `(($P : $t)) => ``(($(← unpack P) : $t))`
        if !is_hygienic_lparen(&stx) {
            return stx;
        }
        let ty = arg(&stx, 3);
        if !slean_init::core_data::init::prelude::syntax_matches_null(
            ty.clone(),
            &lean_obj::Nat::small(1),
        ) {
            return stx;
        }
        let t = arg(&ty, 0);
        let p = unpack_go(q, arg(&stx, 1));
        return q.node(
            UNPACK_TYPE_ASCRIPTION.get(),
            vec![
                q.lparen(),
                p,
                q.atom(":"),
                q.node(UNPACK_NULL.get(), vec![t]),
                q.atom(")"),
            ],
        );
    }
    stx
}

/// `SPred.Notation.unpack t` at `DelabM`: removes an `spred` layer, inverting the macro rules
/// that push `spred` inside parentheses, `fun`, `if` and type ascriptions.
pub fn spred_unpack(
    m: &lean_types::monad::DelabM<'_>,
    t: lean_types::init::prelude::TSyntax,
) -> lean_types::init::prelude::TSyntax {
    use lean_types::init::prelude::TSyntaxApi;
    use lean_types::lean::core_m::ColdApi;
    let ctx = m.inner().inner().ctx();
    let cold = ctx.to_cold();
    let q = UnpackQuot {
        info: slean_init::core_data::init::prelude::source_info_from_ref(ctx.r#ref(), false),
        main_module: cold.quot_context().clone(),
        scope: cold.curr_macro_scope().clone(),
    };
    lean_types::init::prelude::TSyntax::mk(unpack_go(&q, t.raw().clone()))
}
