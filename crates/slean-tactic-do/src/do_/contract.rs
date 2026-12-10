//! `Lean.Elab.Tactic.Do.Contract` (`Lean/Elab/Tactic/Do/Contract.lean`): `def` contracts
//! (`given`/`requires`/`ensures`/`throws` clauses) and the `assert` do-element.
//!
//! Stays compiled: the macros `expandDefContract` and `extractSpecSection` (`MacroM` has no
//! handle), `elabContractEPosts` and `simpOnlyWith` (they run `Meta.simp` with its default
//! `Stats`), and `elabDoAssertion` (a `DoElab`).

use crate::name;
use crate::util::{arg, get_args, is_of_kind, null_kind, set_arg};
use lean_obj::LArray;
use lean_types::List;
use lean_types::init::prelude::{Name, Syntax, SyntaxApi, SyntaxView, TSyntax, TSyntaxApi};
use lean_types::lean::exception::Exception;
use lean_types::lean::expr::Expr;
use lean_types::monad::CommandM;
use lean_types::prelude::*;
use slean_core::m;

name! {
    EXPLICIT_BINDER = "Lean.Parser.Term.explicitBinder",
    DECL_VAL_SIMPLE = "Lean.Parser.Command.declValSimple",
    WHERE_STRUCT_INST = "Lean.Parser.Command.whereStructInst",
    DECL_VAL_EQNS = "Lean.Parser.Command.declValEqns",
    CONTRACT_DECL_VAL = "Lean.Parser.Command.contractDeclVal",
}

/// `stx.isNone`: a missing node or an empty null node.
fn is_none(stx: &Syntax) -> bool {
    match stx.view() {
        SyntaxView::Node { kind, args, .. } => {
            crate::util::name_eq(kind, &null_kind()) && args.is_empty()
        }
        SyntaxView::Missing => true,
        _ => false,
    }
}

/// `stx.matchesNull n`: a null node with `n` arguments.
fn matches_null(stx: &Syntax, n: usize) -> bool {
    matches!(stx.view(), SyntaxView::Node { kind, args, .. }
        if crate::util::name_eq(kind, &null_kind()) && args.len() == n)
}

/// `stx.getAtomVal`.
fn get_atom_val(stx: &Syntax) -> lean_obj::LString {
    match stx.view() {
        SyntaxView::Atom { val, .. } => val.clone(),
        _ => lean_obj::LString::new(""),
    }
}

/// `stx.isIdent`.
fn is_ident(stx: &Syntax) -> bool {
    matches!(stx.view(), SyntaxView::Ident { .. })
}

/// `contractBinderIdents binder`: the identifiers a contract's binder introduces (`(x y : α)`
/// or a bare identifier).
pub fn contract_binder_idents(binder: &Syntax) -> Vec<Syntax> {
    // `(Lean.Parser.Term.bracketedBinderF| ($ids* $[: $_]? $(_annot?)?))`
    if is_of_kind(binder, EXPLICIT_BINDER.get()) {
        let ty = arg(binder, 2);
        if is_none(&ty) || matches_null(&ty, 2) {
            return get_args(&arg(binder, 1))
                .into_iter()
                .filter(is_ident)
                .collect();
        }
    }
    if is_ident(binder) {
        vec![binder.clone()]
    } else {
        Vec::new()
    }
}

/// `whereDeclsPath? v` (private): the path from a `declVal` alternative to its
/// `optional whereDecls` child.
pub fn where_decls_path_q(v: &Syntax) -> Option<Vec<usize>> {
    if is_of_kind(v, DECL_VAL_SIMPLE.get()) {
        Some(vec![3])
    } else if is_of_kind(v, WHERE_STRUCT_INST.get()) {
        Some(vec![2])
    } else if is_of_kind(v, DECL_VAL_EQNS.get()) {
        Some(vec![0, 2])
    } else {
        None
    }
}

/// `getPath s p` (private).
pub fn get_path(s: &Syntax, p: &[usize]) -> Syntax {
    match p.split_first() {
        None => s.clone(),
        Some((i, rest)) => get_path(&arg(s, *i), rest),
    }
}

/// `setPath s p r` (private).
pub fn set_path(s: &Syntax, p: &[usize], r: Syntax) -> Syntax {
    match p.split_first() {
        None => r,
        Some((i, rest)) => set_arg(s, *i, set_path(&arg(s, *i), rest, r)),
    }
}

/// `mkContractNotice val` (private): the marker command carrying a `def`'s contract clauses to
/// `elabContractNotice`.
pub fn mk_contract_notice(val: &Syntax) -> Syntax {
    let mut args = get_args(val);
    args.pop();
    args.push(Syntax::node(
        lean_types::init::prelude::SourceInfo::none(),
        null_kind(),
        LArray::new(),
    ));
    Syntax::node(
        lean_types::init::prelude::SourceInfo::none(),
        CONTRACT_DECL_VAL.get().clone(),
        LArray::from_vec(args),
    )
}

/// `elabContractNotice`: warns about the experimental status of each contract clause the notice
/// carries.
pub fn elab_contract_notice(c: &mut CommandM<'_>, stx: &Syntax) -> Result<(), Exception> {
    let mut groups = get_args(stx);
    groups.pop();
    for group in groups {
        for clause in get_args(&group) {
            let kw = arg(&clause, 0);
            let msg = m!(
                "`",
                lean_calls::lean::message::string_to_message_data(get_atom_val(&kw)),
                "` clause"
            );
            lean_calls::lean::elab::tactic::r#do::contract::warn_intrinsic_experimental_command(
                c, &kw, msg,
            )?;
        }
    }
    Ok(())
}

name! {
    EPOST_SLOT_SET = "Std.WP.EPostSlot.set",
    PROD_FST_BOT = "Lean.Order.Prod.fst_bot",
    PROD_SND_BOT = "Lean.Order.Prod.snd_bot",
    ESTACK_END_BOT_EQ = "Std.WP.EStackEnd.bot_eq",
}

/// `simpOnlyWith names e`: `Meta.simp` on `e` with exactly the lemmas `names`.
pub fn simp_only_with(
    m: &mut lean_types::monad::TermM<'_>,
    names: &[Name],
    e: &Expr,
) -> Result<Expr, Exception> {
    use lean_types::ProdApi;
    use lean_types::lean::meta::tactic::simp::types::ResultApi as SimpResultApi;
    let mut thms =
        lean_calls::lean::meta::tactic::simp::simp_theorems::INST_INHABITED_SIMP_THEOREMS_DEFAULT
            .get()
            .clone();
    for n in names {
        thms = lean_calls::lean::meta::tactic::simp::simp_theorems::add_const(
            m.inner_mut(),
            thms,
            n.clone(),
            true,
            false,
            lean_obj::Nat::small(1000),
        )?;
    }
    let congr = lean_calls::lean::meta::tactic::simp::simp_congr_theorems::get_simp_congr_theorems(
        m.inner_mut().inner_mut(),
    )?;
    let ctx = lean_calls::lean::meta::tactic::simp::types::mk_context(
        m.inner_mut(),
        lean_calls::init::meta_types::INST_INHABITED_CONFIG_DEFAULT
            .get()
            .clone(),
        LArray::from_vec(vec![thms]),
        congr,
        lean_calls::lean::data::options::EMPTY.get().clone(),
    )?;
    let r = lean_calls::lean::meta::tactic::simp::main::simp(
        m.inner_mut(),
        e.clone(),
        ctx,
        LArray::new(),
        lean_types::Option::none(),
        &lean_calls::lean::meta::tactic::simp::types::INST_INHABITED_STATS_DEFAULT
            .get()
            .clone(),
    )?;
    Ok(r.fst().expr().clone())
}

/// `elabContractEPosts`: `contract_eposts% e` elaborated with its `EPostSlot.set` applications
/// unfolded and the projections of `⊥` simplified (`e` itself when nothing unfolds).
pub fn elab_contract_e_posts(
    m: &mut lean_types::monad::TermM<'_>,
    stx: &Syntax,
    expected_type_q: Option<&Expr>,
) -> Result<Expr, Exception> {
    use lean_obj::Value;
    use lean_obj::closure::Closure;
    use lean_types::lean::meta::transform::{TransformStep, TransformStepApi};
    use lean_types::monad::TermFamily;
    use slean_meta::basic::MetaOps;
    lean_calls::lean::elab::term::term_elab_m::try_postpone_if_none_or_m_var(
        m,
        lean_types::Option::from_option(expected_type_q.cloned()),
    )?;
    if let Some(et) = expected_type_q {
        let et = m.inner_mut().instantiate_mvars(et.clone());
        if lean_calls::lean::expr::expr_has_expr_m_var(&et) {
            lean_calls::lean::elab::term::term_elab_m::try_postpone(m)?;
        }
    }
    let (arg1, exp) = (arg(stx, 1), expected_type_q.cloned());
    let k = Closure::from_monadic_fn::<TermFamily>(0, move |m, _| {
        lean_calls::lean::elab::term::term_elab_m::elab_term(
            m,
            arg1.clone(),
            lean_types::Option::from_option(exp.clone()),
            true,
            true,
        )
        .map(Value::into_obj)
        .map_err(Value::into_obj)
    });
    let e: Expr =
        lean_calls::lean::elab::synthetic_m_vars::with_synthesize_imp(m, k.into_obj(), 1)?;
    let e = m.inner_mut().instantiate_mvars(e);
    let pre = Closure::from_monadic_fn::<TermFamily>(1, |_m, _args| {
        Ok(TransformStep::r#continue(lean_types::Option::none()).into_obj())
    });
    let post = Closure::from_monadic_fn::<TermFamily>(1, |m, args| {
        let e = <Expr as Value>::from_obj(args[0].clone());
        if lean_calls::lean::expr::is_app_of(&e, EPOST_SLOT_SET.get()) {
            let r = lean_calls::lean::meta::whnf::unfold_proj_inst_q(m.inner_mut(), e.clone())
                .map_err(Value::into_obj)?;
            if let Some(e2) = r.get() {
                return Ok(TransformStep::visit(e2.clone()).into_obj());
            }
        }
        Ok(TransformStep::r#continue(lean_types::Option::none()).into_obj())
    });
    let e2 = lean_calls::lean::elab::tactic::r#do::contract::transform_term_contract(
        m,
        e.clone(),
        pre.into_obj(),
        post.into_obj(),
        false,
        false,
    )?;
    if lean_calls::lean::expr::eqv(&e2, &e) {
        return Ok(e);
    }
    simp_only_with(
        m,
        &[
            PROD_FST_BOT.get().clone(),
            PROD_SND_BOT.get().clone(),
            ESTACK_END_BOT_EQ.get().clone(),
        ],
        &e2,
    )
}

crate::name! {
    KIND_DO_ASSERTION = "Lean.Parser.Term.doAssertion",
    KIND_BASIC_FUN = "Lean.Parser.Term.basicFun",
    KIND_FUN = "Lean.Parser.Term.fun",
    KIND_OPEN = "Lean.Parser.Term.open",
    KIND_OPEN_SCOPED = "Lean.Parser.Command.openScoped",
    KIND_APP = "Lean.Parser.Term.app",
    KIND_NULL_K = "null",
    NS_STD_WP = "Std.WP",
    NS_LEAN_ORDER = "Lean.Order",
    ASSERT_GADGET = "Std.WP.Gadget.assertGadget",
}

/// `elabDoAssertion`: the `assert p` (or `assert fun x => p`) `do` element, elaborated to the
/// `vcgen` gadget `Gadget.assertGadget p` at `m PUnit`, with `Std.WP`'s instances and
/// `Lean.Order`'s notation in scope.
pub fn elab_do_assertion(
    m: &mut lean_types::monad::DoElabM<'_>,
    stx: &lean_types::init::prelude::Syntax,
    dec: lean_types::lean::elab::r#do::basic::DoElemCont,
) -> Result<Expr, lean_types::lean::exception::Exception> {
    use lean_types::init::prelude::{Syntax, SyntaxApi};
    use lean_types::lean::core_m::{ColdApi as CoreColdApi, ContextApi as CoreContextApi};
    use slean_core::m;
    let tk = crate::util::arg(stx, 0);
    if !crate::util::is_of_kind(stx, KIND_DO_ASSERTION.get()) {
        return slean_tactic::elab::tactic::elab_term::throw_unsupported_syntax();
    }
    let p = crate::util::arg(stx, 1);
    let core_ctx = m.inner().inner().inner().ctx().clone();
    let as_ = if crate::util::is_of_kind(&p, KIND_BASIC_FUN.get()) {
        let info = lean_calls::init::prelude::from_ref(core_ctx.r#ref(), false);
        Syntax::node(
            info.clone(),
            KIND_FUN.get().clone(),
            lean_obj::LArray::from_vec(vec![Syntax::atom(info, lean_obj::LString::new("fun")), p]),
        )
    } else {
        p
    };
    let env = {
        use slean_meta::basic::MetaOps;
        m.inner().inner().env().clone()
    };
    if !lean_calls::lean::environment::contains(env, ASSERT_GADGET.get().clone(), true) {
        return lean_calls::lean::elab::tactic::r#do::contract::throw_error_at_do(
            m,
            &tk,
            m!(
                "the `assert` element elaborates to a `vcgen` gadget; add `import Std.WP` to use it."
            ),
        );
    }
    lean_calls::lean::elab::tactic::r#do::contract::warn_intrinsic_experimental_do(
        m,
        &tk,
        m!("`assert` element"),
    )?;
    let dec = lean_calls::lean::elab::r#do::basic::ensure_unit_at(m, dec, &tk)?;
    // `open scoped Std.WP Lean.Order in $(mkCIdent ``Gadget.assertGadget) $as`
    let core_ctx = m.inner().inner().inner().ctx().clone();
    let info = lean_calls::init::prelude::from_ref(core_ctx.r#ref(), false);
    let atom = |s: &str| Syntax::atom(info.clone(), lean_obj::LString::new(s));
    let node = |k: &Name, a: Vec<Syntax>| {
        Syntax::node(info.clone(), k.clone(), lean_obj::LArray::from_vec(a))
    };
    let ns_ident = |s: &str, n: &Name| {
        Syntax::ident(
            info.clone(),
            lean_calls::init::prelude::to_raw_substring_prime(lean_obj::LString::new(s)),
            lean_calls::init::prelude::lean_add_macro_scope(
                core_ctx.to_cold().quot_context().clone(),
                n.clone(),
                core_ctx.to_cold().curr_macro_scope().clone(),
            ),
            List::from_vec(vec![lean_types::init::prelude::Preresolved::namespace(
                n.clone(),
            )]),
        )
    };
    let opened = node(
        KIND_OPEN_SCOPED.get(),
        vec![
            atom("scoped"),
            node(
                KIND_NULL_K.get(),
                vec![
                    ns_ident("Std.WP", NS_STD_WP.get()),
                    ns_ident("Lean.Order", NS_LEAN_ORDER.get()),
                ],
            ),
        ],
    );
    let app = node(
        KIND_APP.get(),
        vec![
            {
                use lean_types::init::prelude::TSyntaxApi;
                lean_calls::init::meta::defs::mk_c_ident(ASSERT_GADGET.get().clone())
                    .raw()
                    .clone()
            },
            node(KIND_NULL_K.get(), vec![as_]),
        ],
    );
    let term = node(KIND_OPEN.get(), vec![atom("open"), opened, atom("in"), app]);
    let unit = lean_calls::lean::elab::r#do::basic::mk_p_unit(m)?;
    let ty = lean_calls::lean::elab::r#do::basic::mk_monad_app(m, unit)?;
    let e = lean_calls::lean::elab::term::term_elab_m::elab_term_ensuring_type(
        m.inner_mut(),
        term,
        lean_types::Option::some(ty),
        true,
        true,
        lean_types::Option::none(),
    )?;
    lean_calls::lean::elab::r#do::basic::mk_bind_unless_pure(m, dec, e)
}

/// The generated entries' signatures (ports.txt, src/gen/exports.rs).
pub mod exports {
    use super::*;

    pub fn simp_only_with(
        m: &mut lean_types::monad::TermM<'_>,
        names: &LArray<Name>,
        e: Expr,
    ) -> Result<Expr, Exception> {
        crate::util::init();
        let names: Vec<Name> = names.iter().cloned().collect();
        super::simp_only_with(m, &names, &e)
    }

    pub fn elab_contract_e_posts(
        m: &mut lean_types::monad::TermM<'_>,
        stx: &Syntax,
        expected_type_q: lean_types::Option<Expr>,
    ) -> Result<Expr, Exception> {
        crate::util::init();
        super::elab_contract_e_posts(m, stx, expected_type_q.get())
    }

    pub fn elab_do_assertion(
        m: &mut lean_types::monad::DoElabM<'_>,
        stx: lean_types::init::prelude::TSyntax,
        dec: lean_types::lean::elab::r#do::basic::DoElemCont,
    ) -> Result<Expr, lean_types::lean::exception::Exception> {
        use lean_types::init::prelude::TSyntaxApi;
        crate::util::init();
        super::elab_do_assertion(m, stx.raw(), dec)
    }

    pub fn contract_binder_idents(binder: Syntax) -> LArray<TSyntax> {
        LArray::from_vec(
            super::contract_binder_idents(&binder)
                .into_iter()
                .map(TSyntax::mk)
                .collect::<Vec<_>>(),
        )
    }

    pub fn where_decls_path_q(v: Syntax) -> lean_types::Option<lean_types::List<lean_obj::Nat>> {
        lean_types::Option::from_option(
            super::where_decls_path_q(&v).map(|p| {
                lean_types::List::from_vec(p.into_iter().map(lean_obj::Nat::small).collect())
            }),
        )
    }

    pub fn get_path(s: Syntax, p: &lean_types::List<lean_obj::Nat>) -> Syntax {
        let p: Vec<usize> = p
            .iter()
            .map(|n| n.to_small().unwrap_or(usize::MAX))
            .collect();
        super::get_path(&s, &p)
    }

    pub fn set_path(s: Syntax, p: &lean_types::List<lean_obj::Nat>, r: &Syntax) -> Syntax {
        let p: Vec<usize> = p
            .iter()
            .map(|n| n.to_small().unwrap_or(usize::MAX))
            .collect();
        super::set_path(&s, &p, r.clone())
    }

    pub fn mk_contract_notice(val: &Syntax) -> Syntax {
        super::mk_contract_notice(val)
    }

    pub fn elab_contract_notice(c: &mut CommandM<'_>, stx: &Syntax) -> Result<(), Exception> {
        crate::util::init();
        super::elab_contract_notice(c, stx)
    }
}
