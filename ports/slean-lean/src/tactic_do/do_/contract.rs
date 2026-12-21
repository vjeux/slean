//! `Lean.Elab.Tactic.Do.Contract` (`Lean/Elab/Tactic/Do/Contract.lean`): `def` contracts
//! (`given`/`requires`/`ensures`/`throws` clauses) and the `assert` do-element.
//!
//! Stays compiled: the macros `expandDefContract` and `extractSpecSection` (`MacroM` has no
//! handle), `elabContractEPosts` and `simpOnlyWith` (they run `Meta.simp` with its default
//! `Stats`), and `elabDoAssertion` (a `DoElab`).

use crate::m;
use crate::tactic_do::util::{arg, get_args, is_of_kind, null_kind, set_arg};
use crate::tactic_do_name;
use lean_obj::LArray;
use lean_types::List;
use lean_types::init::prelude::{Name, Syntax, SyntaxApi, SyntaxView, TSyntax, TSyntaxApi};
use lean_types::lean::exception::Exception;
use lean_types::lean::expr::Expr;
use lean_types::monad::CommandM;
use lean_types::prelude::*;

tactic_do_name! {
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
            crate::tactic_do::util::name_eq(kind, &null_kind()) && args.is_empty()
        }
        SyntaxView::Missing => true,
        _ => false,
    }
}

/// `stx.matchesNull n`: a null node with `n` arguments.
fn matches_null(stx: &Syntax, n: usize) -> bool {
    matches!(stx.view(), SyntaxView::Node { kind, args, .. }
        if crate::tactic_do::util::name_eq(kind, &null_kind()) && args.len() == n)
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
                crate::data::vocab::message_format::string_to_message_data_port(get_atom_val(&kw)),
                "` clause"
            );
            warn_intrinsic_experimental(c, &kw, msg)?;
        }
    }
    Ok(())
}

tactic_do_name! {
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
        crate::lean_globals::lean::meta::tactic::simp::simp_theorems::INST_INHABITED_SIMP_THEOREMS_DEFAULT
            .get()
            .clone();
    for n in names {
        thms = crate::simp::simp_theorems::exports::add_const(
            m.inner_mut(),
            thms,
            n.clone(),
            true,
            false,
            lean_obj::Nat::small(1000),
        )?;
    }
    let congr = crate::simp::simp_congr_theorems::exports::get_simp_congr_theorems_core(
        m.inner_mut().inner_mut(),
    )?;
    let ctx = crate::simp::types::exports::mk_context(
        m.inner_mut(),
        slean_init::lean_globals::init::meta_types::INST_INHABITED_CONFIG_DEFAULT
            .get()
            .clone(),
        LArray::from_vec(vec![thms]),
        congr,
        crate::lean_globals::lean::data::options::EMPTY
            .get()
            .clone(),
    )?;
    let r = crate::simp::main::exports::meta_simp(
        m.inner_mut(),
        e.clone(),
        ctx,
        LArray::new(),
        lean_types::Option::none(),
        &crate::lean_globals::lean::meta::tactic::simp::types::INST_INHABITED_STATS_DEFAULT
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
    use crate::meta::basic::MetaOps;
    use lean_obj::Value;
    use lean_obj::closure::Closure;
    use lean_types::monad::TermFamily;
    crate::elab::term::term_elab_m::try_postpone_if_none_or_mvar(
        m,
        lean_types::Option::from_option(expected_type_q.cloned()),
    )?;
    if let Some(et) = expected_type_q {
        let et = m.inner_mut().instantiate_mvars(et.clone());
        if crate::data::vocab::expr::has_expr_mvar(&et) {
            crate::elab::term::term_elab_m::try_postpone(m)?;
        }
    }
    let (arg1, exp) = (arg(stx, 1), expected_type_q.cloned());
    let k = Closure::from_monadic_fn_local::<TermFamily>(0, move |m, _| {
        crate::elab::term::term_elab_m::elab_term(
            m,
            arg1.clone(),
            lean_types::Option::from_option(exp.clone()),
            true,
            true,
        )
        .map(Value::into_obj)
        .map_err(Value::into_obj)
    });
    let e: Expr = ::lean_obj::retype(crate::elab::synthetic_m_vars::with_synthesize_imp(
        m,
        k.into_obj(),
        lean_types::lean::elab::synthetic_m_vars::PostponeBehavior::from_repr(1),
    )?);
    let e = m.inner_mut().instantiate_mvars(e);
    // `Meta.transform e (post := …)`: MetaM's transform (the post step reads only MetaM).
    let e2 = crate::meta::transform::transform(
        m.inner_mut(),
        &e,
        &mut crate::meta::transform::meta_continue,
        &mut |m, e| {
            if crate::data::vocab::expr::is_app_of(e, EPOST_SLOT_SET.get()) {
                let r = crate::meta::whnf::exports::unfold_proj_inst_q(m, e.clone())?;
                if let Some(e2) = r.get() {
                    return Ok(crate::meta::transform::Step::Visit(e2.clone()));
                }
            }
            Ok(crate::meta::transform::Step::Continue(None))
        },
        false,
        false,
    )?;
    if slean_leanobj::expr_eq::expr_eqv(&e2, &e) {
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

crate::tactic_do_name! {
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
    use crate::m;
    use lean_types::init::prelude::{Syntax, SyntaxApi};
    use lean_types::lean::core_m::{ColdApi as CoreColdApi, ContextApi as CoreContextApi};
    let tk = crate::tactic_do::util::arg(stx, 0);
    if !crate::tactic_do::util::is_of_kind(stx, KIND_DO_ASSERTION.get()) {
        return crate::tactic::elab::tactic::elab_term::throw_unsupported_syntax();
    }
    let p = crate::tactic_do::util::arg(stx, 1);
    let core_ctx = m.inner().inner().inner().ctx().clone();
    let as_ = if crate::tactic_do::util::is_of_kind(&p, KIND_BASIC_FUN.get()) {
        let info =
            slean_init::core_data::init::prelude::source_info_from_ref(core_ctx.r#ref(), false);
        Syntax::node(
            info.clone(),
            KIND_FUN.get().clone(),
            lean_obj::LArray::from_vec(vec![Syntax::atom(info, lean_obj::LString::new("fun")), p]),
        )
    } else {
        p
    };
    let env = {
        use crate::meta::basic::MetaOps;
        m.inner().inner().env().clone()
    };
    if !crate::env::environment::contains(env, ASSERT_GADGET.get().clone(), true) {
        return crate::core::rt::monad_env::throw_error_at(
            m.inner_mut(),
            &tk,
            m!(
                "the `assert` element elaborates to a `vcgen` gadget; add `import Std.WP` to use it."
            ),
        );
    }
    warn_intrinsic_experimental(m, &tk, m!("`assert` element"))?;
    let dec = crate::elab_decl::do_::basic::do_elem_cont_ensure_unit_at(m, dec, &tk)?;
    // `open scoped Std.WP Lean.Order in $(mkCIdent ``Gadget.assertGadget) $as`
    let core_ctx = m.inner().inner().inner().ctx().clone();
    let info = slean_init::core_data::init::prelude::source_info_from_ref(core_ctx.r#ref(), false);
    let atom = |s: &str| Syntax::atom(info.clone(), lean_obj::LString::new(s));
    let node = |k: &Name, a: Vec<Syntax>| {
        Syntax::node(info.clone(), k.clone(), lean_obj::LArray::from_vec(a))
    };
    let ns_ident = |s: &str, n: &Name| {
        Syntax::ident(
            info.clone(),
            slean_init::core_data::init::prelude::string_to_raw_substring_prime(
                lean_obj::LString::new(s),
            ),
            slean_init::core_data::init::prelude::add_macro_scope(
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
                slean_init::core_data::init::meta::defs::mk_c_ident(ASSERT_GADGET.get().clone())
                    .raw()
                    .clone()
            },
            node(KIND_NULL_K.get(), vec![as_]),
        ],
    );
    let term = node(KIND_OPEN.get(), vec![atom("open"), opened, atom("in"), app]);
    let unit = crate::elab_decl::do_::basic::mk_p_unit(m)?;
    let ty = crate::elab_decl::do_::basic::mk_monad_app(m, unit)?;
    let e = crate::elab::term::term_elab_m::elab_term_ensuring_type(
        m.inner_mut(),
        term,
        lean_types::Option::some(ty),
        true,
        true,
        lean_types::Option::none(),
    )?;
    crate::elab_decl::do_::basic::do_elem_cont_mk_bind_unless_pure(m, dec, e)
}

crate::tactic_do_name! {
    NAME_SPEC_SECTION = "spec",
}

/// `extractSpecSection v` (`MacroM`): the tactics of a `where finally | spec => tacs` section of a
/// `declVal` alternative and the `declVal` with that section removed; `Err` carries the macro
/// exception for a duplicate `spec` section.
pub fn extract_spec_section(
    v: Syntax,
    macro_ctx: &lean_types::init::prelude::Context,
) -> Result<(Option<Syntax>, Syntax), lean_types::init::prelude::Exception> {
    use lean_types::init::prelude::{
        ContextApi as MacroContextApi, Exception as MacroException, ExceptionApi,
    };
    let Some(path) = where_decls_path_q(&v) else {
        return Ok((None, v));
    };
    let opt_wd = get_path(&v, &path);
    if is_none(&opt_wd) {
        return Ok((None, v));
    }
    let n = lean_obj::Nat::small;
    let wd = slean_init::core_data::init::prelude::syntax_get_arg(&opt_wd, &n(0));
    let opt_wf = slean_init::core_data::init::prelude::syntax_get_arg(&wd, &n(2));
    if is_none(&opt_wf) {
        return Ok((None, v));
    }
    let wf = slean_init::core_data::init::prelude::syntax_get_arg(&opt_wf, &n(0));
    let (specs, others): (Vec<Syntax>, Vec<Syntax>) =
        slean_init::core_data::init::prelude::syntax_get_args(
            &slean_init::core_data::init::prelude::syntax_get_arg(&wf, &n(2)),
        )
        .iter()
        .cloned()
        .partition(|s| {
            let id = slean_init::core_data::init::meta::defs::tsyntax_get_id(
                &lean_types::init::prelude::TSyntax::mk(
                    slean_init::core_data::init::prelude::syntax_get_arg(s, &n(1)),
                ),
            );
            crate::tactic_do::util::name_eq(
                &slean_init::core_data::init::prelude::name_erase_macro_scopes(&id),
                NAME_SPEC_SECTION.get(),
            )
        });
    if specs.is_empty() {
        return Ok((None, v));
    }
    if specs.len() > 1 {
        // `Macro.throwErrorAt specs[1] …`: the error at `specs[1]` (`withRef`'s `replaceRef`).
        let r = slean_init::core_data::init::prelude::replace_ref(&specs[1], macro_ctx.r#ref());
        return Err(MacroException::error(
            r,
            lean_obj::LString::new("duplicate `spec` section"),
        ));
    }
    let wf2 = slean_init::core_data::init::syntax::syntax_set_arg(
        wf,
        &n(2),
        slean_init::core_data::init::prelude::mk_null_node(lean_obj::LArray::from_vec(others)),
    );
    let wd2 = slean_init::core_data::init::syntax::syntax_set_arg(
        wd,
        &n(2),
        slean_init::core_data::init::prelude::mk_null_node(lean_obj::LArray::from_vec(vec![wf2])),
    );
    let v2 = set_path(
        &v,
        &path,
        slean_init::core_data::init::prelude::mk_null_node(lean_obj::LArray::from_vec(vec![wd2])),
    );
    Ok((
        Some(slean_init::core_data::init::prelude::syntax_get_arg(
            &specs[0],
            &n(3),
        )),
        v2,
    ))
}

crate::tactic_do_name! {
    KIND_DEFINITION = "Lean.Parser.Command.definition",
    KIND_CONTRACT_DECL_VAL = "Lean.Parser.Command.contractDeclVal",
    KIND_REQUIRES_CLAUSE = "Lean.Parser.Command.requiresClause",
    KIND_ENSURES_CLAUSE = "Lean.Parser.Command.ensuresClause",
    KIND_THROWS_CLAUSE = "Lean.Parser.Command.throwsClause",
    KIND_BASIC_FUN_C = "Lean.Parser.Term.basicFun",
    KIND_FUN_C = "Lean.Parser.Term.fun",
    KIND_APP_C = "Lean.Parser.Term.app",
    KIND_PAREN_C = "Lean.Parser.Term.paren",
    KIND_HYGIENIC_LPAREN = "Lean.Parser.Term.hygienicLParen",
    KIND_HYGIENE_INFO = "hygieneInfo",
    KIND_HOLE_C = "Lean.Parser.Term.hole",
    KIND_TOP = "Lean.Order.term⊤",
    KIND_BOT = "Lean.Order.term⊥",
    KIND_CONTRACT_E_POSTS = "Lean.Parser.Term.contractEPosts",
    KIND_TRIPLE_EXCEPT_POST = "Std.WP.tripleExceptPost",
    KIND_TACTIC_SKIP = "Lean.Parser.Tactic.skip",
    KIND_TACTIC_PAREN_C = "Lean.Parser.Tactic.paren",
    KIND_CMD_IN = "Lean.Parser.Command.in",
    KIND_CMD_OPEN = "Lean.Parser.Command.open",
    KIND_CMD_OPEN_SCOPED = "Lean.Parser.Command.openScoped",
    KIND_CMD_DECLARATION = "Lean.Parser.Command.declaration",
    KIND_CMD_DECL_MODIFIERS = "Lean.Parser.Command.declModifiers",
    KIND_ATTRIBUTES = "Lean.Parser.Term.attributes",
    KIND_ATTR_INSTANCE = "Lean.Parser.Term.attrInstance",
    KIND_ATTR_KIND = "Lean.Parser.Term.attrKind",
    KIND_ATTR_SPEC = "Lean.Parser.Attr.spec",
    KIND_CMD_THEOREM = "Lean.Parser.Command.theorem",
    KIND_CMD_DECL_ID = "Lean.Parser.Command.declId",
    KIND_CMD_DECL_SIG = "Lean.Parser.Command.declSig",
    KIND_TYPE_SPEC = "Lean.Parser.Term.typeSpec",
    KIND_DECL_VAL_SIMPLE = "Lean.Parser.Command.declValSimple",
    KIND_BY_TACTIC_C = "Lean.Parser.Term.byTactic",
    KIND_TACTIC_SEQ_C = "Lean.Parser.Tactic.tacticSeq",
    KIND_TACTIC_SEQ1_INDENTED_C = "Lean.Parser.Tactic.tacticSeq1Indented",
    KIND_TACTIC_VCGEN_C = "Lean.Parser.Tactic.vcgen",
    KIND_OPT_CONFIG_C = "Lean.Parser.Tactic.optConfig",
    KIND_SIMP_LEMMA = "Lean.Parser.Tactic.simpLemma",
    KIND_VCGEN_DISCHARGE_GRIND = "Lean.Parser.Tactic.vcgenDischargeGrind",
    KIND_GRIND_PAREN = "Lean.Parser.Tactic.Grind.paren",
    KIND_GRIND_SEQ_C = "Lean.Parser.Tactic.Grind.grindSeq",
    KIND_GRIND_SEQ1_INDENTED = "Lean.Parser.Tactic.Grind.grindSeq1Indented",
    KIND_GRIND_STEP = "Lean.Parser.Tactic.Grind.grindStep",
    KIND_GRIND_TRY = "Lean.Parser.Tactic.Grind.grindTry_",
    KIND_GRIND_FINISH = "Lean.Parser.Tactic.Grind.finish",
    KIND_TACTIC_FIRST = "Lean.Parser.Tactic.first",
    KIND_GROUP_C = "group",
    KIND_TACTIC_DONE = "Lean.Parser.Tactic.done",
    KIND_TACTIC_FAIL = "Lean.Parser.Tactic.fail",
    KIND_TERMINATION_SUFFIX = "Lean.Parser.Termination.suffix",
    KIND_NULL_C = "null",
    NAME_STD_WP_TRIPLE = "Std.WP.Triple",
    NAME_EPOST_SLOT_SET = "Std.WP.EPostSlot.set",
    NAME_SPEC_SUFFIX = "spec",
    NAME_NS_STD_WP = "Std.WP",
    NAME_NS_LEAN_ORDER = "Lean.Order",
    NAME_NS_LEAN_ELAB_TACTIC_DO = "Lean.Elab.Tactic.Do",
    NAME_NS_LEAN_PARSER_COMMAND = "Lean.Parser.Command",
    NAME_NS_LEAN = "Lean",
}

/// The `MacroM` quotation context: `getRef`'s source info and identifiers with the context's
/// main module and macro scope.
struct MacroQuot<'c> {
    info: lean_types::init::prelude::SourceInfo,
    ctx: &'c lean_types::init::prelude::Context,
}

impl<'c> MacroQuot<'c> {
    fn new(ctx: &'c lean_types::init::prelude::Context, r: &Syntax) -> MacroQuot<'c> {
        MacroQuot {
            info: slean_init::core_data::init::prelude::source_info_from_ref(r, false),
            ctx,
        }
    }
    fn atom(&self, v: &str) -> Syntax {
        Syntax::atom(self.info.clone(), lean_obj::LString::new(v))
    }
    fn node(&self, k: &Name, args: Vec<Syntax>) -> Syntax {
        Syntax::node(
            self.info.clone(),
            k.clone(),
            lean_obj::LArray::from_vec(args),
        )
    }
    fn null(&self, args: Vec<Syntax>) -> Syntax {
        self.node(KIND_NULL_C.get(), args)
    }
    fn ident(
        &self,
        raw: &str,
        n: &Name,
        pre: Vec<lean_types::init::prelude::Preresolved>,
    ) -> Syntax {
        use lean_types::init::prelude::ContextApi as MacroContextApi;
        Syntax::ident(
            self.info.clone(),
            slean_init::core_data::init::prelude::string_to_raw_substring_prime(
                lean_obj::LString::new(raw),
            ),
            slean_init::core_data::init::prelude::add_macro_scope(
                self.ctx.quot_context().clone(),
                n.clone(),
                self.ctx.curr_macro_scope().clone(),
            ),
            lean_types::List::from_vec(pre),
        )
    }
    /// `fun $f:basicFun`.
    fn fun_basic(&self, f: Syntax) -> Syntax {
        self.node(KIND_FUN_C.get(), vec![self.atom("fun"), f])
    }
}

/// `expandDefContract stx` (the `def … given … requires … ensures … throws …` macro): the plain
/// `def` plus the `vcgen`-proved `@[spec] theorem f.spec`, after the contract notice.
pub fn expand_def_contract(
    stx: &Syntax,
    ctx: &lean_types::init::prelude::Context,
    st: lean_types::init::prelude::State,
) -> (
    Result<Syntax, lean_types::init::prelude::Exception>,
    lean_types::init::prelude::State,
) {
    use lean_types::init::prelude::{
        ContextApi as MacroContextApi, Exception as MacroException, ExceptionApi, Preresolved,
        PreresolvedApi, ResultView as EResultView,
    };
    let n = lean_obj::Nat::small;
    let arg = |s: &Syntax, i: usize| slean_init::core_data::init::prelude::syntax_get_arg(s, &n(i));
    let unsupported = || MacroException::unsupported_syntax();
    let decl = arg(stx, 1);
    if !slean_init::core_data::init::prelude::syntax_is_of_kind(decl.clone(), KIND_DEFINITION.get())
    {
        return (Err(unsupported()), st);
    }
    let val = arg(&decl, 3);
    if !slean_init::core_data::init::prelude::syntax_is_of_kind(
        val.clone(),
        KIND_CONTRACT_DECL_VAL.get(),
    ) {
        return (Err(unsupported()), st);
    }
    let given = arg(&val, 0);
    let requires = arg(&val, 1);
    let ensures = arg(&val, 2);
    let throws = arg(&val, 3);
    if is_none(&given)
        && is_none(&requires)
        && is_none(&ensures)
        && slean_init::core_data::init::prelude::syntax_get_num_args(&throws).to_small() == Some(0)
    {
        return (Err(unsupported()), st);
    }
    let (spec_step_q, stripped_val) = match extract_spec_section(arg(&val, 4), ctx) {
        Ok(r) => r,
        Err(e) => return (Err(e), st),
    };
    let clean_declaration = slean_init::core_data::init::syntax::syntax_set_arg(
        stx.clone(),
        &n(1),
        slean_init::core_data::init::syntax::syntax_set_arg(decl.clone(), &n(3), stripped_val),
    );
    let r = slean_init::core_data::init::prelude::macro_has_decl(
        NAME_STD_WP_TRIPLE.get().clone(),
        ctx,
        st,
    );
    let (has, st) = match r.view() {
        EResultView::Ok { a0, a1 } => (a0.get(), a1.clone()),
        EResultView::Error { a0, a1 } => return (Err(a0.clone()), a1.clone()),
        _ => unreachable!(),
    };
    if !has {
        let at = if !is_none(&given) {
            given.clone()
        } else if !is_none(&requires) {
            requires.clone()
        } else if !is_none(&ensures) {
            ensures.clone()
        } else {
            throws.clone()
        };
        let r = slean_init::core_data::init::prelude::replace_ref(&at, ctx.r#ref());
        return (
            Err(MacroException::error(
                r,
                lean_obj::LString::new(
                    "`given`/`requires`/`ensures`/`throws` contracts elaborate to a `vcgen`-proved specification theorem; add `import Std.WP` to use them.",
                ),
            )),
            st,
        );
    }
    let sig = arg(&decl, 2);
    let f_id = arg(&arg(&decl, 1), 0);
    let f_name = slean_init::core_data::init::meta::defs::tsyntax_get_id(
        &lean_types::init::prelude::TSyntax::mk(f_id.clone()),
    );
    let spec_id = slean_init::core_data::init::meta::defs::mk_ident_from(
        &f_id,
        slean_init::core_data::init::prelude::name_append(
            f_name.clone(),
            NAME_SPEC_SUFFIX.get().clone(),
        ),
        false,
    )
    .raw()
    .clone();
    let sig_binders: Vec<Syntax> =
        slean_init::core_data::init::prelude::syntax_get_args(&arg(&sig, 0))
            .iter()
            .cloned()
            .collect();
    let given_binders: Vec<Syntax> = if is_none(&given) {
        Vec::new()
    } else {
        slean_init::core_data::init::prelude::syntax_get_args(&arg(&arg(&given, 0), 1))
            .iter()
            .cloned()
            .collect()
    };
    let mut binders = sig_binders.clone();
    binders.extend(given_binders);
    let args: Vec<Syntax> = sig_binders
        .iter()
        .flat_map(contract_binder_idents)
        .collect();
    let q = MacroQuot::new(ctx, ctx.r#ref());
    let top = |q: &MacroQuot<'_>| q.node(KIND_TOP.get(), vec![q.atom("⊤")]);
    let pre = if is_none(&requires) {
        top(&q)
    } else {
        let c = arg(&requires, 0);
        if !slean_init::core_data::init::prelude::syntax_is_of_kind(
            c.clone(),
            KIND_REQUIRES_CLAUSE.get(),
        ) {
            return (Err(unsupported()), st);
        }
        let f = arg(&c, 1);
        if slean_init::core_data::init::prelude::syntax_is_of_kind(
            f.clone(),
            KIND_BASIC_FUN_C.get(),
        ) {
            q.fun_basic(f)
        } else {
            f
        }
    };
    let post = if is_none(&ensures) {
        let basic = q.node(
            KIND_BASIC_FUN_C.get(),
            vec![
                q.null(vec![q.node(KIND_HOLE_C.get(), vec![q.atom("_")])]),
                q.null(vec![]),
                q.atom("=>"),
                top(&q),
            ],
        );
        q.node(KIND_FUN_C.get(), vec![q.atom("fun"), basic])
    } else {
        let c = arg(&ensures, 0);
        if !slean_init::core_data::init::prelude::syntax_is_of_kind(
            c.clone(),
            KIND_ENSURES_CLAUSE.get(),
        ) {
            return (Err(unsupported()), st);
        }
        let f = arg(&c, 1);
        if !slean_init::core_data::init::prelude::syntax_is_of_kind(
            f.clone(),
            KIND_BASIC_FUN_C.get(),
        ) {
            return (Err(unsupported()), st);
        }
        q.fun_basic(f)
    };
    // `throwsStx.getArgs.foldrM (init := ← `(⊥))`: each clause's `set` application at the clause.
    let mut eposts = q.node(KIND_BOT.get(), vec![q.atom("⊥")]);
    let clauses: Vec<Syntax> = slean_init::core_data::init::prelude::syntax_get_args(&throws)
        .iter()
        .cloned()
        .collect();
    for clause in clauses.iter().rev() {
        if !slean_init::core_data::init::prelude::syntax_is_of_kind(
            clause.clone(),
            KIND_THROWS_CLAUSE.get(),
        ) {
            return (Err(unsupported()), st);
        }
        let f = arg(clause, 1);
        if !slean_init::core_data::init::prelude::syntax_is_of_kind(
            f.clone(),
            KIND_BASIC_FUN_C.get(),
        ) {
            return (Err(unsupported()), st);
        }
        let cref = slean_init::core_data::init::prelude::replace_ref(clause, ctx.r#ref());
        let cq = MacroQuot::new(ctx, &cref);
        let opens = [
            NAME_NS_LEAN_ELAB_TACTIC_DO.get(),
            NAME_NS_LEAN_ORDER.get(),
            NAME_NS_STD_WP.get(),
            NAME_NS_LEAN_PARSER_COMMAND.get(),
            NAME_NS_LEAN.get(),
        ]
        .iter()
        .map(|ns| Preresolved::namespace((*ns).clone()))
        .collect();
        let hyg = cq.node(
            KIND_HYGIENE_INFO.get(),
            vec![cq.ident("", &Name::anonymous(), opens)],
        );
        let lparen = cq.node(KIND_HYGIENIC_LPAREN.get(), vec![cq.atom("("), hyg]);
        let paren = cq.node(
            KIND_PAREN_C.get(),
            vec![lparen, cq.fun_basic(f), cq.atom(")")],
        );
        eposts = cq.node(
            KIND_APP_C.get(),
            vec![
                slean_init::core_data::init::meta::defs::mk_c_ident(
                    NAME_EPOST_SLOT_SET.get().clone(),
                )
                .raw()
                .clone(),
                cq.null(vec![paren, eposts]),
            ],
        );
    }
    let none = lean_types::init::prelude::SourceInfo::none();
    let gadget = Syntax::node(
        none.clone(),
        KIND_CONTRACT_E_POSTS.get().clone(),
        lean_obj::LArray::from_vec(vec![
            slean_init::core_data::init::prelude::mk_atom(lean_obj::LString::new(
                "contract_eposts%",
            )),
            eposts,
        ]),
    );
    let triple = q.node(
        KIND_TRIPLE_EXCEPT_POST.get(),
        vec![
            q.atom("⦃"),
            pre,
            q.atom("⦄"),
            q.null(vec![]),
            q.node(KIND_APP_C.get(), vec![f_id.clone(), q.null(args)]),
            q.atom("⦃"),
            post,
            q.atom(";"),
            gadget,
            q.atom("⦄"),
        ],
    );
    let f_str = slean_init::core_data::init::data::to_string::name::name_to_string(f_name, true);
    let msg_str = format!(
        "unproved verification conditions for the contract of `{}{}",
        f_str.as_str(),
        if spec_step_q.is_some() {
            "`; the `where finally | spec => ...` section does not discharge them"
        } else {
            "`; discharge them in a `where finally | spec => ...` section of the definition"
        }
    );
    let msg = slean_init::core_data::init::meta::defs::syntax_mk_str_lit(
        lean_obj::LString::new(&msg_str),
        none.clone(),
    )
    .raw()
    .clone();
    let spec_tac = match spec_step_q {
        Some(tacs) => q.node(
            KIND_TACTIC_PAREN_C.get(),
            vec![q.atom("("), tacs, q.atom(")")],
        ),
        None => q.node(KIND_TACTIC_SKIP.get(), vec![q.atom("skip")]),
    };
    // `open scoped Std.WP Lean.Order in @[spec] theorem $specId $binders* : $triple := by …`
    let e = || q.null(vec![]);
    let open_cmd = q.node(
        KIND_CMD_OPEN.get(),
        vec![
            q.atom("open"),
            q.node(
                KIND_CMD_OPEN_SCOPED.get(),
                vec![
                    q.atom("scoped"),
                    q.null(vec![
                        q.ident(
                            "Std.WP",
                            NAME_NS_STD_WP.get(),
                            vec![Preresolved::namespace(NAME_NS_STD_WP.get().clone())],
                        ),
                        q.ident(
                            "Lean.Order",
                            NAME_NS_LEAN_ORDER.get(),
                            vec![Preresolved::namespace(NAME_NS_LEAN_ORDER.get().clone())],
                        ),
                    ]),
                ],
            ),
        ],
    );
    let attr = q.node(
        KIND_ATTRIBUTES.get(),
        vec![
            q.atom("@["),
            q.null(vec![q.node(
                KIND_ATTR_INSTANCE.get(),
                vec![
                    q.node(KIND_ATTR_KIND.get(), vec![e()]),
                    q.node(KIND_ATTR_SPEC.get(), vec![q.atom("spec"), e()]),
                ],
            )]),
            q.atom("]"),
        ],
    );
    let modifiers = q.node(
        KIND_CMD_DECL_MODIFIERS.get(),
        vec![e(), q.null(vec![attr]), e(), e(), e(), e(), e()],
    );
    let decl_id = Syntax::node(
        none.clone(),
        KIND_CMD_DECL_ID.get().clone(),
        lean_obj::LArray::from_vec(vec![
            spec_id,
            Syntax::node(
                none.clone(),
                KIND_NULL_C.get().clone(),
                lean_obj::LArray::new(),
            ),
        ]),
    );
    let decl_sig = q.node(
        KIND_CMD_DECL_SIG.get(),
        vec![
            q.null(binders),
            q.node(KIND_TYPE_SPEC.get(), vec![q.atom(":"), triple]),
        ],
    );
    let seq = |q: &MacroQuot<'_>, items: Vec<Syntax>| {
        q.node(
            KIND_TACTIC_SEQ_C.get(),
            vec![q.node(KIND_TACTIC_SEQ1_INDENTED_C.get(), vec![q.null(items)])],
        )
    };
    let grind_seq = |q: &MacroQuot<'_>, step: Syntax| {
        q.node(
            KIND_GRIND_SEQ_C.get(),
            vec![q.node(
                KIND_GRIND_SEQ1_INDENTED.get(),
                vec![q.null(vec![
                    q.node(KIND_GRIND_STEP.get(), vec![step, q.null(vec![])]),
                ])],
            )],
        )
    };
    let finish = q.node(
        KIND_GRIND_FINISH.get(),
        vec![q.atom("finish"), e(), e(), e()],
    );
    let try_finish = q.node(
        KIND_GRIND_TRY.get(),
        vec![q.atom("try"), grind_seq(&q, finish)],
    );
    let discharge = q.node(
        KIND_VCGEN_DISCHARGE_GRIND.get(),
        vec![q.node(
            KIND_GRIND_PAREN.get(),
            vec![q.atom("("), grind_seq(&q, try_finish), q.atom(")")],
        )],
    );
    // Lean v4.38 (`Do/Contract.lean`): info view shows `vcgen` goals at the first contract keyword.
    let clause_kw = if !is_none(&requires) {
        arg(&arg(&requires, 0), 0)
    } else if !is_none(&ensures) {
        arg(&arg(&ensures, 0), 0)
    } else if slean_init::core_data::init::prelude::syntax_get_num_args(&throws)
        .to_small()
        .unwrap_or(0)
        > 0
    {
        arg(&arg(&throws, 0), 0)
    } else {
        arg(&arg(&given, 0), 0)
    };
    let vcgen_atom = Syntax::atom(
        slean_init::core_data::init::prelude::source_info_from_ref(&clause_kw, false),
        lean_obj::LString::new("vcgen"),
    );
    let vcgen = q.node(
        KIND_TACTIC_VCGEN_C.get(),
        vec![
            vcgen_atom,
            q.node(KIND_OPT_CONFIG_C.get(), vec![e()]),
            q.null(vec![
                q.atom("["),
                q.null(vec![
                    q.node(KIND_SIMP_LEMMA.get(), vec![e(), e(), f_id.clone()]),
                ]),
                q.atom("]"),
            ]),
            e(),
            e(),
            e(),
            e(),
            q.null(vec![q.atom("with"), discharge]),
        ],
    );
    let alt = |q: &MacroQuot<'_>, t: Syntax| {
        q.node(KIND_GROUP_C.get(), vec![q.atom("|"), seq(q, vec![t])])
    };
    let done = q.node(KIND_TACTIC_DONE.get(), vec![q.atom("done")]);
    let fail = q.node(
        KIND_TACTIC_FAIL.get(),
        vec![q.atom("fail"), q.null(vec![msg])],
    );
    let first = q.node(
        KIND_TACTIC_FIRST.get(),
        vec![q.atom("first"), q.null(vec![alt(&q, done), alt(&q, fail)])],
    );
    let by = q.node(
        KIND_BY_TACTIC_C.get(),
        vec![
            q.atom("by"),
            seq(&q, vec![vcgen, e(), spec_tac, e(), first]),
        ],
    );
    let decl_val = q.node(
        KIND_DECL_VAL_SIMPLE.get(),
        vec![
            q.atom(":="),
            by,
            q.node(KIND_TERMINATION_SUFFIX.get(), vec![e(), e()]),
            e(),
        ],
    );
    let thm = q.node(
        KIND_CMD_THEOREM.get(),
        vec![q.atom("theorem"), decl_id, decl_sig, decl_val],
    );
    let declaration = q.node(KIND_CMD_DECLARATION.get(), vec![modifiers, thm]);
    let cmd = q.node(KIND_CMD_IN.get(), vec![open_cmd, q.atom("in"), declaration]);
    let out = slean_init::core_data::init::prelude::mk_null_node(lean_obj::LArray::from_vec(vec![
        mk_contract_notice(&val),
        clean_declaration,
        cmd,
    ]));
    (Ok(out), st)
}

/// The generated entries' signatures (their `#[lean_export]` attributes).
pub mod exports {
    /// `throwErrorAt ref msg` specialized at `elabDoAssertion` (`spec_1._redArg`; its third argument
    /// unused): the error at `ref`, with the message context added.
    #[lean_obj::lean_export(
        "Lean.throwErrorAt._at_.Lean.Elab.Tactic.Do.elabDoAssertion.spec_1._redArg",
        via = "Lean.Elab.Term.TermElabM",
        boxed
    )]
    pub fn throw_error_at_spec(
        m: &mut lean_types::monad::TermM<'_>,
        r#ref: &lean_obj::Obj,
        msg: lean_obj::Obj,
        _unused: &lean_obj::Obj,
    ) -> Result<lean_obj::Obj, lean_types::lean::exception::Exception> {
        use lean_obj::Value as _;
        crate::core::rt::monad_env::throw_error_at(
            m,
            lean_types::init::prelude::Syntax::cast_ref(r#ref),
            lean_types::lean::message::MessageData::from_obj(msg),
        )
    }

    use super::*;

    /// Expand a `def` carrying `given`/`requires`/`ensures`/`throws` clauses into the plain `def`
    /// plus a spec theorem `@[spec] theorem f.spec : ∀ xs, ⦃P⦄ f args ⦃fun b => Q; E⦄` proved by
    /// `vcgen`. A `where finally | spec => steps` section supplies `grind`-mode steps for the
    /// verification conditions `finish` leaves open.
    #[lean_obj::builtin_macro(
        "Lean.Parser.Command.declaration",
        decl = "Lean.Elab.Tactic.Do.expandDefContract",
        lean_src = "Lean/Elab/Tactic/Do/Contract.lean:92",
        doc
    )]
    #[lean_obj::lean_export("Lean.Elab.Tactic.Do.expandDefContract", boxed)]
    pub fn expand_def_contract(
        stx: Syntax,
        macro_ctx: &lean_types::init::prelude::Context,
        st: lean_types::init::prelude::State,
    ) -> lean_types::init::prelude::Result<
        lean_types::init::prelude::Exception,
        lean_types::init::prelude::State,
        Syntax,
    > {
        use lean_types::init::prelude::ResultApi;
        crate::tactic_do::util::init();
        match super::expand_def_contract(&stx, macro_ctx, st) {
            (Ok(r), st) => lean_types::init::prelude::Result::ok(r, st),
            (Err(e), st) => lean_types::init::prelude::Result::error(e, st),
        }
    }

    #[lean_obj::lean_export(
        "_private.Lean.Elab.Tactic.Do.Contract.0.Lean.Elab.Tactic.Do.extractSpecSection",
        boxed
    )]
    pub fn extract_spec_section(
        v: Syntax,
        macro_ctx: &lean_types::init::prelude::Context,
        st: lean_types::init::prelude::State,
    ) -> lean_types::init::prelude::Result<
        lean_types::init::prelude::Exception,
        lean_types::init::prelude::State,
        lean_types::Prod<lean_types::Option<Syntax>, Syntax>,
    > {
        use lean_types::ProdApi;
        use lean_types::init::prelude::ResultApi;
        crate::tactic_do::util::init();
        match super::extract_spec_section(v, macro_ctx) {
            Ok((spec, v2)) => lean_types::init::prelude::Result::ok(
                lean_types::Prod::new(lean_types::Option::from_option(spec), v2),
                st,
            ),
            Err(ex) => lean_types::init::prelude::Result::error(ex, st),
        }
    }

    #[lean_obj::lean_export(
        "_private.Lean.Elab.Tactic.Do.Contract.0.Lean.Elab.Tactic.Do.simpOnlyWith",
        boxed
    )]
    pub fn simp_only_with(
        m: &mut lean_types::monad::TermM<'_>,
        names: &LArray<Name>,
        e: Expr,
    ) -> Result<Expr, Exception> {
        crate::tactic_do::util::init();
        let names: Vec<Name> = names.iter().cloned().collect();
        super::simp_only_with(m, &names, &e)
    }

    /// Elaborating `contract_eposts% e` unfolds the `EPostSlot.set` applications and `⊥` in `e`, e.g.
    /// to an `estack⟨...⟩` expression. Used in the expansion of `throws` clauses to yield simpler specs.
    #[lean_obj::builtin_term_elab(
        "Lean.Parser.Term.contractEPosts",
        decl = "Lean.Elab.Tactic.Do.elabContractEPosts",
        lean_src = "Lean/Elab/Tactic/Do/Contract.lean:196",
        doc
    )]
    #[lean_obj::lean_export("Lean.Elab.Tactic.Do.elabContractEPosts", boxed)]
    pub fn elab_contract_e_posts(
        m: &mut lean_types::monad::TermM<'_>,
        stx: &Syntax,
        expected_type_q: lean_types::Option<Expr>,
    ) -> Result<Expr, Exception> {
        crate::tactic_do::util::init();
        super::elab_contract_e_posts(m, stx, expected_type_q.get())
    }

    #[lean_obj::builtin_do_elem_elab(
        "Lean.Parser.Term.doAssertion",
        decl = "Lean.Elab.Tactic.Do.elabDoAssertion",
        lean_src = "Lean/Elab/Tactic/Do/Contract.lean:230"
    )]
    #[lean_obj::lean_export("Lean.Elab.Tactic.Do.elabDoAssertion", boxed)]
    pub fn elab_do_assertion(
        m: &mut lean_types::monad::DoElabM<'_>,
        stx: lean_types::init::prelude::TSyntax,
        dec: lean_types::lean::elab::r#do::basic::DoElemCont,
    ) -> Result<Expr, lean_types::lean::exception::Exception> {
        use lean_types::init::prelude::TSyntaxApi;
        crate::tactic_do::util::init();
        super::elab_do_assertion(m, stx.raw(), dec)
    }

    #[lean_obj::lean_export("Lean.Elab.Tactic.Do.contractBinderIdents")]
    pub fn contract_binder_idents(binder: Syntax) -> LArray<TSyntax> {
        LArray::from_vec(
            super::contract_binder_idents(&binder)
                .into_iter()
                .map(TSyntax::mk)
                .collect::<Vec<_>>(),
        )
    }

    #[lean_obj::lean_export(
        "_private.Lean.Elab.Tactic.Do.Contract.0.Lean.Elab.Tactic.Do.whereDeclsPath?"
    )]
    pub fn where_decls_path_q(v: Syntax) -> lean_types::Option<lean_types::List<lean_obj::Nat>> {
        lean_types::Option::from_option(
            super::where_decls_path_q(&v).map(|p| {
                lean_types::List::from_vec(p.into_iter().map(lean_obj::Nat::small).collect())
            }),
        )
    }

    #[lean_obj::lean_export(
        "_private.Lean.Elab.Tactic.Do.Contract.0.Lean.Elab.Tactic.Do.getPath",
        boxed
    )]
    pub fn get_path(s: Syntax, p: &lean_types::List<lean_obj::Nat>) -> Syntax {
        let p: Vec<usize> = p
            .iter()
            .map(|n| n.to_small().unwrap_or(usize::MAX))
            .collect();
        super::get_path(&s, &p)
    }

    #[lean_obj::lean_export(
        "_private.Lean.Elab.Tactic.Do.Contract.0.Lean.Elab.Tactic.Do.setPath",
        boxed
    )]
    pub fn set_path(s: Syntax, p: &lean_types::List<lean_obj::Nat>, r: &Syntax) -> Syntax {
        let p: Vec<usize> = p
            .iter()
            .map(|n| n.to_small().unwrap_or(usize::MAX))
            .collect();
        super::set_path(&s, &p, r.clone())
    }

    #[lean_obj::lean_export(
        "_private.Lean.Elab.Tactic.Do.Contract.0.Lean.Elab.Tactic.Do.mkContractNotice",
        boxed
    )]
    pub fn mk_contract_notice(val: &Syntax) -> Syntax {
        super::mk_contract_notice(val)
    }

    /// Report the experimental status of each contract clause the notice carries, in a slight
    /// command-level misuse of a `contractDeclVal` node. Does not change the environment.
    #[lean_obj::builtin_command_elab(
        "Lean.Parser.Command.contractDeclVal",
        decl = "Lean.Elab.Tactic.Do.elabContractNotice",
        lean_src = "Lean/Elab/Tactic/Do/Contract.lean:220",
        doc
    )]
    #[lean_obj::lean_export("Lean.Elab.Tactic.Do.elabContractNotice", boxed)]
    pub fn elab_contract_notice(c: &mut CommandM<'_>, stx: &Syntax) -> Result<(), Exception> {
        crate::tactic_do::util::init();
        super::elab_contract_notice(c, stx)
    }
}

/// `Lean.Elab.Do.warnIntrinsicExperimental kw what` (Lean/Elab/Do/Basic.lean): unless
/// `experimental.intrinsic` is set, a warning at `kw` that `what` is experimental.
fn warn_intrinsic_experimental<'a, H: crate::core::rt::log::LogM<'a>>(
    h: &mut H,
    kw: &Syntax,
    what: lean_types::lean::message::MessageData,
) -> Result<(), Exception> {
    use lean_types::lean::data::options::OptionApi as _;
    let opts = h.log_options();
    let opt = crate::lean_globals::lean::elab::r#do::basic::INTRINSIC.get();
    if crate::core::rt::options::get_bool(&opts, opt.name(), opt.def_value().get()) {
        return Ok(());
    }
    crate::core::rt::log::log_warning_at(
        h,
        kw,
        m!(
            "The ",
            what,
            " is part of the experimental intrinsic verification syntax; `set_option experimental.intrinsic true` acknowledges its experimental status and silences this warning."
        ),
    )
}
