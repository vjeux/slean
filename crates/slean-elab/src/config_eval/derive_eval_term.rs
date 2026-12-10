//! Port of Lean v4.36.0's `src/Lean/Elab/ConfigEval/DeriveEvalTerm.lean` (Copyright Lean FRO,
//! LLC, Apache 2.0) on lean-obj's safe API: the runtime helpers of derived `EvalTerm` instances
//! (constructor-name resolution, `withSimpleEvalStx`, the argument-count check).

#![forbid(unsafe_code)]

use crate::quot::{arg, args, is_of_kind, name};
use lean_obj::{LString, Obj, Value};
use lean_types::init::prelude::{Name, NameView, Syntax};
use lean_types::lean::exception::Exception;
use lean_types::lean::expr::{Expr, ExprApi as _};
use lean_types::monad::TermM;
use lean_types::prelude::*;

type R<T> = Result<T, Exception>;

lean_obj::import! {
    /// `addConstInfo stx n expectedType?` at `TermElabM`.
    fn add_const_info(m: &mut TermM<'_>, stx: Syntax, n: Name, expected: Obj) -> Result<Obj, Exception> =
        "l_Lean_Elab_addConstInfo___at___00__private_Lean_Elab_ConfigEval_DeriveEvalTerm_0__Lean_Elab_ConfigEval_EvalTerm_resolveAtomicNameForConstNamespace_spec__1"(stx, n, expected, m..6);
    /// `realizeGlobalConstNoOverloadWithInfo id expectedType?` (CoreM).
    fn realize_global_const_no_overload_with_info(m: &mut lean_types::monad::CoreM<'_>, id: Syntax, expected: Obj) -> Result<Name, Exception> =
        "l_Lean_Elab_realizeGlobalConstNoOverloadWithInfo"(id, expected, m..2);
    /// `mkConstWithLevelParams c` at `TermElabM`.
    fn mk_const_with_level_params(m: &mut TermM<'_>, c: Name) -> Result<Expr, Exception> =
        "l_Lean_mkConstWithLevelParams___at___00Lean_Elab_addConstInfo___at___00__private_Lean_Elab_ConfigEval_DeriveEvalTerm_0__Lean_Elab_ConfigEval_EvalTerm_resolveAtomicNameForConstNamespace_spec__1_spec__1"(c, m..6);
    /// `throwError msg` at `TermElabM`, as compiled `checkExpectedNumberOfArguments` specializes it.
    fn throw_error(m: &mut TermM<'_>, msg: lean_types::lean::message::MessageData) -> Result<Obj, Exception> =
        "l_Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00Lean_Elab_addConstInfo___at___00__private_Lean_Elab_ConfigEval_DeriveEvalTerm_0__Lean_Elab_ConfigEval_EvalTerm_resolveAtomicNameForConstNamespace_spec__1_spec__1_spec__2_spec__3_spec__6_spec__8_spec__10_spec__12___redArg"(msg, m..6);
}

fn unsupported<T>() -> R<T> {
    Err(crate::exception::unsupported_syntax_exception())
}

fn env(m: &TermM<'_>) -> lean_types::lean::environment::LeanEnvironment {
    use lean_types::lean::core_m::StateApi as _;
    m.inner().inner().with_state(|s| s.env().clone())
}

fn info_enabled(m: &TermM<'_>) -> bool {
    use crate::info_tree::main::InfoTreeM as _;
    use lean_types::lean::elab::info_tree::types::InfoStateApi as _;
    m.get_info_state().enabled()
}

/// `resolveAtomicNameForConstNamespace c id` (private): `s` when `id` resolves to `c.s`.
pub fn resolve_atomic_name_for_const_namespace(
    m: &mut TermM<'_>,
    c: &Name,
    id: &Syntax,
) -> R<LString> {
    let n = lean_calls::init::prelude::erase_macro_scopes(&crate::quot::get_id(id));
    if let NameView::Str { pre, str: s } = n.view() {
        if *pre == Name::anonymous() {
            let n2 = Name::str(c.clone(), s.clone());
            if lean_calls::lean::environment::contains(env(m), n2.clone(), true) {
                if info_enabled(m) {
                    add_const_info(
                        m,
                        id.clone(),
                        n2,
                        lean_types::Option::<Expr>::none().into_obj(),
                    )?;
                }
                return Ok(s.clone());
            }
        }
    }
    let n = realize_global_const_no_overload_with_info(
        m.inner_mut().inner_mut(),
        id.clone(),
        lean_types::Option::<Expr>::none().into_obj(),
    )?;
    if !lean_calls::init::prelude::has_macro_scopes(&n) && get_prefix(&n) == *c {
        if let NameView::Str { str: s, .. } = n.view() {
            return Ok(s.clone());
        }
    }
    unsupported()
}

/// `resolveDottedAtomicNameForConstNamespace c id` (private): `.s` resolved in namespace `c`.
pub fn resolve_dotted_atomic_name_for_const_namespace(
    m: &mut TermM<'_>,
    c: &Name,
    id: &Syntax,
) -> R<LString> {
    use lean_types::lean::elab::info_tree::types::{CompletionInfo, CompletionInfoApi as _};
    let n = lean_calls::init::prelude::erase_macro_scopes(&crate::quot::get_id(id));
    let NameView::Str { pre, str: s } = n.view() else {
        return unsupported();
    };
    if *pre != Name::anonymous() {
        return unsupported();
    }
    let s = s.clone();
    let ty = mk_const_with_level_params(m, c.clone())?;
    crate::info_tree::main::add_completion_info(
        m,
        CompletionInfo::dot_id(
            id.clone(),
            n.clone(),
            lean_calls::lean::local_context::EMPTY.get().clone(),
            lean_types::Option::some(ty),
        ),
    );
    let n2 = Name::str(c.clone(), s.clone());
    if lean_calls::lean::environment::contains(env(m), n2.clone(), true) {
        if info_enabled(m) {
            add_const_info(
                m,
                id.clone(),
                n2,
                lean_types::Option::<Expr>::none().into_obj(),
            )?;
        }
        Ok(s)
    } else {
        let id2 = lean_calls::init::meta::defs::mk_ident_from(id, n2, false)
            .raw()
            .clone();
        resolve_atomic_name_for_const_namespace(m, c, &id2)
    }
}

/// `EvalTerm.withSimpleEvalStx indTypeName evalStxImpl stx`: `c args*`, `c`, `.c args*` or `.c`
/// for a constructor `c` of `indTypeName`, through `evalStxImpl`.
pub fn with_simple_eval_stx(
    m: &mut TermM<'_>,
    ind_type_name: &Name,
    eval_stx_impl: &mut dyn FnMut(&mut TermM<'_>, LString, Vec<Syntax>) -> R<(Obj, Expr)>,
    stx: &Syntax,
) -> R<(Obj, Expr)> {
    let ty = Expr::r#const(ind_type_name.clone(), lean_types::List::nil());
    super::instances::eval_term_with_info(m, Some(&ty), stx, |m, s| {
        let ident = name(&["ident"]);
        let app = name(&["Lean", "Parser", "Term", "app"]);
        let dot = name(&["Lean", "Parser", "Term", "dotIdent"]);
        if is_of_kind(&s, &ident) {
            let c = resolve_atomic_name_for_const_namespace(m, ind_type_name, &s)?;
            return eval_stx_impl(m, c, Vec::new());
        }
        if is_of_kind(&s, &app) {
            let f = arg(&s, 0);
            if is_of_kind(&f, &ident) {
                let c = resolve_atomic_name_for_const_namespace(m, ind_type_name, &f)?;
                return eval_stx_impl(m, c, args(&arg(&s, 1)));
            }
            if is_of_kind(&f, &dot) && is_of_kind(&arg(&f, 1), &ident) {
                let c =
                    resolve_dotted_atomic_name_for_const_namespace(m, ind_type_name, &arg(&f, 1))?;
                return eval_stx_impl(m, c, args(&arg(&s, 1)));
            }
            return unsupported();
        }
        if is_of_kind(&s, &dot) && is_of_kind(&arg(&s, 1), &ident) {
            let c = resolve_dotted_atomic_name_for_const_namespace(m, ind_type_name, &arg(&s, 1))?;
            return eval_stx_impl(m, c, Vec::new());
        }
        unsupported()
    })
}

fn plural(count: usize, singular: &str, plural: &str) -> String {
    if count == 1 {
        singular.to_string()
    } else {
        plural.to_string()
    }
}

/// `EvalTerm.checkExpectedNumberOfArguments ctor expected args`.
pub fn check_expected_number_of_arguments(
    m: &mut TermM<'_>,
    ctor: &Name,
    expected: &lean_obj::Nat,
    n_args: usize,
) -> R<()> {
    use lean_types::init::data::format::basic::{Format, FormatApi};
    if expected.to_small() == Some(n_args) {
        return Ok(());
    }
    let s = |t: &str| lean_calls::lean::message::string_to_message_data(LString::new(t));
    let nat = |n: String| lean_calls::lean::message::of_format(Format::text(LString::new(&n)));
    let e = expected.to_small().unwrap_or(usize::MAX);
    let msg = [
        s("unexpected number of arguments, `"),
        lean_calls::lean::message::of_const_name(ctor.clone(), false),
        s("` expects "),
        nat(expected.to_string()),
        s(" argument"),
        s(&plural(e, "", "s")),
        s(", but "),
        nat(n_args.to_string()),
        s(" "),
        s(&plural(n_args, "was", "were")),
        s(" provided"),
    ]
    .into_iter()
    .reduce(lean_types::lean::message::MessageData::compose)
    .unwrap();
    throw_error(m, msg)?;
    unreachable!("throwError returned")
}

/// Port entries of the derived `EvalTerm` helpers.
pub mod entries {
    use super::*;
    use lean_types::Prod;

    /// `resolveAtomicNameForConstNamespace` (private).
    pub fn resolve_atomic_name_for_const_namespace(
        m: &mut TermM<'_>,
        c: Name,
        id: lean_types::init::prelude::TSyntax,
    ) -> R<LString> {
        super::resolve_atomic_name_for_const_namespace(m, &c, id.raw())
    }
    /// `resolveDottedAtomicNameForConstNamespace` (private).
    pub fn resolve_dotted_atomic_name_for_const_namespace(
        m: &mut TermM<'_>,
        c: Name,
        id: lean_types::init::prelude::TSyntax,
    ) -> R<LString> {
        super::resolve_dotted_atomic_name_for_const_namespace(m, &c, id.raw())
    }
    /// `EvalTerm.withSimpleEvalStx` (its type argument erased).
    pub fn with_simple_eval_stx(
        m: &mut TermM<'_>,
        ind_type_name: Name,
        eval_stx_impl: Obj,
        stx: lean_types::init::prelude::TSyntax,
    ) -> R<Prod<Obj, Expr>> {
        let mut f = |m: &mut TermM<'_>, c: LString, xs: Vec<Syntax>| -> R<(Obj, Expr)> {
            let r = lean_obj::closure::Closure::from_obj(eval_stx_impl.clone())
                .call(
                    m,
                    vec![c.into_obj(), lean_obj::LArray::from_vec(xs).into_obj()],
                )
                .map_err(Exception::from_obj)?;
            let p: Prod<Obj, Expr> = Prod::from_obj(r);
            Ok((p.fst().clone(), p.snd().clone()))
        };
        let (v, e) = super::with_simple_eval_stx(m, &ind_type_name, &mut f, stx.raw())?;
        Ok(Prod::new(v, e))
    }
    /// `EvalTerm.checkExpectedNumberOfArguments`.
    pub fn check_expected_number_of_arguments(
        m: &mut TermM<'_>,
        ctor: Name,
        expected: lean_obj::Nat,
        args: &Obj,
    ) -> R<()> {
        let n = lean_obj::LArray::<Obj>::from_obj(args.clone()).len();
        super::check_expected_number_of_arguments(m, &ctor, &expected, n)
    }
}

/// `Name.getPrefix`.
fn get_prefix(n: &Name) -> Name {
    match n.view() {
        NameView::Str { pre, .. } => pre.clone(),
        NameView::Num { pre, .. } => pre.clone(),
        _ => Name::anonymous(),
    }
}
