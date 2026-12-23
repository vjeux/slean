//! Port of Lean v4.37.0's `src/Lean/Elab/DeclUtil.lean` (Copyright Microsoft Corporation, Apache
//! 2.0): declaration signatures and universe-parameter order. `forallTelescopeCompatible`
//! (`[MonadControlT MetaM m]`-generic, with a continuation) stays compiled.

use lean_obj::{LArray, LString, Nat};
use lean_types::init::prelude::{Except, Name, Syntax};
use lean_types::prelude::*;
use lean_types::{List, Option as LOption, Prod};

fn arg(stx: &Syntax, i: u64) -> Syntax {
    slean_init::core_data::init::prelude::syntax_get_arg(stx, &Nat::from_u64(i))
}

/// `expandOptDeclSig stx`: the binders and the optional type.
#[lean_obj::lean_export("Lean.Elab.expandOptDeclSig", boxed)]
pub fn expand_opt_decl_sig(stx: &Syntax) -> Prod<Syntax, LOption<Syntax>> {
    let binders = arg(stx, 0);
    let opt_type = arg(stx, 1);
    if slean_init::core_data::init::meta::defs::syntax_is_none(&opt_type) {
        Prod::new(binders, LOption::none())
    } else {
        let type_spec = arg(&opt_type, 0);
        Prod::new(binders, LOption::some(arg(&type_spec, 1)))
    }
}

/// `expandDeclSig stx`: the binders and the type.
#[lean_obj::lean_export("Lean.Elab.expandDeclSig", boxed)]
pub fn expand_decl_sig(stx: &Syntax) -> Prod<Syntax, Syntax> {
    let binders = arg(stx, 0);
    let type_spec = arg(stx, 1);
    Prod::new(binders, arg(&type_spec, 1))
}

/// `sortDeclLevelParams scopeParams allUserParams usedParams`: the used parameters, the user's
/// explicit ones first in their order, then the others in `Name.lt` order; an error for a user
/// parameter that is neither used nor a scope parameter.
#[lean_obj::lean_export("Lean.Elab.sortDeclLevelParams", boxed)]
pub fn sort_decl_level_params(
    scope_params: &List<Name>,
    all_user_params: List<Name>,
    used_params: &LArray<Name>,
) -> Except<LString, List<Name>> {
    let used: Vec<&Name> = used_params.iter().collect();
    let user: Vec<Name> = all_user_params.iter().cloned().collect();
    let scope: Vec<&Name> = scope_params.iter().collect();
    if let Some(u) = user
        .iter()
        .find(|u| !used.iter().any(|x| *x == *u) && !scope.iter().any(|x| *x == *u))
    {
        let s = format!(
            "unused universe parameter '{}'",
            slean_init::core_data::init::data::to_string::name::name_to_string(u.clone(), true)
                .as_str()
        );
        return Except::error(LString::new(&s));
    }
    let mut result = List::nil();
    for level_name in &user {
        if used.iter().any(|x| *x == level_name) {
            result = List::cons(level_name.clone(), result);
        }
    }
    let mut remaining: Vec<Name> = used
        .iter()
        .filter(|p| !user.iter().any(|u| u == **p))
        .map(|p| (*p).clone())
        .collect();
    // The names are distinct and `Name.lt` is a total order, so any sort gives `qsort`'s order.
    remaining.sort_by(|a, b| {
        if crate::data::data::name::lt(a, b) {
            std::cmp::Ordering::Less
        } else if crate::data::data::name::lt(b, a) {
            std::cmp::Ordering::Greater
        } else {
            std::cmp::Ordering::Equal
        }
    });
    let mut out: Vec<Name> = result.iter().cloned().collect();
    out.extend(remaining);
    Except::ok(List::from_vec(out))
}

/// `forallTelescopeCompatibleAux k i type₁ type₂ xs` (`Lean.Meta`): the first `i` binders of the
/// two types (after `whnf`) checked compatible (binder annotations, names up to hygienic instance
/// names, definitionally equal domains) and introduced once, then `k` on the parameters and the
/// two remaining types.
#[lean_obj::lean_export("Lean.Meta.forallTelescopeCompatibleAux", erased = [0], boxed)]
pub fn forall_telescope_compatible_aux(
    m: &mut lean_types::monad::MetaM<'_>,
    k: lean_obj::Obj,
    i: &Nat,
    type1: lean_types::lean::expr::Expr,
    type2: lean_types::lean::expr::Expr,
    xs: LArray<lean_types::lean::expr::Expr>,
) -> core::result::Result<lean_obj::Obj, lean_types::lean::exception::Exception> {
    use crate::meta::basic::MetaOps as _;
    use lean_obj::Value as _;
    use lean_types::lean::exception::Exception;
    use lean_types::lean::expr::ExprView;
    use lean_types::lean::message::{MessageData, MessageDataApi as _};
    if i.is_zero() {
        return lean_obj::closure::Closure::from_obj(k)
            .into_call(m, vec![xs.into_obj(), type1.into_obj(), type2.into_obj()])
            .map_err(Exception::from_obj);
    }
    let i1 = i.sub(&Nat::from_u64(1));
    let text =
        |s: &str| crate::data::vocab::message_format::string_to_message_data_port(LString::new(s));
    let ident = |n: &Name| {
        crate::data::vocab::message_format::of_syntax(Syntax::from_obj(
            slean_init::core_data::init::meta::defs::mk_ident(n.clone()).into_obj(),
        ))
    };
    let throw = |m: &mut lean_types::monad::MetaM<'_>, parts: Vec<MessageData>| {
        let msg = parts
            .into_iter()
            .reduce(MessageData::compose)
            .expect("nonempty");
        crate::elab::app::throw_error_meta_spec(
            m,
            ::lean_obj::Value::from_obj(::lean_obj::Value::into_obj(msg)),
        )
    };
    let t1 = crate::meta::whnf::exports::whnf_imp(m, type1)?;
    let t2 = crate::meta::whnf::exports::whnf_imp(m, type2)?;
    match (t1.view(), t2.view()) {
        (
            ExprView::ForallE {
                binder_name: n1,
                binder_type: d1,
                body: b1,
                binder_info: c1,
            },
            ExprView::ForallE {
                binder_name: n2,
                binder_type: d2,
                body: b2,
                binder_info: c2,
            },
        ) => {
            let (n1, n2, d1, d2, b1, b2, c1, c2) = (
                n1.clone(),
                n2.clone(),
                d1.clone(),
                d2.clone(),
                b1.clone(),
                b2.clone(),
                c1,
                c2,
            );
            if c1 != c2 {
                throw(
                    m,
                    vec![
                        text("Binder annotations for parameter `"),
                        ident(&n1),
                        text("` must match"),
                    ],
                )?;
            }
            let hygienic_inst =
                crate::data::vocab::expr::is_inst_implicit(
                    lean_types::lean::expr::BinderInfo::from_repr(c1 as u8),
                ) && slean_init::core_data::init::prelude::name_has_macro_scopes(&n1)
                    && slean_init::core_data::init::prelude::name_has_macro_scopes(&n2);
            if !(lean_types::externs::init::prelude::name_beq(&n1, &n2) || hygienic_inst) {
                throw(
                    m,
                    vec![
                        text("Parameter names `"),
                        ident(&n1),
                        text("` and `"),
                        ident(&n2),
                        text("` differ but were expected to match"),
                    ],
                )?;
            }
            if !crate::meta::meta_basic::exports::is_expr_def_eq(m, d1.clone(), d2.clone())? {
                let msg = crate::meta::check::exports::mk_has_type_but_is_expected_msg(
                    m,
                    d1.clone(),
                    d2,
                    lean_types::Option::none(),
                    &LArray::new(),
                )?;
                throw(m, vec![text("Parameter `"), ident(&n1), text("` "), msg])?;
            }
            m.with_local_decl(n1, c1, d1, |m, x| {
                let t1 = slean_leanobj::instantiate::instantiate1(&b1, &x);
                let t2 = slean_leanobj::instantiate::instantiate1(&b2, &x);
                forall_telescope_compatible_aux(m, k, &i1, t1, t2, xs.push(x))
            })
        }
        _ => throw(
            m,
            vec![text(
                "Internal error: Mismatched number of parameters when checking type compatibility",
            )],
        ),
    }
}

/// `forallTelescopeCompatibleAux` without its erased type argument (its `_redArg`, as compiled
/// callers call it).
#[lean_obj::lean_export(
    "Lean.Meta.forallTelescopeCompatibleAux._redArg",
    via = "Lean.Meta.MetaM",
    boxed
)]
pub fn forall_telescope_compatible_aux_red_arg(
    m: &mut lean_types::monad::MetaM<'_>,
    k: lean_obj::Obj,
    i: &lean_obj::Obj,
    type1: lean_obj::Obj,
    type2: lean_obj::Obj,
    xs: lean_obj::Obj,
) -> core::result::Result<lean_obj::Obj, lean_types::lean::exception::Exception> {
    use lean_obj::Value as _;
    forall_telescope_compatible_aux(
        m,
        k,
        &Nat::from_obj(i.clone()),
        lean_types::lean::expr::Expr::from_obj(type1),
        lean_types::lean::expr::Expr::from_obj(type2),
        LArray::from_obj(xs),
    )
}
