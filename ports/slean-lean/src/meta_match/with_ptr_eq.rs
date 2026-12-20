//! Port of Lean v4.37.0's `src/Lean/Compiler/LCNF/WithPtrEq.lean` (Copyright Lean FRO, LLC,
//! Apache 2.0): the type check for `withPtrEq`. The compiler implements `withPtrEq a b k h` by a
//! pointer-equality test, which is only correct at types whose values cannot contain types or
//! type formers (erased at runtime); `checkWithPtrEqType` accepts proofs, function types with an
//! accepted codomain, inductive types whose constructor fields are accepted (an inductive already
//! being checked is accepted), quotients of an accepted type, and rejects everything else.
//!
//! The checks run in `MetaM` with the reader context and the state of Lean's
//! `M := ReaderT Context (StateRefT (Std.HashSet Expr) MetaM)` passed explicitly; the entries
//! at `M` read them from their `WithPtrEqM` handle (spec 016) and write the state back.

use crate::core::rt::message::indent_expr;
use crate::m;
use crate::meta::basic::{MetaM, MetaOps, TransparencyMode};
use crate::meta_match::util::*;
use lean_obj::{LArray, Nat};
use lean_types::List;
use lean_types::init::prelude::Name;
use lean_types::lean::declaration::{
    ConstantInfoView, ConstantValApi, ConstructorValApi, InductiveVal, InductiveValApi,
};
use lean_types::lean::expr::{Expr, ExprView};
use lean_types::lean::level::Level;
use lean_types::lean::message::MessageData;
use lean_types::lean_std::data::hash_set::basic::HashSet;
use lean_types::prelude::*;
use slean_rt::containers::HashSetExt;

crate::meta_match_name! {
    QUOT = "Quot",
    WITH_PTR_EQ = "withPtrEq",
    WITH_PTR_EQ_UNSAFE = "withPtrEqUnsafe",
}

/// `WithPtrEq.Context`: the type `withPtrEq` is used at, and the constructor and field whose
/// type is being checked.
#[derive(Clone)]
pub struct Cx {
    root_type: Expr,
    field_q: Option<(Name, MessageData)>,
}

/// The state: the inductive types, applied to their parameters, being checked or accepted.
type St = HashSet<Expr>;

fn const_name(n: &Name) -> MessageData {
    crate::data::vocab::message_format::of_const_name_port(n.clone(), false)
}

/// `throwUnsupported type reason`.
fn throw_unsupported<T>(m: &mut MetaM<'_>, cx: &Cx, ty: &Expr, reason: MessageData) -> R<T> {
    let subject = if cx.field_q.is_none() && slean_leanobj::expr_eq::expr_eqv(ty, &cx.root_type) {
        m!("values of this type")
    } else {
        m!("it contains values of type", indent_expr(ty), "\nwhich")
    };
    let loc = match &cx.field_q {
        Some((ctor_name, field)) => m!(
            " (in ",
            field.clone(),
            " of constructor `",
            const_name(ctor_name),
            "`)"
        ),
        None => m!(""),
    };
    let with_ptr_eq = const_name(WITH_PTR_EQ.get());
    let msg = m!(
        "failed to compile definition, `",
        with_ptr_eq.clone(),
        "` cannot be used at type",
        indent_expr(&cx.root_type),
        "\nbecause ",
        subject,
        " ",
        reason,
        loc,
        "."
    );
    let note = crate::data::vocab::message::message_note(m!(
        "`",
        with_ptr_eq.clone(),
        "` is implemented by a pointer equality check, which is only correct if pointer-equal values are equal. This is not the case for values that contain types or type formers, since these are erased at runtime, or functions, since closures can capture erased values. Therefore, `",
        with_ptr_eq,
        "` can only be used at types for which the compiler can check that their values do not contain types, type formers or functions; in particular, it cannot be used polymorphically."
    ));
    let hint = crate::data::vocab::message::message_hint_prime(m!(
        "In `unsafe` code, `",
        const_name(WITH_PTR_EQ_UNSAFE.get()),
        "` can be used instead."
    ));
    throw_error(
        m,
        MessageData::compose(MessageData::compose(msg, note), hint),
    )
}

/// `check.throwStuck type`.
fn throw_stuck(m: &mut MetaM<'_>, cx: &Cx, ty: &Expr) -> R<()> {
    throw_unsupported(
        m,
        cx,
        ty,
        m!("cannot be checked since the type does not reduce to an inductive type or a quotient"),
    )
}

/// `check type`.
fn check(m: &mut MetaM<'_>, cx: &Cx, st: &mut St, ty: &Expr) -> R<()> {
    m.with_inc_rec_depth(|m| {
        if crate::meta::infer_type::is_prop(m, ty)? {
            return Ok(());
        }
        // Deliberately not `isTypeFormerType` (which reduces with default transparency).
        let ty_whnf = whnf(m, ty)?;
        match ty_whnf.view() {
            ExprView::Sort { .. } => throw_unsupported(m, cx, ty, m!("are erased at runtime")),
            ExprView::ForallE { .. } => {
                let is_type_former =
                    m.forall_telescope_reducing(ty_whnf.clone(), false, true, |_, _, codomain| {
                        Ok(matches!(codomain.view(), ExprView::Sort { .. }))
                    })?;
                let reason = if is_type_former {
                    m!("are erased at runtime")
                } else {
                    m!("are functions")
                };
                throw_unsupported(m, cx, ty, reason)
            }
            _ => {
                let f = get_app_fn(&ty_whnf).clone();
                let args = get_app_args(&ty_whnf);
                match f.view() {
                    ExprView::Fvar { .. } => throw_unsupported(
                        m,
                        cx,
                        ty,
                        m!(
                            "cannot be checked since `",
                            f.clone(),
                            "` is a type variable"
                        ),
                    ),
                    ExprView::Const { decl_name, us } => match env_find(m, decl_name) {
                        Some(ci) => match ci.view() {
                            ConstantInfoView::InductInfo { val } => {
                                check_inductive(m, cx, st, ty, &val.clone(), us, &args)
                            }
                            ConstantInfoView::QuotInfo { .. } => {
                                if decl_name == QUOT.get() && args.len() == 2 {
                                    check(m, cx, st, &args[0])
                                } else {
                                    throw_stuck(m, cx, ty)
                                }
                            }
                            _ => throw_stuck(m, cx, ty),
                        },
                        None => throw_stuck(m, cx, ty),
                    },
                    _ => throw_stuck(m, cx, ty),
                }
            }
        }
    })
}

/// `check.checkInductive type val us args`.
fn check_inductive(
    m: &mut MetaM<'_>,
    cx: &Cx,
    st: &mut St,
    ty: &Expr,
    val: &InductiveVal,
    us: &List<Level>,
    args: &[Expr],
) -> R<()> {
    let np = usize_of(val.num_params());
    if Some(args.len()) != np.checked_add(usize_of(val.num_indices())) {
        throw_stuck(m, cx, ty)?;
    }
    let params: Vec<Expr> = args[..np.min(args.len())].to_vec();
    let key = mk_app_n(
        Expr::r#const(val.to_constant_val().name().clone(), us.clone()),
        &params,
    );
    if st.contains(&key) {
        return Ok(());
    }
    *st = std::mem::replace(st, St::empty()).insert(key);
    let params = LArray::from_vec(params);
    for ctor_name in val.ctors().iter() {
        let ctor_val = env_find(m, ctor_name).and_then(|ci| match ci.view() {
            ConstantInfoView::CtorInfo { val } => Some(val.clone()),
            _ => None,
        });
        let ctor_val = match ctor_val {
            Some(v) => v,
            None => {
                return throw_unsupported(
                    m,
                    cx,
                    ty,
                    m!(
                        "cannot be checked since the constructor `",
                        const_name(ctor_name),
                        "` is not accessible"
                    ),
                );
            }
        };
        let cv = ctor_val.to_constant_val();
        let ctor_type = crate::meta::level_params::exports::instantiate_level_params(
            cv.r#type(),
            cv.level_params().clone(),
            us.clone(),
        );
        let ctor_type =
            crate::meta::basic_misc::exports::instantiate_forall(m, ctor_type, &params)?;
        let num_fields = usize_of(ctor_val.num_fields());
        m.forall_telescope_reducing_aux(
            ctor_type,
            Some(num_fields),
            false,
            false,
            |m, fields, _| {
                for (i, field) in fields.iter().enumerate() {
                    let field_name = fvar_user_name(m, field)?;
                    let field_desc =
                        if slean_init::core_data::init::prelude::name_has_macro_scopes(&field_name)
                        {
                            m!(format!("field #{}", i + 1))
                        } else {
                            m!("field `", field_name, "`")
                        };
                    let cx = Cx {
                        root_type: cx.root_type.clone(),
                        field_q: Some((ctor_name.clone(), field_desc)),
                    };
                    let field_type = infer_type(m, field)?;
                    check(m, &cx, st, &field_type)?;
                }
                Ok(())
            },
        )?;
    }
    Ok(())
}

fn usize_of(n: &Nat) -> usize {
    n.to_u64().map_or(usize::MAX, |n| n as usize)
}

fn fvar_user_name(m: &mut MetaM<'_>, x: &Expr) -> R<Name> {
    let d = m.get_fvar_local_decl(x)?;
    Ok(local_decl_user_name(&d))
}

/// `checkWithPtrEqType type`: checks that pointer equality implies equality for values of
/// `type`, and throws otherwise.
pub fn check_with_ptr_eq_type(m: &mut MetaM<'_>, ty: Expr) -> R<()> {
    m.with_transparency(TransparencyMode::All, |m| {
        let cx = Cx {
            root_type: ty.clone(),
            field_q: None,
        };
        let mut st = St::empty();
        check(m, &cx, &mut st, &ty)
    })
}

/// The entries at their compiled signatures.
pub mod exports {
    use super::*;
    use lean_types::lean::compiler::lcnf::with_ptr_eq::{Context, ContextApi};
    use lean_types::monad::WithPtrEqM;

    fn cx_of(c: &Context) -> Cx {
        use lean_types::ProdApi;
        Cx {
            root_type: c.root_type().clone(),
            field_q: c
                .field_q()
                .get()
                .map(|p| (p.fst().clone(), p.snd().clone())),
        }
    }
    /// `f` over the handle's context and state (written back after, also when `f` throws).
    fn with_m<T>(
        m: &mut WithPtrEqM<'_>,
        f: impl FnOnce(&mut MetaM<'_>, &Cx, &mut St) -> R<T>,
    ) -> R<T> {
        let cx = cx_of(m.ctx());
        let mut st = m.get_state();
        let r = f(m.inner_mut(), &cx, &mut st);
        m.state().set(st);
        r
    }

    /// `checkWithPtrEqType type`.
    #[lean_obj::lean_export("Lean.Compiler.LCNF.checkWithPtrEqType", boxed)]
    pub fn check_with_ptr_eq_type(m: &mut MetaM<'_>, ty: Expr) -> R<()> {
        super::check_with_ptr_eq_type(m, ty)
    }
    /// `WithPtrEq.check type`.
    #[lean_obj::lean_export("_private.Lean.Compiler.LCNF.WithPtrEq.0.Lean.Compiler.LCNF.WithPtrEq.check", owned_slots = [4], boxed)]
    pub fn check(m: &mut WithPtrEqM<'_>, ty: Expr) -> R<()> {
        with_m(m, |m, cx, st| super::check(m, cx, st, &ty))
    }
    /// `WithPtrEq.check.checkInductive type val us args`.
    #[lean_obj::lean_export(
        "_private.Lean.Compiler.LCNF.WithPtrEq.0.Lean.Compiler.LCNF.WithPtrEq.check.checkInductive",
        boxed
    )]
    pub fn check_inductive(
        m: &mut WithPtrEqM<'_>,
        ty: Expr,
        val: InductiveVal,
        us: List<Level>,
        args: LArray<Expr>,
    ) -> R<()> {
        let args: Vec<Expr> = args.iter().cloned().collect();
        with_m(m, |m, cx, st| {
            super::check_inductive(m, cx, st, &ty, &val, &us, &args)
        })
    }
    /// `WithPtrEq.check.throwStuck type`.
    #[lean_obj::lean_export(
        "_private.Lean.Compiler.LCNF.WithPtrEq.0.Lean.Compiler.LCNF.WithPtrEq.check.throwStuck",
        boxed
    )]
    pub fn throw_stuck(m: &mut WithPtrEqM<'_>, ty: Expr) -> R<()> {
        with_m(m, |m, cx, _| super::throw_stuck(m, cx, &ty))
    }
    /// `WithPtrEq.throwUnsupported type reason`.
    #[lean_obj::lean_export("_private.Lean.Compiler.LCNF.WithPtrEq.0.Lean.Compiler.LCNF.WithPtrEq.throwUnsupported", erased = [0], boxed, red_arg(x1, x2, x3 borrowed, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, x8 borrowed, void), red_arg_boxed)]
    pub fn throw_unsupported(
        m: &mut WithPtrEqM<'_>,
        ty: Expr,
        reason: MessageData,
    ) -> R<lean_obj::Obj> {
        with_m(m, |m, cx, _| super::throw_unsupported(m, cx, &ty, reason))
    }
}
