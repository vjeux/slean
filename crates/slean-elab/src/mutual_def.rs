//! Port of Lean v4.36.0's `src/Lean/Elab/MutualDef.lean` (Copyright Microsoft Corporation, Apache
//! 2.0): the header checks of mutual definitions and their helpers. Header and body elaboration,
//! the closure computation and `elabMutualDef` stay compiled for now.

use crate::def_view::{def_kind_is_example, def_kind_is_theorem};
use crate::options::name_of;
use lean_calls::lean::message::string_to_message_data;
use lean_obj::closure::Closure;
use lean_obj::{HashEq, LArray, LString, LeanLazy, Nat, Obj, Value};
use lean_types::init::prelude::Name;
use lean_types::lean::elab::decl_modifiers::{Modifiers, ModifiersApi};
use lean_types::lean::elab::def_view::{DefKind, DefView, DefViewApi, DefViewElabHeaderDataApi};
use lean_types::lean::elab::mutual_def::{DefViewElabHeader, DefViewElabHeaderApi};
use lean_types::lean::exception::{Exception, ExceptionApi, ExceptionView};
use lean_types::lean::expr::Expr;
use lean_types::lean::message::{MessageData, MessageDataApi};
use lean_types::monad::{MetaFamily, MetaM, TermM};
use lean_types::prelude::*;
use lean_types::{List, ListApi, Option as LOption, OptionApi};

type Result<T> = core::result::Result<T, Exception>;

fn text(s: &str) -> MessageData {
    string_to_message_data(LString::new(s))
}

fn throw_error<T>(m: &mut TermM<'_>, msg: &str) -> Result<T> {
    lean_calls::lean::elab::term::term_elab_m::term_throw_error(m, text(msg))
        .map(|_| unreachable!("throwError returns no value"))
}

fn name_beq(a: &Name, b: &Name) -> bool {
    <lean_types::init::prelude::kinds::Name as HashEq>::lean_beq(a.as_obj(), b.as_obj())
}

static INFER_DEF_TYPE_FAILED: LeanLazy<Name> =
    LeanLazy::new(|| name_of(&["lean", "inferDefTypeFailed"]));
static OF_NAT: LeanLazy<Name> = LeanLazy::new(|| name_of(&["OfNat"]));
static OF_NAT_OF_NAT: LeanLazy<Name> = LeanLazy::new(|| name_of(&["OfNat", "ofNat"]));
static NAT: LeanLazy<Name> = LeanLazy::new(|| name_of(&["Nat"]));

/// `checkModifiers m₁ m₂`: mutual definitions agree on `unsafe`, `noncomputable` and `partial`.
pub fn check_modifiers(m: &mut TermM<'_>, m1: &Modifiers, m2: &Modifiers) -> Result<()> {
    use crate::decl_modifiers::{modifiers_is_noncomputable, modifiers_is_partial};
    if m1.is_unsafe() != m2.is_unsafe() {
        return throw_error(m, "cannot mix unsafe and safe definitions");
    }
    if modifiers_is_noncomputable(m1) != modifiers_is_noncomputable(m2) {
        return throw_error(m, "cannot mix computable and non-computable definitions");
    }
    if modifiers_is_partial(m1) != modifiers_is_partial(m2) {
        return throw_error(m, "cannot mix partial and non-partial definitions");
    }
    Ok(())
}

/// `checkKinds k₁ k₂`: mutual definitions are all examples, all theorems, or neither.
pub fn check_kinds(m: &mut TermM<'_>, k1: DefKind, k2: DefKind) -> Result<()> {
    if def_kind_is_example(k1) != def_kind_is_example(k2) {
        return throw_error(m, "cannot mix examples and definitions");
    }
    if def_kind_is_theorem(k1) != def_kind_is_theorem(k2) {
        return throw_error(m, "cannot mix theorems and definitions");
    }
    Ok(())
}

fn list_name_beq(a: &List<Name>, b: &List<Name>) -> bool {
    let (va, vb): (Vec<&Name>, Vec<&Name>) = (a.iter().collect(), b.iter().collect());
    va.len() == vb.len() && va.iter().zip(vb.iter()).all(|(x, y)| name_beq(x, y))
}

/// `check prevHeaders newHeader`: the new header's modifiers are valid and agree with the first
/// header's.
pub fn check(
    m: &mut TermM<'_>,
    prev_headers: &LArray<DefViewElabHeader>,
    new_header: &DefViewElabHeader,
) -> Result<()> {
    use crate::decl_modifiers::{
        modifiers_is_meta, modifiers_is_noncomputable, modifiers_is_partial,
    };
    let view = new_header.to_def_view();
    let (kind, mods) = (view.kind(), view.modifiers());
    let thm = def_kind_is_theorem(kind);
    if thm && mods.is_unsafe() {
        return throw_error(m, "'unsafe' theorems are not allowed");
    }
    if thm && modifiers_is_partial(mods) {
        return throw_error(
            m,
            "'partial' theorems are not allowed, 'partial' is a code generation directive",
        );
    }
    if thm && modifiers_is_meta(mods) {
        return throw_error(
            m,
            "'meta' theorems are not allowed, 'meta' is a code generation directive",
        );
    }
    if thm && modifiers_is_noncomputable(mods) {
        return throw_error(
            m,
            "'theorem' subsumes 'noncomputable', code is not generated for theorems",
        );
    }
    if modifiers_is_noncomputable(mods) && modifiers_is_partial(mods) {
        return throw_error(m, "'noncomputable partial' is not allowed");
    }
    if modifiers_is_partial(mods) && mods.is_unsafe() {
        return throw_error(m, "'unsafe' subsumes 'partial'");
    }
    let Some(first) = prev_headers.get(0) else {
        return Ok(());
    };
    let r = (|| -> Result<()> {
        if !list_name_beq(
            new_header.to_def_view_elab_header_data().level_names(),
            first.to_def_view_elab_header_data().level_names(),
        ) {
            return throw_error(m, "universe parameters mismatch");
        }
        check_modifiers(m, mods, first.to_def_view().modifiers())?;
        check_kinds(m, kind, first.to_def_view().kind())
    })();
    match r {
        Ok(()) => Ok(()),
        Err(ex) => match ex.view() {
            ExceptionView::Error { r#ref, msg } => Err(Exception::error(
                r#ref.clone(),
                MessageData::compose(
                    text("invalid mutually recursive definitions, "),
                    msg.clone(),
                ),
            )),
            _ => Err(ex),
        },
    }
}

/// `registerFailedToInferDefTypeInfo type view`: the error to report if the declaration's type
/// stays a metavariable.
pub fn register_failed_to_infer_def_type_info(
    m: &mut TermM<'_>,
    r#type: &Expr,
    view: DefView,
) -> Result<()> {
    use lean_calls::init::prelude::get_arg;
    let r#ref = match view.type_q().get() {
        Some(t) => t.clone(),
        None => match view.kind() {
            DefKind::Example => get_arg(view.r#ref(), &Nat::from_u64(0)),
            DefKind::Instance => get_arg(view.r#ref(), &Nat::from_u64(1)),
            _ => view.decl_id().clone(),
        },
    };
    let decl = || lean_calls::lean::message::of_syntax(view.decl_id().clone());
    let quoted =
        |pre: &str| MessageData::compose(MessageData::compose(text(pre), decl()), text("`"));
    let msg = match view.kind() {
        DefKind::Example => text("example"),
        DefKind::Instance => {
            let original = matches!(
                lean_calls::init::prelude::get_head_info(view.decl_id()).view(),
                lean_types::init::prelude::SourceInfoView::Original { .. }
            );
            if original {
                quoted("instance `")
            } else {
                text("instance")
            }
        }
        DefKind::Theorem => quoted("theorem `"),
        _ => quoted("definition `"),
    };
    let msg = lean_calls::lean::message::tag_with_error_name(
        MessageData::compose(text("Failed to infer type of "), msg),
        INFER_DEF_TYPE_FAILED.get().clone(),
    );
    crate::term::term_elab_m::register_custom_error_if_mvar(m, r#type, r#ref, msg)
}

/// `isMultiConstant? views` / `isExampleParams? views`: the binder names of a single `kind`
/// declaration whose binders are all identifiers.
fn single_with_ident_binders(views: &LArray<DefView>, kind: DefKind) -> LOption<List<Name>> {
    if views.len() != 1 {
        return LOption::none();
    }
    let v = views.get(0).expect("one view");
    let args = lean_calls::init::prelude::get_args(v.binders());
    if v.kind() == kind && args.len() > 0 && args.iter().all(lean_calls::init::prelude::is_ident) {
        LOption::some(List::from_vec(
            args.iter().map(lean_calls::init::prelude::get_id).collect(),
        ))
    } else {
        LOption::none()
    }
}

/// `isMultiConstant? views`: `opaque a b c : T` read as three binders.
pub fn is_multi_constant_q(views: &LArray<DefView>) -> LOption<List<Name>> {
    single_with_ident_binders(views, DefKind::Opaque)
}

/// `isExampleParams? views`: `example a b c : T := v` read as three binders.
pub fn is_example_params_q(views: &LArray<DefView>) -> LOption<List<Name>> {
    single_with_ident_binders(views, DefKind::Example)
}

/// `cleanupOfNat type`: `OfNat T (OfNat.ofNat Nat n ..)` becomes `OfNat T n` (for instance types).
pub fn cleanup_of_nat(m: &mut MetaM<'_>, r#type: Expr) -> Result<Expr> {
    use lean_types::lean::meta::transform::{TransformStep, TransformStepApi};
    let pre = Closure::from_monadic_fn::<MetaFamily>(1, |m, args| {
        let e = Expr::cast_ref(&args[0]).clone();
        (|| -> Result<Obj> {
            use lean_calls::lean::expr::{
                app_arg_bang, app_fn_bang, get_app_args, is_app_of_arity, is_const_of,
            };
            let cont = || TransformStep::r#continue(LOption::none()).into_obj();
            if !is_app_of_arity(&e, OF_NAT.get(), Nat::from_u64(2)) {
                return Ok(cont());
            }
            let arg =
                lean_calls::lean::meta::basic::instantiate_m_vars_profiling(m, app_arg_bang(&e))?;
            if !is_app_of_arity(&arg, OF_NAT_OF_NAT.get(), Nat::from_u64(3)) {
                return Ok(cont());
            }
            let arg_args = get_app_args(arg);
            let a0 = arg_args
                .get(0)
                .cloned()
                .expect("OfNat.ofNat has three arguments");
            if !is_const_of(&a0, NAT.get()) {
                return Ok(cont());
            }
            let a1 = arg_args
                .get(1)
                .cloned()
                .expect("OfNat.ofNat has three arguments");
            let e_new = lean_calls::lean::expr::mk_app(app_fn_bang(&e), a1);
            Ok(TransformStep::done(e_new).into_obj())
        })()
        .map_err(|e| e.into_obj())
    });
    let post = Closure::from_monadic_fn::<MetaFamily>(1, |_m, args| {
        Ok(TransformStep::done(Expr::cast_ref(&args[0]).clone()).into_obj())
    });
    lean_calls::lean::elab::mutual_def::transform_at_cleanup_of_nat(
        m,
        r#type,
        pre.into_obj(),
        post.into_obj(),
        false,
        false,
    )
}

/// `isExample views`.
pub fn is_example(views: &LArray<DefView>) -> bool {
    views.iter().any(|v| def_kind_is_example(v.kind()))
}

/// `isTheorem views`.
pub fn is_theorem(views: &LArray<DefView>) -> bool {
    views.iter().any(|v| def_kind_is_theorem(v.kind()))
}

/// `getAllUserLevelNames headers`: the first header's universe names (they all agree).
pub fn get_all_user_level_names(headers: &LArray<DefViewElabHeader>) -> List<Name> {
    match headers.get(0) {
        Some(h) => h.to_def_view_elab_header_data().level_names().clone(),
        None => List::nil(),
    }
}

static SORRY_AX: LeanLazy<Name> = LeanLazy::new(|| name_of(&["sorryAx"]));

/// `useProofAsSorry k`: a theorem's proof is replaced by `sorry` under `debug.proofAsSorry` (when
/// `sorryAx` exists).
pub fn use_proof_as_sorry(m: &mut lean_types::monad::CoreM<'_>, k: DefKind) -> Result<bool> {
    use lean_types::lean::core_m::StateApi as _;
    use lean_types::lean::data::options::OptionApi as _;
    if def_kind_is_theorem(k) {
        let opts = lean_calls::lean::core_m::checked_options(m.ctx());
        let decl = lean_calls::lean::elab::mutual_def::PROOF_AS_SORRY.get();
        if crate::options::get_bool_option(&opts, decl.name(), decl.def_value().get()) {
            let env = m.with_state(|s| s.env().clone());
            if lean_calls::lean::environment::contains(env, SORRY_AX.get().clone(), false) {
                return Ok(true);
            }
        }
    }
    Ok(false)
}
