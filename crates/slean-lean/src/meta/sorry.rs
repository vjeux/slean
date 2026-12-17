//! Port of Lean v4.36.0's `src/Lean/Meta/Sorry.lean` (Copyright Lean FRO, Apache 2.0) on
//! SAFETY.md's safe API: the pure readers of labeled `sorry`s (`SorryLabelView.decode?`,
//! `isLabeledSorry?`, `Expr.getSorry?`) and the builders (`mkSorry`, `mkLabeledSorry`,
//! `SorryLabelView.encode`). The `forEachSorryM` traversals stay compiled.

#![forbid(unsafe_code)]

use crate::core::rt::views::*;
use lean_obj::Nat;
use lean_types::lean::data::declaration_range::{
    DeclarationLocation, DeclarationLocationApi as _, DeclarationRange, DeclarationRangeApi as _,
};
use lean_types::lean::data::position::{Position, PositionApi as _};
use lean_types::lean::meta::sorry::{SorryLabelView, SorryLabelViewApi as _};

crate::static_name! {
    N_LEAN_NAME = "Lean.Name";
    N_UNIT = "Unit";
    N_BOOL_TRUE = "Bool.true";
    N_BOOL_FALSE = "Bool.false";
    N_SORRY_SUFFIX = "_sorry";
    N_TAG = "tag";
    N_SORRY_AX = "sorryAx";
    N_FUNCTION_CONST = "Function.const";
    N_UNIT_UNIT = "Unit.unit";
}

/// `SorryLabelView.decode? name`.
pub fn decode_q(name: &Name) -> Option<SorryLabelView> {
    if !slean_init::core_data::init::prelude::name_has_macro_scopes(name) {
        return None;
    }
    let erased = slean_init::core_data::init::prelude::name_erase_macro_scopes(name);
    let NameView::Str { pre, str: s } = erased.view() else {
        return None;
    };
    if s.as_str() != "_sorry" {
        return None;
    }
    // `.num (.num (.num (.num (.num (.num module posLine) posCol) endLine) endCol) charUtf16) endCharUtf16`.
    let mut nums: Vec<Nat> = Vec::with_capacity(6);
    let mut cur = pre.clone();
    for _ in 0..6 {
        let NameView::Num { pre, i } = cur.view() else {
            return None;
        };
        nums.push(i.clone());
        let p = pre.clone();
        cur = p;
    }
    let (end_char, char_utf16, end_col, end_line, pos_col, pos_line) = (
        nums[0].clone(),
        nums[1].clone(),
        nums[2].clone(),
        nums[3].clone(),
        nums[4].clone(),
        nums[5].clone(),
    );
    let range = DeclarationRange::mk(
        Position::mk(pos_line, pos_col),
        char_utf16,
        Position::mk(end_line, end_col),
        end_char,
    );
    Some(SorryLabelView::mk(lean_types::Option::some(
        DeclarationLocation::mk(cur, range),
    )))
}

/// `isLabeledSorry? e`.
pub fn is_labeled_sorry_q(e: &Expr) -> Option<SorryLabelView> {
    if !matches!(e.get_app_fn().view(), ExprView::Const { decl_name, .. } if decl_name == N_SORRY_AX.get())
    {
        return None;
    }
    let args = e.get_app_args();
    if args.len() < 3 {
        return None;
    }
    let arg = &args[2];
    if let Some(tag) = crate::data::util::recognizers::name_q(arg.clone()).get() {
        return decode_q(tag);
    }
    if !crate::data::vocab::expr::is_app_of_arity(arg, N_FUNCTION_CONST.get(), Nat::small(4)) {
        return None;
    }
    let a = arg.get_app_args();
    if !crate::data::vocab::expr::is_app_of_arity(&a[2], N_UNIT_UNIT.get(), Nat::small(0)) {
        return None;
    }
    let tag = crate::data::util::recognizers::name_q(a[3].clone())
        .get()
        .cloned()?;
    decode_q(&tag)
}

/// `e.getSorry?`.
pub fn get_sorry_q(e: &Expr) -> Option<Expr> {
    if !crate::data::util::sorry::is_sorry(e) {
        return None;
    }
    let n = e.get_app_num_args();
    let k = if is_labeled_sorry_q(e).is_some() {
        n.saturating_sub(3)
    } else {
        n.saturating_sub(2)
    };
    Some(crate::data::vocab::expr::get_bounded_app_fn(
        Nat::small(k),
        e,
    ))
}

// ---------------------------------------------------------------------------------------------
// The builders

use crate::meta::basic::{MetaM, MetaOps as _};
use crate::meta::imports::MetaResult;
use lean_types::lean::expr::BinderInfo;

fn cnst(n: &Name, us: Vec<Level>) -> Expr {
    Expr::r#const(
        n.clone(),
        us.into_iter()
            .rev()
            .fold(lean_types::List::nil(), |l, u| lean_types::List::cons(u, l)),
    )
}

/// `Elab.throwAbortCommand`: the internal `abortCommand` exception.
fn throw_abort_command<T>() -> MetaResult<T> {
    use lean_types::lean::data::kv_map::{KVMap, KVMapApi as _};
    use lean_types::lean::exception::{Exception, ExceptionApi as _};
    let id = crate::lean_globals::lean::elab::exception::ABORT_COMMAND_EXCEPTION_ID
        .get()
        .clone();
    Err(Exception::internal(id, KVMap::mk(lean_types::List::nil())))
}

/// `mkSorry type synthetic`: `sorryAx type synthetic`, aborting the command before `sorryAx`
/// exists (bootstrapping).
pub fn mk_sorry(m: &mut MetaM<'_>, ty: Expr, synthetic: bool) -> MetaResult<Expr> {
    if !crate::meta::imports::environment_contains(&m.env(), N_SORRY_AX.get(), true) {
        return throw_abort_command();
    }
    let u = crate::meta::infer_type::get_level(m, &ty)?;
    let b = cnst(
        if synthetic {
            N_BOOL_TRUE.get()
        } else {
            N_BOOL_FALSE.get()
        },
        vec![],
    );
    Ok(Expr::app(Expr::app(cnst(N_SORRY_AX.get(), vec![u]), ty), b))
}

/// `SorryLabelView.encode view`: the module and the range's positions as numeric components,
/// then `_sorry`, under a fresh macro scope.
pub fn sorry_label_view_encode(
    c: &mut crate::core::rt::core_m::CoreM<'_>,
    view: &SorryLabelView,
) -> MetaResult<Name> {
    let name = match view.module_q().get() {
        Some(loc) => {
            let r = loc.range();
            [
                r.pos().line(),
                r.pos().column(),
                r.end_pos().line(),
                r.end_pos().column(),
                r.char_utf16(),
                r.end_char_utf16(),
            ]
            .into_iter()
            .fold(loc.module().clone(), |n, k| Name::num(n, k.clone()))
        }
        None => Name::anonymous(),
    };
    crate::env::core_m_ops::mk_fresh_user_name(c, Name::str(name, lean_obj::LString::new("_sorry")))
}

/// `mkLabeledSorry type synthetic unique`.
pub fn mk_labeled_sorry(
    m: &mut MetaM<'_>,
    ty: Expr,
    synthetic: bool,
    unique: bool,
) -> MetaResult<Expr> {
    use crate::core::rt::core_m::CoreOps as _;
    use lean_types::lean::core_m::{ColdApi as _, ContextApi as _};
    use lean_types::lean::data::lsp::basic_aux::PositionApi as _;
    if !crate::meta::imports::environment_contains(&m.env(), N_LEAN_NAME.get(), true) {
        return throw_abort_command();
    }
    let r = m.inner().ref_();
    let start = slean_init::core_data::init::prelude::syntax_get_pos_q(&r, false);
    let stop = slean_init::core_data::init::prelude::syntax_get_tail_pos_q(&r, false);
    let view = match (start.get(), stop.get()) {
        (Some(s), Some(e)) => {
            let fm = m.inner().ctx().to_cold().file_map().clone();
            let range = DeclarationRange::mk(
                crate::data::data::position::to_position(fm.clone(), s),
                crate::data::data::lsp_utf16::utf8_pos_to_lsp_pos(fm.clone(), s)
                    .character()
                    .clone(),
                crate::data::data::position::to_position(fm.clone(), e),
                crate::data::data::lsp_utf16::utf8_pos_to_lsp_pos(fm, e)
                    .character()
                    .clone(),
            );
            let module = crate::env::environment::main_module(&m.env());
            SorryLabelView::mk(lean_types::Option::from_option(Some(
                DeclarationLocation::mk(module, range),
            )))
        }
        _ => SorryLabelView::mk(lean_types::Option::from_option(None)),
    };
    let tag = sorry_label_view_encode(m.inner_mut(), &view)?;
    let tag_expr = crate::data::vocab::to_expr::name_to_expr_aux(tag);
    if unique {
        let fty = Expr::forall_e(
            N_TAG.get().clone(),
            cnst(N_LEAN_NAME.get(), vec![]),
            ty,
            BinderInfo::Default,
        );
        let e = mk_sorry(m, fty, synthetic)?;
        Ok(Expr::app(e, tag_expr))
    } else {
        let fty = Expr::forall_e(
            N_TAG.get().clone(),
            cnst(N_UNIT.get(), vec![]),
            ty,
            BinderInfo::Default,
        );
        let e = mk_sorry(m, fty, synthetic)?;
        let one = Level::succ(Level::zero());
        let tag2 = [
            cnst(N_UNIT.get(), vec![]),
            cnst(N_LEAN_NAME.get(), vec![]),
            cnst(N_UNIT_UNIT.get(), vec![]),
            tag_expr,
        ]
        .into_iter()
        .fold(
            cnst(N_FUNCTION_CONST.get(), vec![one.clone(), one]),
            Expr::app,
        );
        Ok(Expr::app(e, tag2))
    }
}

/// The compiled entries.
pub mod exports {

    #[lean_obj::lean_export("Lean.Meta.mkSorry", boxed)]
    pub fn mk_sorry(
        m: &mut crate::meta::basic::MetaM<'_>,
        ty: Expr,
        synthetic: bool,
    ) -> crate::meta::imports::MetaResult<Expr> {
        super::mk_sorry(m, ty, synthetic)
    }
    #[lean_obj::lean_export("Lean.Meta.SorryLabelView.encode", boxed)]
    pub fn sorry_label_view_encode(
        c: &mut crate::core::rt::core_m::CoreM<'_>,
        view: SorryLabelView,
    ) -> crate::meta::imports::MetaResult<Name> {
        super::sorry_label_view_encode(c, &view)
    }
    #[lean_obj::lean_export("Lean.Meta.mkLabeledSorry", boxed)]
    pub fn mk_labeled_sorry(
        m: &mut crate::meta::basic::MetaM<'_>,
        ty: Expr,
        synthetic: bool,
        unique: bool,
    ) -> crate::meta::imports::MetaResult<Expr> {
        super::mk_labeled_sorry(m, ty, synthetic, unique)
    }
    use super::*;

    #[lean_obj::lean_export("Lean.Meta.SorryLabelView.decode?", boxed)]
    pub fn decode_q(name: &Name) -> lean_types::Option<SorryLabelView> {
        lean_types::Option::from_option(super::decode_q(name))
    }
    #[lean_obj::lean_export("Lean.Meta.isLabeledSorry?", boxed)]
    pub fn is_labeled_sorry_q(e: &Expr) -> lean_types::Option<SorryLabelView> {
        lean_types::Option::from_option(super::is_labeled_sorry_q(e))
    }
    #[lean_obj::lean_export("Lean.Expr.getSorry?", boxed)]
    pub fn get_sorry_q(e: &Expr) -> lean_types::Option<Expr> {
        lean_types::Option::from_option(super::get_sorry_q(e))
    }
}
