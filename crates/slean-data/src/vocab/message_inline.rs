//! Lean/Message.lean: `inlineExpr` and `inlineExprTrailing`, whose `.lazy` messages close over
//! the expression with Lean's own lambdas (exported from here, so the closures are ordinary Lean
//! closures), and `MessageData.ofExpr`'s `hasSyntheticSorry` lambda they share.

use super::message::{indent_d, message_of_format};
use super::message_format::message_lazy;
use lean_obj::closure::Closure;
use lean_obj::{LString, LeanLazy, Nat, Obj, Value};
use lean_types::init::data::format::basic::{Format, FormatApi};
use lean_types::lean::data::pp_context::PPContext;
use lean_types::lean::expr::Expr;
use lean_types::lean::message::{MessageData, MessageDataApi};
use lean_types::lean::metavar_context::MetavarContext;
use lean_types::prelude::*;

lean_obj::import! {
    /// `inlineExpr e maxInlineLength`'s rendering, over `e` and `maxInlineLength`.
    pap fn inline_lam_0_pap(e: Obj, max: Obj) -> Closure = "l_Lean_inlineExpr___lam__0___boxed" / 4;
    /// `inlineExpr e`'s message without a context, over `e`.
    pap fn inline_lam_2_pap(e: Obj) -> Closure = "l_Lean_inlineExpr___lam__2___boxed" / 3;
    /// `inlineExprTrailing e maxInlineLength`'s rendering, over `e` and `maxInlineLength`.
    pap fn trailing_lam_0_pap(e: Obj, max: Obj) -> Closure = "l_Lean_inlineExprTrailing___lam__0___boxed" / 4;
    /// `inlineExprTrailing e`'s message without a context, over `e`.
    pap fn trailing_lam_2_pap(e: Obj) -> Closure = "l_Lean_inlineExprTrailing___lam__2___boxed" / 3;
    /// `fun mctx => (instantiateMVarsCore mctx e).1.hasSyntheticSorry`, over `e`.
    pap fn of_expr_lam_0_pap(e: Obj) -> Closure = "l_Lean_MessageData_ofExpr___lam__0___boxed" / 2;
}

fn text(s: &str) -> MessageData {
    message_of_format(Format::text(LString::new(s)))
}

// The closed terms (spec 002 FR16).
static OPEN: LeanLazy<MessageData> = LeanLazy::new(|| text(" `"));
static CLOSE_SPACE: LeanLazy<MessageData> = LeanLazy::new(|| text("` "));
static CLOSE: LeanLazy<MessageData> = LeanLazy::new(|| text("`"));
static NEWLINE: LeanLazy<MessageData> = LeanLazy::new(|| text("\n"));

/// `render.positions.length > maxInlineLength || render.any (· == '\n')`.
fn too_long(render: &LString, max: &Nat) -> bool {
    let s = render.as_str();
    let n = Nat::from_u64(s.chars().count() as u64);
    *max < n || s.contains('\n')
}

/// `" `" ++ msg ++ close`.
fn quoted(msg: MessageData, close: &MessageData) -> MessageData {
    MessageData::compose(MessageData::compose(OPEN.get().clone(), msg), close.clone())
}

/// The exported lambdas.
pub mod lambdas {
    use super::*;

    fn render(e: Obj, max: &Obj, ctx: &Obj, trailing: bool) -> MessageData {
        let msg = super::super::message_format::of_expr_port(Expr::from_obj(e));
        let r =
            lean_calls::lean::message::format_expensively(PPContext::cast_ref(ctx), msg.clone());
        if too_long(&r, Nat::cast_ref(max)) {
            if trailing {
                indent_d(msg)
            } else {
                MessageData::compose(indent_d(msg), NEWLINE.get().clone())
            }
        } else if trailing {
            quoted(msg, CLOSE.get())
        } else {
            quoted(msg, CLOSE_SPACE.get())
        }
    }

    /// `inlineExpr`'s `fun ctx => do …` (BaseIO).
    pub fn inline_lam_0(e: Obj, max: &Obj, ctx: &Obj) -> Obj {
        render(e, max, ctx, false).into_obj()
    }

    /// `inlineExpr`'s `fun () => return " `" ++ MessageData.ofExpr e ++ "` "` (BaseIO).
    pub fn inline_lam_2(e: Obj, _unit: Obj) -> Obj {
        quoted(
            super::super::message_format::of_expr_port(Expr::from_obj(e)),
            CLOSE_SPACE.get(),
        )
        .into_obj()
    }

    /// `inlineExprTrailing`'s `fun ctx => do …` (BaseIO).
    pub fn trailing_lam_0(e: Obj, max: &Obj, ctx: &Obj) -> Obj {
        render(e, max, ctx, true).into_obj()
    }

    /// `inlineExprTrailing`'s `fun () => return " `" ++ MessageData.ofExpr e ++ "`"` (BaseIO).
    pub fn trailing_lam_2(e: Obj, _unit: Obj) -> Obj {
        quoted(
            super::super::message_format::of_expr_port(Expr::from_obj(e)),
            CLOSE.get(),
        )
        .into_obj()
    }

    /// `MessageData.ofExpr`'s `fun mctx => (instantiateMVarsCore mctx e).1.hasSyntheticSorry`.
    pub fn of_expr_lam_0(e: Obj, mctx: Obj) -> u8 {
        let r = lean_calls::lean::metavar_context::instantiate_m_vars_core(
            MetavarContext::from_obj(mctx),
            Expr::from_obj(e),
        );
        crate::util::sorry::has_synthetic_sorry(r.fst()) as u8
    }
}

/// `inlineExpr e maxInlineLength`.
pub fn inline_expr(e: Expr, max: Nat) -> MessageData {
    message_lazy(
        inline_lam_0_pap(e.clone().into_obj(), max.into_obj()).into_obj(),
        of_expr_lam_0_pap(e.clone().into_obj()).into_obj(),
        inline_lam_2_pap(e.into_obj()).into_obj(),
    )
}

/// `inlineExprTrailing e maxInlineLength`.
pub fn inline_expr_trailing(e: Expr, max: Nat) -> MessageData {
    message_lazy(
        trailing_lam_0_pap(e.clone().into_obj(), max.into_obj()).into_obj(),
        of_expr_lam_0_pap(e.clone().into_obj()).into_obj(),
        trailing_lam_2_pap(e.into_obj()).into_obj(),
    )
}
