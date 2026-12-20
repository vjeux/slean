//! The hand-written instances of Lean v4.37.0's Meta modules (Copyright Microsoft Corporation and
//! Lean FRO, Apache 2.0), built from their sources as the modules' globals (spec 002 FR16).
//! Each instance object is built from `import!` paps of exported
//! functions: the Rust ports of the compiled `_lam_N` lambdas its fields close over (`lams`,
//! ported as their own entries), or the named functions it applies, never a Rust closure, so the
//! object compacts if it lands in an environment extension. Derived instances are lean-derive's,
//! never built here. Sources: `Lean/Meta/RecursorInfo.lean`,
//! `Lean/Meta/TransparencyMode.lean`, `Lean/Meta/DiscrTree/Basic.lean`, `Lean/Meta/Instances.lean`,
//! `Lean/Meta/TryThis.lean`, `Lean/Meta/Hint.lean`, `Lean/Meta/CoeAttr.lean`,
//! `Lean/Meta/ReduceEval.lean`, `Lean/Meta/Basic.lean`.

#![forbid(unsafe_code)]

use crate::core::rt::views::*;
use crate::meta::basic::{MetaM, MetaOps as _};
use crate::meta::imports::MetaResult;
use lean_obj::closure::Closure;
use lean_obj::{LString, Nat, Obj, Value};
use lean_types::init::data::format::basic::Format;
use lean_types::lean::meta::discr_tree::types::{Key, KeyView};
use lean_types::lean::to_expr::ToExpr;

crate::static_name! {
    N_KEY = "Lean.Meta.DiscrTree.Key";
    N_KEY_CONST = "Lean.Meta.DiscrTree.Key.const";
    N_KEY_FVAR = "Lean.Meta.DiscrTree.Key.fvar";
    N_KEY_LIT = "Lean.Meta.DiscrTree.Key.lit";
    N_KEY_STAR = "Lean.Meta.DiscrTree.Key.star";
    N_KEY_OTHER = "Lean.Meta.DiscrTree.Key.other";
    N_KEY_ARROW = "Lean.Meta.DiscrTree.Key.arrow";
    N_KEY_PROJ = "Lean.Meta.DiscrTree.Key.proj";
    N_FVAR_ID_MK = "Lean.FVarId.mk";
    N_LITERAL_NAT_VAL = "Lean.Literal.natVal";
    N_LITERAL_STR_VAL = "Lean.Literal.strVal";
    N_COE_FN_TYPE = "Lean.Meta.CoeFnType";
    N_COE_FN_TYPE_COE = "Lean.Meta.CoeFnType.coe";
    N_COE_FN_TYPE_COE_FUN = "Lean.Meta.CoeFnType.coeFun";
    N_COE_FN_TYPE_COE_SORT = "Lean.Meta.CoeFnType.coeSort";
    N_COE_FN_INFO = "Lean.Meta.CoeFnInfo";
    N_COE_FN_INFO_MK = "Lean.Meta.CoeFnInfo.mk";
}

/// The paps the instance objects are built from: the exported entries of `lams` and the named
/// functions the instances apply (a MetaM function's `___boxed` form takes its owned arguments).
mod paps {
    lean_obj::import! {
        pub pap fn to_string_recursor_univ_level_pos() -> lean_obj::closure::Closure =
            "l_Lean_Meta_instToStringRecursorUnivLevelPos___lam__0___boxed" / 1;
        pub pap fn transparency_mode_to_string() -> lean_obj::closure::Closure =
            "l_Lean_Meta_TransparencyMode_toString___boxed" / 1;
        pub pap fn key_format() -> lean_obj::closure::Closure = "l_Lean_Meta_DiscrTree_Key_format" / 1;
        pub pap fn to_expr_key() -> lean_obj::closure::Closure = "l_Lean_Meta_DiscrTree_instToExprKey___lam__0" / 1;
        pub pap fn to_format_instance_entry() -> lean_obj::closure::Closure =
            "l_Lean_Meta_instToFormatInstanceEntry___lam__0" / 1;
        pub pap fn try_this_to_message_data_suggestion_text() -> lean_obj::closure::Closure =
            "l_Lean_Meta_Tactic_TryThis_instToMessageDataSuggestionText___lam__0" / 1;
        pub pap fn try_this_coe_string_suggestion_text() -> lean_obj::closure::Closure =
            "l_Lean_Meta_Tactic_TryThis_instCoeStringSuggestionText___lam__0" / 1;
        pub pap fn try_this_to_message_data_suggestion() -> lean_obj::closure::Closure =
            "l_Lean_Meta_Tactic_TryThis_instToMessageDataSuggestion___lam__0" / 1;
        pub pap fn try_this_coe_suggestion_text_suggestion() -> lean_obj::closure::Closure =
            "l_Lean_Meta_Tactic_TryThis_instCoeSuggestionTextSuggestion___lam__0" / 1;
        pub pap fn hint_coe_suggestion_text_suggestion() -> lean_obj::closure::Closure =
            "l_Lean_Meta_Hint_instCoeSuggestionTextSuggestion___lam__0" / 1;
        pub pap fn hint_to_message_data_suggestion() -> lean_obj::closure::Closure =
            "l_Lean_Meta_Hint_instToMessageDataSuggestion___lam__0" / 1;
        pub pap fn to_expr_coe_fn_type() -> lean_obj::closure::Closure =
            "l_Lean_Meta_instToExprCoeFnType___lam__0___boxed" / 1;
        pub pap fn to_expr_coe_fn_info() -> lean_obj::closure::Closure = "l_Lean_Meta_instToExprCoeFnInfo___lam__0" / 1;
        pub pap fn reduce_eval_nat() -> lean_obj::closure::Closure = "l_Lean_Meta_instReduceEvalNat___private__1___boxed" / 6;
        pub pap fn reduce_eval_string() -> lean_obj::closure::Closure =
            "l_Lean_Meta_instReduceEvalString___private__1___boxed" / 6;
        pub pap fn reduce_eval_name() -> lean_obj::closure::Closure = "l_Lean_Meta_instReduceEvalName___private__1___boxed" / 6;
        pub pap fn reduce_eval_bool() -> lean_obj::closure::Closure = "l_Lean_Meta_instReduceEvalBool___private__1___boxed" / 6;
        pub pap fn reduce_eval_binder_info() -> lean_obj::closure::Closure =
            "l_Lean_Meta_instReduceEvalBinderInfo___private__1___boxed" / 6;
        pub pap fn reduce_eval_literal() -> lean_obj::closure::Closure =
            "l_Lean_Meta_instReduceEvalLiteral___private__1___boxed" / 6;
        pub pap fn reduce_eval_mvar_id() -> lean_obj::closure::Closure =
            "l_Lean_Meta_instReduceEvalMVarId___private__1___boxed" / 6;
        pub pap fn reduce_eval_level_mvar_id() -> lean_obj::closure::Closure =
            "l_Lean_Meta_instReduceEvalLevelMVarId___private__1___boxed" / 6;
        pub pap fn reduce_eval_fvar_id() -> lean_obj::closure::Closure =
            "l_Lean_Meta_instReduceEvalFVarId___private__1___boxed" / 6;
        pub pap fn get_lctx() -> lean_obj::closure::Closure = "l_Lean_Meta_instMonadLCtxMetaM___lam__0___boxed" / 5;
        pub pap fn get_mctx() -> lean_obj::closure::Closure = "l_Lean_Meta_instMonadMCtxMetaM___lam__0___boxed" / 5;
        pub pap fn modify_mctx() -> lean_obj::closure::Closure = "l_Lean_Meta_instMonadMCtxMetaM___lam__1___boxed" / 6;
        pub pap fn get_env() -> lean_obj::closure::Closure = "l_Lean_Meta_instMonadEnvMetaM___lam__0___boxed" / 5;
        pub pap fn modify_env() -> lean_obj::closure::Closure = "l_Lean_Meta_instMonadEnvMetaM___lam__1___boxed" / 6;
        pub pap fn save_state() -> lean_obj::closure::Closure = "l_Lean_Meta_saveState___boxed" / 5;
        pub pap fn restore_state() -> lean_obj::closure::Closure =
            "l_Lean_Meta_instMonadBacktrackSavedStateMetaM___lam__0___boxed" / 6;
    }
}

// -------------------------------------------------------------------------------------------------
// Values the lambdas compute

/// `toString` of a `RecursorUnivLevelPos`: `motive` is `"<motive-univ>"`, `majorType idx` is
/// `toString idx`.
fn univ_level_pos_string(
    p: &lean_types::lean::meta::recursor_info::RecursorUnivLevelPos,
) -> LString {
    use lean_types::lean::meta::recursor_info::RecursorUnivLevelPosView;
    match p.view() {
        RecursorUnivLevelPosView::Motive => LString::new("<motive-univ>"),
        RecursorUnivLevelPosView::MajorType { idx } => {
            slean_init::core_data::init::data::repr::nat_repr_fast(idx.clone())
        }
        _ => unreachable!(),
    }
}

fn cnst(n: &Name) -> Expr {
    Expr::r#const(n.clone(), lean_types::List::nil())
}

/// `toExpr` of `Name` (`Name.toExprAux`).
fn name_to_expr(n: &Name) -> Expr {
    crate::data::vocab::to_expr::name_to_expr_aux(n.clone())
}

/// `toExpr` of `Nat` (`mkNatLit`).
fn nat_to_expr(n: &Nat) -> Expr {
    crate::data::vocab::expr::mk_nat_lit(n.clone())
}

/// `toExpr` of `FVarId`: `mkApp (mkConst ``FVarId.mk) (toExpr fvarId.name)`.
fn fvar_id_to_expr(id: &lean_types::lean::expr::FVarId) -> Expr {
    use lean_types::lean::expr::FVarIdApi as _;
    Expr::app(cnst(N_FVAR_ID_MK.get()), name_to_expr(id.name()))
}

/// `toExpr` of `Literal`: the constructor applied to the literal itself (`.lit l`).
fn literal_to_expr(l: &lean_types::lean::expr::Literal) -> Expr {
    use lean_types::lean::expr::LiteralView;
    let c = match l.view() {
        LiteralView::NatVal { .. } => cnst(N_LITERAL_NAT_VAL.get()),
        LiteralView::StrVal { .. } => cnst(N_LITERAL_STR_VAL.get()),
        LiteralView::ByteArrayVal { .. } => cnst(&crate::core::rt::names::name(&[
            "Lean",
            "Literal",
            "byteArrayVal",
        ])),
        _ => unreachable!(),
    };
    Expr::app(c, Expr::lit(l.clone()))
}

/// `toExpr` of `Key` (DiscrTree/Basic.lean's `instance : ToExpr Key`).
pub fn key_to_expr(k: &Key) -> Expr {
    match k.view() {
        KeyView::Const { a0, a1 } => Expr::app(
            Expr::app(cnst(N_KEY_CONST.get()), name_to_expr(a0)),
            nat_to_expr(a1),
        ),
        KeyView::Fvar { a0, a1 } => Expr::app(
            Expr::app(cnst(N_KEY_FVAR.get()), fvar_id_to_expr(a0)),
            nat_to_expr(a1),
        ),
        KeyView::Lit { a0 } => Expr::app(cnst(N_KEY_LIT.get()), literal_to_expr(a0)),
        KeyView::Star => cnst(N_KEY_STAR.get()),
        KeyView::Other => cnst(N_KEY_OTHER.get()),
        KeyView::Arrow => cnst(N_KEY_ARROW.get()),
        KeyView::Proj { a0, a1, a2 } => Expr::app(
            Expr::app(
                Expr::app(cnst(N_KEY_PROJ.get()), name_to_expr(a0)),
                nat_to_expr(a1),
            ),
            nat_to_expr(a2),
        ),
        _ => unreachable!(),
    }
}

/// `format n` for a name: `ToFormat Name`'s `n.toString` as text.
fn name_format(n: &Name) -> Format {
    Format::text(
        slean_init::core_data::init::data::to_string::name::name_to_string(n.clone(), true),
    )
}

use lean_types::lean::meta::try_this::{Suggestion as TryThisSuggestion, SuggestionText};

/// `{ suggestion := t : TryThis.Suggestion }`: every other field at its default `none`.
fn try_this_suggestion_of(t: SuggestionText) -> TryThisSuggestion {
    TryThisSuggestion::mk(
        t,
        lean_types::Option::none(),
        lean_types::Option::none(),
        lean_types::Option::none(),
        lean_types::Option::none(),
        lean_types::Option::none(),
    )
}

/// `toExpr` of `CoeFnType`: its constructor's constant.
fn coe_fn_type_to_expr(t: lean_types::lean::meta::coe_attr::CoeFnType) -> Expr {
    use lean_types::lean::meta::coe_attr::CoeFnType;
    cnst(match t {
        CoeFnType::Coe => N_COE_FN_TYPE_COE.get(),
        CoeFnType::CoeFun => N_COE_FN_TYPE_COE_FUN.get(),
        CoeFnType::CoeSort => N_COE_FN_TYPE_COE_SORT.get(),
    })
}

// -------------------------------------------------------------------------------------------------
// The lambdas, as entries (`ports.txt`: `<instance>._lam_N`), with their compiled signatures

pub mod lams {
    use super::*;

    /// `instToStringRecursorUnivLevelPos._lam_0`: `fun p => toString p`.
    #[lean_obj::lean_export("Lean.Meta.instToStringRecursorUnivLevelPos._lam_0", boxed)]
    pub fn to_string_recursor_univ_level_pos(p: &Obj) -> Obj {
        let p = p.clone();
        use lean_types::lean::meta::recursor_info::RecursorUnivLevelPos;
        univ_level_pos_string(&RecursorUnivLevelPos::from_obj(p)).into_obj()
    }

    /// `DiscrTree.instToExprKey._lam_0`: `toExpr k`.
    #[lean_obj::lean_export("Lean.Meta.DiscrTree.instToExprKey._lam_0")]
    pub fn to_expr_key(k: Obj) -> Obj {
        key_to_expr(&Key::from_obj(k)).into_obj()
    }

    /// `instToFormatInstanceEntry._lam_0`: the global name, else `"<local>"`.
    #[lean_obj::lean_export("Lean.Meta.instToFormatInstanceEntry._lam_0")]
    pub fn to_format_instance_entry(e: Obj) -> Obj {
        use lean_types::lean::meta::instances::{InstanceEntry, InstanceEntryApi as _};
        let e = InstanceEntry::from_obj(e);
        match e.global_name_q().get() {
            Some(n) => name_format(n).into_obj(),
            None => Format::text(LString::new("<local>")).into_obj(),
        }
    }

    /// `TryThis.instToMessageDataSuggestionText._lam_0`: the syntax, or the string.
    #[lean_obj::lean_export("Lean.Meta.Tactic.TryThis.instToMessageDataSuggestionText._lam_0")]
    pub fn try_this_to_message_data_suggestion_text(t: Obj) -> Obj {
        crate::meta::try_this::suggestion_text_to_message_data(&SuggestionText::from_obj(t))
            .into_obj()
    }

    /// `TryThis.instCoeStringSuggestionText._lam_0`: `.string s`.
    #[lean_obj::lean_export("Lean.Meta.Tactic.TryThis.instCoeStringSuggestionText._lam_0")]
    pub fn try_this_coe_string_suggestion_text(s: Obj) -> Obj {
        SuggestionText::string(LString::from_obj(s)).into_obj()
    }

    /// `TryThis.instToMessageDataSuggestion._lam_0`: `s.messageData?.getD (toMessageData s.suggestion)`.
    #[lean_obj::lean_export("Lean.Meta.Tactic.TryThis.instToMessageDataSuggestion._lam_0")]
    pub fn try_this_to_message_data_suggestion(s: Obj) -> Obj {
        crate::meta::try_this::suggestion_to_message_data(&TryThisSuggestion::from_obj(s))
            .into_obj()
    }

    /// `TryThis.instCoeSuggestionTextSuggestion._lam_0`: `{ suggestion := t }`.
    #[lean_obj::lean_export("Lean.Meta.Tactic.TryThis.instCoeSuggestionTextSuggestion._lam_0")]
    pub fn try_this_coe_suggestion_text_suggestion(t: Obj) -> Obj {
        try_this_suggestion_of(SuggestionText::from_obj(t)).into_obj()
    }

    /// `Hint.instCoeSuggestionTextSuggestion._lam_0`: `{ suggestion := t }`, `span?` and
    /// `previewSpan?` `none`, `diffGranularity := .auto`.
    #[lean_obj::lean_export("Lean.Meta.Hint.instCoeSuggestionTextSuggestion._lam_0")]
    pub fn hint_coe_suggestion_text_suggestion(t: Obj) -> Obj {
        use lean_types::lean::meta::hint::{DiffGranularity, Suggestion, SuggestionApi as _};
        Suggestion::mk(
            try_this_suggestion_of(SuggestionText::from_obj(t)),
            lean_types::Option::none(),
            lean_types::Option::none(),
            DiffGranularity::Auto,
        )
        .into_obj()
    }

    /// `Hint.instToMessageDataSuggestion._lam_0`: `toMessageData s.toTryThisSuggestion`.
    #[lean_obj::lean_export("Lean.Meta.Hint.instToMessageDataSuggestion._lam_0")]
    pub fn hint_to_message_data_suggestion(s: Obj) -> Obj {
        use lean_types::lean::meta::hint::{Suggestion, SuggestionApi as _};
        let s = Suggestion::from_obj(s);
        crate::meta::try_this::suggestion_to_message_data(s.to_try_this_suggestion()).into_obj()
    }

    /// `instToExprCoeFnType._lam_0`: the constructor's constant.
    #[lean_obj::lean_export("Lean.Meta.instToExprCoeFnType._lam_0", boxed)]
    pub fn to_expr_coe_fn_type(t: u8) -> Obj {
        use lean_types::lean::meta::coe_attr::CoeFnType;
        coe_fn_type_to_expr(CoeFnType::from_repr(t)).into_obj()
    }

    /// `instToExprCoeFnInfo._lam_0`: `mkApp3 (mkConst ``CoeFnInfo.mk) (toExpr a) (toExpr b) (toExpr c)`.
    #[lean_obj::lean_export("Lean.Meta.instToExprCoeFnInfo._lam_0")]
    pub fn to_expr_coe_fn_info(i: Obj) -> Obj {
        use lean_types::lean::meta::coe_attr::{CoeFnInfo, CoeFnInfoApi as _};
        let i = CoeFnInfo::from_obj(i);
        Expr::app(
            Expr::app(
                Expr::app(cnst(N_COE_FN_INFO_MK.get()), nat_to_expr(i.num_args())),
                nat_to_expr(i.coercee()),
            ),
            coe_fn_type_to_expr(i.r#type()),
        )
        .into_obj()
    }

    /// `instMonadLCtxMetaM._lam_0`: `getLCtx := return (← read).lctx`.
    #[lean_obj::lean_export("Lean.Meta.instMonadLCtxMetaM._lam_0", via = "Lean.Meta.MetaM", boxed)]
    pub fn get_lctx(m: &mut MetaM<'_>) -> MetaResult<Obj> {
        Ok(m.lctx().clone().into_obj())
    }

    /// `instMonadMCtxMetaM._lam_0`: `getMCtx := return (← get).mctx`.
    #[lean_obj::lean_export("Lean.Meta.instMonadMCtxMetaM._lam_0", via = "Lean.Meta.MetaM", boxed)]
    pub fn get_mctx(m: &mut MetaM<'_>) -> MetaResult<Obj> {
        Ok(m.mctx().clone().into_obj())
    }

    /// `instMonadMCtxMetaM._lam_1`: `modifyMCtx f := modify fun s => { s with mctx := f s.mctx }`.
    #[lean_obj::lean_export("Lean.Meta.instMonadMCtxMetaM._lam_1", via = "Lean.Meta.MetaM", boxed)]
    pub fn modify_mctx(m: &mut MetaM<'_>, f: Obj) -> MetaResult<Obj> {
        use lean_types::lean::metavar_context::MetavarContext;
        let f = Closure::from_obj(f);
        m.modify_mctx(|mctx| MetavarContext::from_obj(f.apply(vec![mctx.into_obj()])));
        Ok(Obj::boxed(0))
    }

    /// `instMonadEnvMetaM._lam_0`: `getEnv := return (← getThe Core.State).env`.
    #[lean_obj::lean_export("Lean.Meta.instMonadEnvMetaM._lam_0", via = "Lean.Meta.MetaM", boxed)]
    pub fn get_env(m: &mut MetaM<'_>) -> MetaResult<Obj> {
        Ok(m.env().into_obj())
    }

    /// `instMonadEnvMetaM._lam_1`: `modifyEnv f` sets Core's environment and resets Core's and
    /// Meta's caches (`meta_modify_env`).
    #[lean_obj::lean_export("Lean.Meta.instMonadEnvMetaM._lam_1", via = "Lean.Meta.MetaM", boxed)]
    pub fn modify_env(m: &mut MetaM<'_>, f: Obj) -> MetaResult<Obj> {
        let f = Closure::from_obj(f);
        crate::meta::imports::meta_modify_env(m, |env| {
            lean_types::lean::environment::LeanEnvironment::from_obj(f.apply(vec![env.into_obj()]))
        });
        Ok(Obj::boxed(0))
    }

    /// `instMonadBacktrackSavedStateMetaM._lam_0`: `restoreState s := s.restore`.
    #[lean_obj::lean_export(
        "Lean.Meta.instMonadBacktrackSavedStateMetaM._lam_0",
        via = "Lean.Meta.MetaM",
        boxed
    )]
    pub fn restore_state(m: &mut MetaM<'_>, s: Obj) -> MetaResult<Obj> {
        let s = lean_types::lean::meta::basic::SavedState::from_obj(s);
        crate::meta::basic_state::saved_state_restore(m, &s)?;
        Ok(Obj::boxed(0))
    }
}

// -------------------------------------------------------------------------------------------------
// The globals

/// `instance : ToString RecursorUnivLevelPos`.
#[lean_obj::lean_export(
    "Lean.Meta.instToStringRecursorUnivLevelPos",
    module = "Lean.Meta.RecursorInfo"
)]
pub fn inst_to_string_recursor_univ_level_pos() -> Closure {
    paps::to_string_recursor_univ_level_pos()
}

/// `instance : ToString TransparencyMode := ⟨TransparencyMode.toString⟩`.
#[lean_obj::lean_export(
    "Lean.Meta.TransparencyMode.instToString_lean",
    module = "Lean.Meta.TransparencyMode"
)]
pub fn transparency_mode_inst_to_string() -> Closure {
    paps::transparency_mode_to_string()
}

/// `instance : LT Key`: its only field is a proposition, so the object is the erased `box 0`.
#[lean_obj::lean_export("Lean.Meta.DiscrTree.instLTKey", module = "Lean.Meta.DiscrTree.Basic")]
pub fn inst_lt_key() -> Obj {
    Obj::boxed(0)
}

/// `instance : ToFormat Key := ⟨Key.format⟩`.
#[lean_obj::lean_export(
    "Lean.Meta.DiscrTree.instToFormatKey",
    module = "Lean.Meta.DiscrTree.Basic"
)]
pub fn inst_to_format_key() -> Closure {
    paps::key_format()
}

/// `instance : ToExpr Key`: `toExpr` the lambda, `toTypeExpr := mkConst ``Key`.
#[lean_obj::lean_export(
    "Lean.Meta.DiscrTree.instToExprKey",
    module = "Lean.Meta.DiscrTree.Basic"
)]
pub fn inst_to_expr_key() -> ToExpr<Key> {
    ToExpr::mk(paps::to_expr_key().into_obj(), cnst(N_KEY.get()))
}

/// `instance : ToFormat InstanceEntry`.
#[lean_obj::lean_export("Lean.Meta.instToFormatInstanceEntry", module = "Lean.Meta.Instances")]
pub fn inst_to_format_instance_entry() -> Closure {
    paps::to_format_instance_entry()
}

/// `instance : ToMessageData SuggestionText`.
#[lean_obj::lean_export(
    "Lean.Meta.Tactic.TryThis.instToMessageDataSuggestionText",
    module = "Lean.Meta.TryThis"
)]
pub fn try_this_inst_to_message_data_suggestion_text() -> Closure {
    paps::try_this_to_message_data_suggestion_text()
}

/// `instance : Coe String SuggestionText := ⟨.string⟩`.
#[lean_obj::lean_export(
    "Lean.Meta.Tactic.TryThis.instCoeStringSuggestionText",
    module = "Lean.Meta.TryThis"
)]
pub fn try_this_inst_coe_string_suggestion_text() -> Closure {
    paps::try_this_coe_string_suggestion_text()
}

/// `instance : ToMessageData Suggestion`.
#[lean_obj::lean_export(
    "Lean.Meta.Tactic.TryThis.instToMessageDataSuggestion",
    module = "Lean.Meta.TryThis"
)]
pub fn try_this_inst_to_message_data_suggestion() -> Closure {
    paps::try_this_to_message_data_suggestion()
}

/// `instance : Coe SuggestionText Suggestion`.
#[lean_obj::lean_export(
    "Lean.Meta.Tactic.TryThis.instCoeSuggestionTextSuggestion",
    module = "Lean.Meta.TryThis"
)]
pub fn try_this_inst_coe_suggestion_text_suggestion() -> Closure {
    paps::try_this_coe_suggestion_text_suggestion()
}

/// `instance : Coe TryThis.SuggestionText Hint.Suggestion`.
#[lean_obj::lean_export(
    "Lean.Meta.Hint.instCoeSuggestionTextSuggestion",
    module = "Lean.Meta.Hint"
)]
pub fn hint_inst_coe_suggestion_text_suggestion() -> Closure {
    paps::hint_coe_suggestion_text_suggestion()
}

/// `instance : ToMessageData Hint.Suggestion`.
#[lean_obj::lean_export(
    "Lean.Meta.Hint.instToMessageDataSuggestion",
    module = "Lean.Meta.Hint"
)]
pub fn hint_inst_to_message_data_suggestion() -> Closure {
    paps::hint_to_message_data_suggestion()
}

/// `instance : ToExpr CoeFnType`.
#[lean_obj::lean_export("Lean.Meta.instToExprCoeFnType", module = "Lean.Meta.CoeAttr")]
pub fn inst_to_expr_coe_fn_type() -> ToExpr<Obj> {
    ToExpr::mk(
        paps::to_expr_coe_fn_type().into_obj(),
        cnst(N_COE_FN_TYPE.get()),
    )
}

/// `instance : ToExpr CoeFnInfo`.
#[lean_obj::lean_export("Lean.Meta.instToExprCoeFnInfo", module = "Lean.Meta.CoeAttr")]
pub fn inst_to_expr_coe_fn_info() -> ToExpr<lean_types::lean::meta::coe_attr::CoeFnInfo> {
    ToExpr::mk(
        paps::to_expr_coe_fn_info().into_obj(),
        cnst(N_COE_FN_INFO.get()),
    )
}

/// `ReduceEval`'s monomorphic instances: one method, so each object is the closure of its
/// method body (`instReduceEvalX._private_1`, already a Rust entry).
#[lean_obj::lean_export("Lean.Meta.instReduceEvalNat", module = "Lean.Meta.ReduceEval")]
pub fn inst_reduce_eval_nat() -> Closure {
    paps::reduce_eval_nat()
}
#[lean_obj::lean_export("Lean.Meta.instReduceEvalString", module = "Lean.Meta.ReduceEval")]
pub fn inst_reduce_eval_string() -> Closure {
    paps::reduce_eval_string()
}
#[lean_obj::lean_export("Lean.Meta.instReduceEvalName", module = "Lean.Meta.ReduceEval")]
pub fn inst_reduce_eval_name() -> Closure {
    paps::reduce_eval_name()
}
#[lean_obj::lean_export("Lean.Meta.instReduceEvalBool", module = "Lean.Meta.ReduceEval")]
pub fn inst_reduce_eval_bool() -> Closure {
    paps::reduce_eval_bool()
}
#[lean_obj::lean_export("Lean.Meta.instReduceEvalBinderInfo", module = "Lean.Meta.ReduceEval")]
pub fn inst_reduce_eval_binder_info() -> Closure {
    paps::reduce_eval_binder_info()
}
#[lean_obj::lean_export("Lean.Meta.instReduceEvalLiteral", module = "Lean.Meta.ReduceEval")]
pub fn inst_reduce_eval_literal() -> Closure {
    paps::reduce_eval_literal()
}
#[lean_obj::lean_export("Lean.Meta.instReduceEvalMVarId", module = "Lean.Meta.ReduceEval")]
pub fn inst_reduce_eval_mvar_id() -> Closure {
    paps::reduce_eval_mvar_id()
}
#[lean_obj::lean_export("Lean.Meta.instReduceEvalLevelMVarId", module = "Lean.Meta.ReduceEval")]
pub fn inst_reduce_eval_level_mvar_id() -> Closure {
    paps::reduce_eval_level_mvar_id()
}
#[lean_obj::lean_export("Lean.Meta.instReduceEvalFVarId", module = "Lean.Meta.ReduceEval")]
pub fn inst_reduce_eval_fvar_id() -> Closure {
    paps::reduce_eval_fvar_id()
}

/// `instance : MonadLCtx MetaM` (one field, so the object is the action's closure).
#[lean_obj::lean_export("Lean.Meta.instMonadLCtxMetaM", module = "Lean.Meta.Basic")]
pub fn inst_monad_lctx_meta_m() -> Closure {
    paps::get_lctx()
}

/// `instance : MonadMCtx MetaM`.
#[lean_obj::lean_export("Lean.Meta.instMonadMCtxMetaM", module = "Lean.Meta.Basic")]
pub fn inst_monad_mctx_meta_m() -> lean_types::lean::metavar_context::MonadMCtx<Obj> {
    use lean_types::lean::metavar_context::{MonadMCtx, MonadMCtxApi as _};
    MonadMCtx::mk(paps::get_mctx().into_obj(), paps::modify_mctx().into_obj())
}

/// `instance : MonadEnv MetaM`.
#[lean_obj::lean_export("Lean.Meta.instMonadEnvMetaM", module = "Lean.Meta.Basic")]
pub fn inst_monad_env_meta_m() -> lean_types::lean::environment::MonadEnv<Obj> {
    use lean_types::lean::environment::{MonadEnv, MonadEnvApi as _};
    MonadEnv::mk(paps::get_env().into_obj(), paps::modify_env().into_obj())
}

/// `instance : MonadBacktrack SavedState MetaM`: `saveState := Meta.saveState`,
/// `restoreState s := s.restore`.
#[lean_obj::lean_export(
    "Lean.Meta.instMonadBacktrackSavedStateMetaM",
    module = "Lean.Meta.Basic"
)]
pub fn inst_monad_backtrack_saved_state_meta_m()
-> lean_types::lean::util::monad_backtrack::MonadBacktrack<Obj> {
    use lean_types::lean::util::monad_backtrack::{MonadBacktrack, MonadBacktrackApi as _};
    MonadBacktrack::mk(
        paps::save_state().into_obj(),
        paps::restore_state().into_obj(),
    )
}

// -------------------------------------------------------------------------------------------------
// TryThis' SuggestionStyle presets (closed terms of Lean/Meta/TryThis.lean, no closures)

/// `json% { className: c }`: `Json.mkObj [("className", toJson c)]`.
fn class_name_style(class: &str) -> lean_types::lean::data::json::basic::Json {
    use lean_types::lean::data::json::basic::{Json, JsonApi as _};
    let field = lean_types::Prod::new(LString::new("className"), Json::str(LString::new(class)));
    crate::data::data::json::mk_obj(&lean_types::List::cons(field, lean_types::List::nil()))
}

/// `SuggestionStyle.success`.
#[lean_obj::lean_export(
    "Lean.Meta.Tactic.TryThis.SuggestionStyle.success",
    module = "Lean.Meta.TryThis"
)]
pub fn suggestion_style_success() -> lean_types::lean::data::json::basic::Json {
    class_name_style("information pointer dim")
}

/// `SuggestionStyle.asHypothesis`.
#[lean_obj::lean_export(
    "Lean.Meta.Tactic.TryThis.SuggestionStyle.asHypothesis",
    module = "Lean.Meta.TryThis"
)]
pub fn suggestion_style_as_hypothesis() -> lean_types::lean::data::json::basic::Json {
    class_name_style("goal-hyp pointer dim")
}

/// `SuggestionStyle.asInaccessible`.
#[lean_obj::lean_export(
    "Lean.Meta.Tactic.TryThis.SuggestionStyle.asInaccessible",
    module = "Lean.Meta.TryThis"
)]
pub fn suggestion_style_as_inaccessible() -> lean_types::lean::data::json::basic::Json {
    class_name_style("goal-inaccessible pointer dim")
}

/// The paps MetaM's `Monad`, `AddMessageContext` and `Alternative` instances are built from: the
/// exported lambdas of `Meta.Basic` and the compiled Init/`Lean.Message` functions they apply.
mod meta_m_paps {
    lean_obj::import! {
        pub pap fn pure() -> lean_obj::closure::Closure = "l_Lean_Meta_instMonadMetaM___lam__0___boxed" / 7;
        pub pap fn bind() -> lean_obj::closure::Closure = "l_Lean_Meta_instMonadMetaM___lam__1___boxed" / 9;
        pub pap fn failure(monad: lean_obj::Obj, err: lean_obj::Obj) -> lean_obj::closure::Closure =
            "l_Lean_Meta_instAlternativeMetaM___lam__0___boxed" / 8;
        pub pap fn or_else() -> lean_obj::closure::Closure = "l_Lean_Meta_orElse___boxed" / 8;
        pub pap fn state_ref_t_lift(w: lean_obj::Obj, s: lean_obj::Obj, m: lean_obj::Obj) -> lean_obj::closure::Closure =
            "l_StateRefT_x27_lift___boxed" / 6;
        #[allow(clippy::too_many_arguments)]
        pub pap fn add_message_context_full(
            m: lean_obj::Obj,
            monad: lean_obj::Obj,
            env: lean_obj::Obj,
            mctx: lean_obj::Obj,
            lctx: lean_obj::Obj,
            opts: lean_obj::Obj,
        ) -> lean_obj::closure::Closure = "l_Lean_addMessageContextFull" / 7;
    }
    // spec 036 FR4: `ReaderT.instMonadLift`'s lambda gained `_redArg` in v4.35 (`l_ReaderT_instMonadLift___lam__0___boxed` on <= v4.34).

    lean_obj::import! {
        pub pap fn reader_t_lift() -> lean_obj::closure::Closure =
            "l_ReaderT_instMonadLift___redArg___lam__0___boxed" / 3;
    }
}

/// `instance : Monad MetaM := let i : Monad MetaM := inferInstance; { pure := i.pure, bind :=
/// i.bind }`: the ReaderT-over-StateRefT instance over CoreM's (Init's compiled builders), its
/// `pure` and `bind` the exported `_lam_0`/`_lam_1`.
#[lean_obj::lean_export("Lean.Meta.instMonadMetaM", module = "Lean.Meta.Basic")]
pub fn inst_monad_meta_m() -> lean_types::init::prelude::Monad<Obj> {
    use lean_types::init::prelude::{Applicative, ApplicativeApi as _, Monad, MonadApi as _};
    let core = crate::lean_globals::lean::core_m::INST_MONAD_CORE_M
        .get()
        .clone();
    let inner = slean_init::system::init::control::state_ref::inst_monad(core);
    let i = slean_init::core_data::init::prelude::reader_t_inst_monad(inner);
    let app: Applicative<Obj> = i.to_applicative().clone();
    let app = app.with_to_pure(lean_types::init::prelude::Pure::from_obj(
        meta_m_paps::pure().into_obj(),
    ));
    Monad::mk(
        app,
        lean_types::init::prelude::Bind::from_obj(meta_m_paps::bind().into_obj()),
    )
}

/// MetaM's `MonadOptions`, as `inferInstance` finds it: lifted twice
/// (`instMonadOptionsOfMonadLift`) from CoreM's, through StateRefT's and ReaderT's `MonadLift`.
pub fn monad_options_meta_m() -> lean_types::lean::data::options::MonadOptions<Obj> {
    let erased = || Obj::boxed(0);
    let core = crate::lean_globals::lean::core_m::INST_MONAD_OPTIONS_CORE_M
        .get()
        .clone();
    let lift1 = lean_types::init::prelude::MonadLift::from_obj(
        meta_m_paps::state_ref_t_lift(erased(), erased(), erased()).into_obj(),
    );
    let mid = crate::data::data::options::inst_monad_options_of_monad_lift(lift1, core);
    let lift2 =
        lean_types::init::prelude::MonadLift::from_obj(meta_m_paps::reader_t_lift().into_obj());
    crate::data::data::options::inst_monad_options_of_monad_lift(lift2, mid)
}

/// MetaM's `MonadLog`, as `inferInstance` finds it: lifted twice (`instMonadLogOfMonadLift`)
/// from CoreM's, through StateRefT's and ReaderT's `MonadLift`.
pub fn monad_log_meta_m() -> lean_types::lean::log::MonadLog<Obj> {
    let erased = || Obj::boxed(0);
    let core = crate::lean_globals::lean::core_m::INST_MONAD_LOG_CORE_M
        .get()
        .clone();
    let lift1 = lean_types::init::prelude::MonadLift::from_obj(
        meta_m_paps::state_ref_t_lift(erased(), erased(), erased()).into_obj(),
    );
    let mid = crate::env::log::inst_monad_log_of_monad_lift(lift1, core);
    let lift2 =
        lean_types::init::prelude::MonadLift::from_obj(meta_m_paps::reader_t_lift().into_obj());
    crate::env::log::inst_monad_log_of_monad_lift(lift2, mid)
}

/// `instance : AddMessageContext MetaM := ⟨addMessageContextFull⟩`: the generic
/// `addMessageContextFull` applied to MetaM's instances (the structure is its one field).
#[lean_obj::lean_export("Lean.Meta.instAddMessageContextMetaM", module = "Lean.Meta.Basic")]
pub fn inst_add_message_context_meta_m() -> Obj {
    meta_m_paps::add_message_context_full(
        Obj::boxed(0),
        inst_monad_meta_m().into_obj(),
        inst_monad_env_meta_m().into_obj(),
        inst_monad_mctx_meta_m().into_obj(),
        inst_monad_lctx_meta_m().into_obj(),
        monad_options_meta_m().into_obj(),
    )
    .into_obj()
}

/// `instAlternativeMetaM._lam_0`: `failure := fun {_} => throwError "failed"`, applied to MetaM's
/// four contexts (its captured `Monad`/`MonadError` dictionaries are not consulted: MetaM's own
/// `throwError` runs, as a MetaM action applied to the contexts).
#[lean_obj::lean_export("Lean.Meta.instAlternativeMetaM._lam_0", erased = [2], world, boxed)]
pub fn inst_alternative_meta_m_failure(
    _monad: Obj,
    _err: Obj,
    ctx: &Obj,
    sref: &Obj,
    cctx: &Obj,
    csref: &Obj,
) -> Obj {
    let act = crate::meta::generic::meta_action(vec![], |m, _| {
        crate::meta::imports::throw_error_meta(m, crate::m!("failed"))
    });
    Closure::from_obj(act).apply(vec![
        ctx.clone(),
        sref.clone(),
        cctx.clone(),
        csref.clone(),
        Obj::boxed(0),
    ])
}

/// `instance : Alternative MetaM where failure := throwError "failed"; orElse := Meta.orElse`:
/// MetaM's applicative, the failure lambda and `Meta.orElse`.
#[lean_obj::lean_export("Lean.Meta.instAlternativeMetaM", module = "Lean.Meta.Basic")]
pub fn inst_alternative_meta_m() -> lean_types::init::control::basic::Alternative<Obj> {
    use lean_types::init::control::basic::{Alternative, AlternativeApi as _};
    use lean_types::init::prelude::MonadApi as _;
    let app = inst_monad_meta_m().to_applicative().clone();
    Alternative::mk(
        app,
        meta_m_paps::failure(Obj::boxed(0), Obj::boxed(0)).into_obj(),
        meta_m_paps::or_else().into_obj(),
    )
}
