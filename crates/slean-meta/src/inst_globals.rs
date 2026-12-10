//! The hand-written instances of Lean v4.36.0's Meta modules (Copyright Microsoft Corporation and
//! Lean FRO, Apache 2.0), built from their sources as the modules' globals (spec 002 FR16): each
//! is the instance's structure (or, for a one-method class, its method closure) over the Rust
//! port of its methods. Derived instances are lean-derive's (PORTING.md), never built here.
//! Sources: `Lean/Meta/RecursorInfo.lean`, `Lean/Meta/TransparencyMode.lean`,
//! `Lean/Meta/DiscrTree/Basic.lean`, `Lean/Meta/Instances.lean`, `Lean/Meta/UnificationHint.lean`.

#![forbid(unsafe_code)]

use lean_calls::lean as lc;
use lean_obj::closure::Closure;
use lean_obj::{LString, Nat, Obj, Value};
use lean_types::init::data::format::basic::{Format, FormatApi as _};
use lean_types::init::meta_types::TransparencyMode;
use lean_types::lean::meta::discr_tree::types::{Key, KeyView};
use lean_types::lean::to_expr::{ToExpr, ToExprApi as _};
use slean_core::rt::views::*;

slean_core::static_name! {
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
}

/// A one-argument method as its closure.
fn method1(f: fn(Obj) -> Obj) -> Closure {
    Closure::from_fn(1, move |mut args| f(args.remove(0)))
}

// -------------------------------------------------------------------------------------------------
// RecursorInfo, TransparencyMode

/// `instance : ToString RecursorUnivLevelPos`: `motive` is `"<motive-univ>"`, `majorType idx`
/// is `toString idx`.
pub fn inst_to_string_recursor_univ_level_pos() -> Closure {
    use lean_types::lean::meta::recursor_info::{RecursorUnivLevelPos, RecursorUnivLevelPosView};
    method1(|x| {
        let p = RecursorUnivLevelPos::from_obj(x);
        let s = match p.view() {
            RecursorUnivLevelPosView::Motive => LString::new("<motive-univ>"),
            RecursorUnivLevelPosView::MajorType { idx } => {
                lean_calls::init::data::repr::repr_fast(idx.clone())
            }
            _ => unreachable!(),
        };
        s.into_obj()
    })
}

/// `instance : ToString TransparencyMode := ⟨TransparencyMode.toString⟩`.
pub fn transparency_mode_inst_to_string() -> Closure {
    method1(|x| {
        let m =
            TransparencyMode::from_repr(x.unbox().expect("TransparencyMode: a boxed scalar") as u8);
        crate::small_utils2::exports::transparency_to_string(m).into_obj()
    })
}

/// `toString` of a `RecursorUnivLevelPos`.
fn univ_level_pos_string(
    p: &lean_types::lean::meta::recursor_info::RecursorUnivLevelPos,
) -> String {
    use lean_types::lean::meta::recursor_info::RecursorUnivLevelPosView;
    match p.view() {
        RecursorUnivLevelPosView::Motive => "<motive-univ>".to_string(),
        RecursorUnivLevelPosView::MajorType { idx } => nat_string(idx),
        _ => unreachable!(),
    }
}

/// `toString n` for a natural number.
fn nat_string(n: &Nat) -> String {
    lean_calls::init::data::repr::repr_fast(n.clone())
        .as_str()
        .to_string()
}

/// `List.toString`: `[a, b, c]`.
fn list_string<T>(xs: impl Iterator<Item = T>, f: impl Fn(T) -> String) -> String {
    let items: Vec<String> = xs.map(f).collect();
    format!("[{}]", items.join(", "))
}

/// `instance : ToString RecursorInfo`: the record's fields one per line, with the derived counts
/// (`numParams`, `numIndices`, `numMinors`, `motivePos`) computed as RecursorInfo.lean does.
pub fn recursor_info_inst_to_string() -> Closure {
    use lean_types::lean::meta::recursor_info::RecursorInfo;
    method1(|x| {
        let info = RecursorInfo::from_obj(x);
        let v = info.view();
        let name = |n: &Name| {
            lean_calls::init::data::to_string::name::to_string(n.clone(), true)
                .as_str()
                .to_string()
        };
        let num_params = v.params_pos.iter().count();
        let num_indices = v.indices_pos.iter().count();
        let num_args = v.num_args.to_u64().unwrap_or(u64::MAX) as usize;
        let major_pos = v.major_pos.to_u64().unwrap_or(u64::MAX) as usize;
        let motive_pos = num_params;
        let first_index_pos = major_pos.saturating_sub(num_indices);
        let num_minors = num_args
            .saturating_sub(motive_pos)
            .saturating_sub(1)
            .saturating_sub((major_pos + 1).saturating_sub(first_index_pos));
        let bool_s = |b: bool| if b { "true" } else { "false" }.to_string();
        let s = format!(
            "{{\n  name           := {}\n  type           := {}\n  univs          := {}\n  depElim        := {}\n  recursive      := {}\n  numArgs        := {}\n  numParams      := {}\n  numIndices     := {}\n  numMinors      := {}\n  major          := {}\n  motive         := {}\n  paramsAtMajor  := {}\n  indicesAtMajor := {}\n  produceMotive  := {}\n}}",
            name(v.recursor_name),
            name(v.type_name),
            list_string(v.univ_level_pos.iter(), univ_level_pos_string),
            bool_s(v.dep_elim),
            bool_s(v.recursive),
            nat_string(v.num_args),
            num_params,
            num_indices,
            num_minors,
            nat_string(v.major_pos),
            motive_pos,
            list_string(v.params_pos.iter(), |o| match o.get() {
                Some(n) => format!("(some {})", nat_string(n)),
                None => "none".to_string(),
            }),
            list_string(v.indices_pos.iter(), nat_string),
            list_string(v.produce_motive.iter(), |b| bool_s(b.get())),
        );
        LString::new(&s).into_obj()
    })
}

// -------------------------------------------------------------------------------------------------
// DiscrTree.Key

/// `instance : LT Key`: its only field is a proposition, so the object is the erased `box 0`.
pub fn inst_lt_key() -> Obj {
    Obj::boxed(0)
}

/// `instance : ToFormat Key := ⟨Key.format⟩`.
pub fn inst_to_format_key() -> Closure {
    method1(|x| lc::meta::discr_tree::basic::key_format(Key::from_obj(x)).into_obj())
}

fn cnst(n: &Name) -> Expr {
    Expr::r#const(n.clone(), lean_types::List::nil())
}

/// `toExpr` of `Name` (`Name.toExprAux`).
fn name_to_expr(n: &Name) -> Expr {
    lc::to_expr::name_to_expr_aux(n.clone())
}

/// `toExpr` of `Nat` (`mkNatLit`).
fn nat_to_expr(n: &Nat) -> Expr {
    lc::expr::mk_nat_lit(n.clone())
}

/// `toExpr` of `FVarId`: `mkApp (mkConst ``FVarId.mk) (toExpr fvarId.name)`.
fn fvar_id_to_expr(id: &lean_types::lean::expr::FVarId) -> Expr {
    use lean_types::lean::expr::FVarIdApi as _;
    Expr::app(cnst(N_FVAR_ID_MK.get()), name_to_expr(id.name()))
}

/// `toExpr` of `Literal`: the constructor applied to the literal itself (`.lit l`).
fn literal_to_expr(l: &lean_types::lean::expr::Literal) -> Expr {
    use lean_types::lean::expr::LiteralView;
    let ctor = match l.view() {
        LiteralView::NatVal { .. } => N_LITERAL_NAT_VAL.get(),
        LiteralView::StrVal { .. } => N_LITERAL_STR_VAL.get(),
        _ => unreachable!(),
    };
    Expr::app(cnst(ctor), Expr::lit(l.clone()))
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

/// `instance : ToExpr Key`: `toExpr` as above, `toTypeExpr := mkConst ``Key`.
pub fn inst_to_expr_key() -> ToExpr<Key> {
    let to_expr = method1(|x| key_to_expr(&Key::from_obj(x)).into_obj());
    ToExpr::mk(to_expr.into_obj(), cnst(N_KEY.get()))
}

// -------------------------------------------------------------------------------------------------
// Instances, UnificationHint

/// `format n` for a name: `ToFormat Name`'s `n.toString` as text.
fn name_format(n: &Name) -> Format {
    Format::text(lean_calls::init::data::to_string::name::to_string(
        n.clone(),
        true,
    ))
}

/// `instance : ToFormat InstanceEntry`: the global name, else `"<local>"`.
pub fn inst_to_format_instance_entry() -> Closure {
    use lean_types::lean::meta::instances::{InstanceEntry, InstanceEntryApi as _};
    method1(|x| {
        let e = InstanceEntry::from_obj(x);
        match e.global_name_q().get() {
            Some(n) => name_format(n).into_obj(),
            None => Format::text(LString::new("<local>")).into_obj(),
        }
    })
}

/// `instance : ToFormat UnificationHints`: `format h.discrTree`, the tree's names by
/// `ToFormat Name`.
pub fn inst_to_format_unification_hints() -> Closure {
    method1(|x| {
        let tree: lean_types::lean::meta::discr_tree::types::DiscrTree<Name> = Value::from_obj(x);
        let fmt = Closure::from_fn(1, |mut a| {
            name_format(&Name::from_obj(a.remove(0))).into_obj()
        });
        let inst =
            lean_types::init::data::format::basic::ToFormat::<Name>::from_obj(fmt.into_obj());
        lc::meta::discr_tree::basic::discr_tree_format(inst, tree).into_obj()
    })
}

// -------------------------------------------------------------------------------------------------
// TryThis, Hint (Lean/Meta/TryThis.lean, Lean/Meta/Hint.lean)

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

/// `instance : ToMessageData SuggestionText`: the syntax, or the string.
pub fn try_this_inst_to_message_data_suggestion_text() -> Closure {
    method1(|x| {
        crate::try_this::suggestion_text_to_message_data(&SuggestionText::from_obj(x)).into_obj()
    })
}

/// `instance : Coe String SuggestionText := ⟨.string⟩`.
pub fn try_this_inst_coe_string_suggestion_text() -> Closure {
    method1(|x| SuggestionText::string(LString::from_obj(x)).into_obj())
}

/// `instance : ToMessageData Suggestion`: `s.messageData?.getD (toMessageData s.suggestion)`.
pub fn try_this_inst_to_message_data_suggestion() -> Closure {
    method1(|x| {
        crate::try_this::suggestion_to_message_data(&TryThisSuggestion::from_obj(x)).into_obj()
    })
}

/// `instance : Coe SuggestionText Suggestion`: `{ suggestion := t }`.
pub fn try_this_inst_coe_suggestion_text_suggestion() -> Closure {
    method1(|x| try_this_suggestion_of(SuggestionText::from_obj(x)).into_obj())
}

/// `instance : Coe TryThis.SuggestionText Hint.Suggestion`: `{ suggestion := t }`, `span?` and
/// `previewSpan?` `none`, `diffGranularity := .auto`.
pub fn hint_inst_coe_suggestion_text_suggestion() -> Closure {
    use lean_types::lean::meta::hint::{DiffGranularity, Suggestion, SuggestionApi as _};
    method1(|x| {
        Suggestion::mk(
            try_this_suggestion_of(SuggestionText::from_obj(x)),
            lean_types::Option::none(),
            lean_types::Option::none(),
            DiffGranularity::Auto,
        )
        .into_obj()
    })
}

/// `instance : ToMessageData Hint.Suggestion`: `toMessageData s.toTryThisSuggestion`.
pub fn hint_inst_to_message_data_suggestion() -> Closure {
    use lean_types::lean::meta::hint::{Suggestion, SuggestionApi as _};
    method1(|x| {
        let s = Suggestion::from_obj(x);
        crate::try_this::suggestion_to_message_data(s.to_try_this_suggestion()).into_obj()
    })
}

// -------------------------------------------------------------------------------------------------
// CoeAttr (Lean/Meta/CoeAttr.lean)

slean_core::static_name! {
    N_COE_FN_TYPE = "Lean.Meta.CoeFnType";
    N_COE_FN_TYPE_COE = "Lean.Meta.CoeFnType.coe";
    N_COE_FN_TYPE_COE_FUN = "Lean.Meta.CoeFnType.coeFun";
    N_COE_FN_TYPE_COE_SORT = "Lean.Meta.CoeFnType.coeSort";
    N_COE_FN_INFO = "Lean.Meta.CoeFnInfo";
    N_COE_FN_INFO_MK = "Lean.Meta.CoeFnInfo.mk";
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

/// `instance : ToExpr CoeFnType`.
pub fn inst_to_expr_coe_fn_type() -> ToExpr<Obj> {
    use lean_types::lean::meta::coe_attr::CoeFnType;
    let to_expr = method1(|x| {
        let t = CoeFnType::from_repr(x.unbox().expect("CoeFnType: a boxed scalar") as u8);
        coe_fn_type_to_expr(t).into_obj()
    });
    ToExpr::mk(to_expr.into_obj(), cnst(N_COE_FN_TYPE.get()))
}

/// `instance : ToExpr CoeFnInfo`: `mkApp3 (mkConst ``CoeFnInfo.mk) (toExpr a) (toExpr b) (toExpr c)`.
pub fn inst_to_expr_coe_fn_info() -> ToExpr<lean_types::lean::meta::coe_attr::CoeFnInfo> {
    use lean_types::lean::meta::coe_attr::{CoeFnInfo, CoeFnInfoApi as _};
    let to_expr = method1(|x| {
        let i = CoeFnInfo::from_obj(x);
        let e = Expr::app(
            Expr::app(
                Expr::app(cnst(N_COE_FN_INFO_MK.get()), nat_to_expr(i.num_args())),
                nat_to_expr(i.coercee()),
            ),
            coe_fn_type_to_expr(i.r#type()),
        );
        e.into_obj()
    });
    ToExpr::mk(to_expr.into_obj(), cnst(N_COE_FN_INFO.get()))
}

// -------------------------------------------------------------------------------------------------
// TryThis' SuggestionStyle presets (closed terms of Lean/Meta/TryThis.lean)

/// `json% { className: c }`: `Json.mkObj [("className", toJson c)]`.
fn class_name_style(class: &str) -> lean_types::lean::data::json::basic::Json {
    use lean_types::lean::data::json::basic::{Json, JsonApi as _};
    let field = lean_types::Prod::new(LString::new("className"), Json::str(LString::new(class)));
    slean_data::data::json::mk_obj(&lean_types::List::cons(field, lean_types::List::nil()))
}

/// `SuggestionStyle.success`.
pub fn suggestion_style_success() -> lean_types::lean::data::json::basic::Json {
    class_name_style("information pointer dim")
}

/// `SuggestionStyle.asHypothesis`.
pub fn suggestion_style_as_hypothesis() -> lean_types::lean::data::json::basic::Json {
    class_name_style("goal-hyp pointer dim")
}

/// `SuggestionStyle.asInaccessible`.
pub fn suggestion_style_as_inaccessible() -> lean_types::lean::data::json::basic::Json {
    class_name_style("goal-inaccessible pointer dim")
}

// -------------------------------------------------------------------------------------------------
// MetaM's class instances (Lean/Meta/Basic.lean). A `MetaM α` action is a closure over the
// monad's arguments: `from_monadic_fn::<MetaFamily>(0, …)`.

use crate::basic::{MetaM, MetaOps as _};
use crate::imports::MetaResult;
use lean_types::monad::MetaFamily;

/// A `MetaM` action as its closure.
fn meta_action(f: fn(&mut MetaM<'_>) -> MetaResult<Obj>) -> Closure {
    Closure::from_monadic_fn::<MetaFamily>(0, move |m, _| f(m).map_err(Value::into_obj))
}

/// A one-argument `MetaM` function as its closure.
fn meta_fn1(f: fn(&mut MetaM<'_>, Obj) -> MetaResult<Obj>) -> Closure {
    Closure::from_monadic_fn::<MetaFamily>(1, move |m, mut args| {
        f(m, args.remove(0)).map_err(Value::into_obj)
    })
}

/// `instance : MonadLCtx MetaM where getLCtx := return (← read).lctx` (one field, so the object
/// is the action).
pub fn inst_monad_lctx_meta_m() -> Closure {
    meta_action(|m| Ok(m.lctx().clone().into_obj()))
}

/// `instance : MonadMCtx MetaM`: `getMCtx := return (← get).mctx` and
/// `modifyMCtx f := modify fun s => { s with mctx := f s.mctx }`.
pub fn inst_monad_mctx_meta_m() -> lean_types::lean::metavar_context::MonadMCtx<Obj> {
    use lean_types::lean::metavar_context::{MetavarContext, MonadMCtx, MonadMCtxApi as _};
    let get = meta_action(|m| Ok(m.mctx().clone().into_obj()));
    let modify = meta_fn1(|m, f| {
        let f = Closure::from_obj(f);
        m.modify_mctx(|mctx| MetavarContext::from_obj(f.apply(vec![mctx.into_obj()])));
        Ok(Obj::boxed(0))
    });
    MonadMCtx::mk(get.into_obj(), modify.into_obj())
}

/// `instance : MonadEnv MetaM`: `getEnv := return (← getThe Core.State).env`, and `modifyEnv f`
/// sets Core's environment and resets Core's and Meta's caches (`meta_modify_env`).
pub fn inst_monad_env_meta_m() -> lean_types::lean::environment::MonadEnv<Obj> {
    use lean_types::lean::environment::{MonadEnv, MonadEnvApi as _};
    let get = meta_action(|m| Ok(m.env().into_obj()));
    let modify = meta_fn1(|m, f| {
        let f = Closure::from_obj(f);
        crate::imports::meta_modify_env(m, |env| {
            lean_types::lean::environment::LeanEnvironment::from_obj(f.apply(vec![env.into_obj()]))
        });
        Ok(Obj::boxed(0))
    });
    MonadEnv::mk(get.into_obj(), modify.into_obj())
}

/// `instance : AddMessageContext MetaM where addMessageContext := addMessageContextFull`.
pub fn inst_add_message_context_meta_m() -> Closure {
    meta_fn1(|m, msg| {
        use slean_core::rt::trace::TraceM as _;
        let msg = lean_types::lean::message::MessageData::from_obj(msg);
        Ok(m.add_message_context(msg)?.into_obj())
    })
}

/// `instance : MonadBacktrack SavedState MetaM`: `saveState := Meta.saveState`,
/// `restoreState s := s.restore`.
pub fn inst_monad_backtrack_saved_state_meta_m()
-> lean_types::lean::util::monad_backtrack::MonadBacktrack<Obj> {
    use lean_types::lean::util::monad_backtrack::{MonadBacktrack, MonadBacktrackApi as _};
    let save = meta_action(|m| Ok(crate::basic_state::save_state(m)?.into_obj()));
    let restore = meta_fn1(|m, s| {
        let s = lean_types::lean::meta::basic::SavedState::from_obj(s);
        crate::basic_state::saved_state_restore(m, &s)?;
        Ok(Obj::boxed(0))
    });
    MonadBacktrack::mk(save.into_obj(), restore.into_obj())
}

// -------------------------------------------------------------------------------------------------
// The `StateM` MonadMCtx instances (Lean/Meta/AbstractMVars.lean, Lean/Meta/SynthInstance.lean).
// A `StateM σ α` action is a pure closure from the state to `(a, s)`.

/// `instance : MonadMCtx M` for `M := StateM σ`, over σ's `mctx` field.
fn state_m_monad_mctx<S: Value + Clone + 'static>(
    mctx_of: fn(&S) -> lean_types::lean::metavar_context::MetavarContext,
    with_mctx: fn(S, lean_types::lean::metavar_context::MetavarContext) -> S,
) -> lean_types::lean::metavar_context::MonadMCtx<Obj> {
    use lean_types::lean::metavar_context::{MetavarContext, MonadMCtx, MonadMCtxApi as _};
    // `getMCtx := return (← get).mctx`
    let get = Closure::from_fn(1, move |mut args| {
        let s = S::from_obj(args.remove(0));
        let mctx = mctx_of(&s);
        lean_types::Prod::new(mctx, s).into_obj()
    });
    // `modifyMCtx f := modify fun s => { s with mctx := f s.mctx }`
    let modify = Closure::from_fn(2, move |mut args| {
        let f = Closure::from_obj(args.remove(0));
        let s = S::from_obj(args.remove(0));
        let mctx = MetavarContext::from_obj(f.apply(vec![mctx_of(&s).into_obj()]));
        lean_types::Prod::new(Obj::boxed(0), with_mctx(s, mctx)).into_obj()
    });
    MonadMCtx::mk(get.into_obj(), modify.into_obj())
}

/// `AbstractMVars.instMonadMCtxM`.
pub fn abstract_mvars_inst_monad_mctx_m() -> lean_types::lean::metavar_context::MonadMCtx<Obj> {
    use lean_types::lean::meta::abstract_m_vars::{State, StateApi as _};
    state_m_monad_mctx::<State>(|s| s.mctx().clone(), |s, m| s.with_mctx(m))
}

/// `SynthInstance.MkTableKey.instMonadMCtxM`.
pub fn mk_table_key_inst_monad_mctx_m() -> lean_types::lean::metavar_context::MonadMCtx<Obj> {
    use lean_types::lean::meta::synth_instance::{MkTableKeyState, MkTableKeyStateApi as _};
    state_m_monad_mctx::<MkTableKeyState>(|s| s.mctx().clone(), |s, m| s.with_mctx(m))
}

// -------------------------------------------------------------------------------------------------
// Monad MetaM and Alternative MetaM (Lean/Meta/Basic.lean)

/// Runs a `MetaM α` action closure.
fn run_action(m: &mut MetaM<'_>, action: Obj) -> Result<Obj, Obj> {
    Closure::from_obj(action).call(m, vec![])
}

/// `x ()` for a thunk `x : Unit → MetaM α`: the action.
fn force(thunk: Obj) -> Obj {
    Closure::from_obj(thunk).apply(vec![Obj::boxed(0)])
}

/// A `MetaM` method with `n` explicit arguments (erased type arguments included).
fn meta_method(n: usize, f: fn(&mut MetaM<'_>, Vec<Obj>) -> Result<Obj, Obj>) -> Obj {
    Closure::from_monadic_fn::<MetaFamily>(n, move |m, args| f(m, args)).into_obj()
}

/// `instance : Monad MetaM := { pure := i.pure, bind := i.bind }`, the other fields Monad's and
/// Functor's defaults over them (`map f x := bind x (pure ∘ f)`, `seq f x := bind f fun y =>
/// Functor.map y (x ())`, `seqLeft x y := bind x fun a => bind (y ()) fun _ => pure a`,
/// `seqRight x y := bind x fun _ => y ()`, `mapConst := map ∘ Function.const _`). Every method
/// takes its erased type arguments first. Built once: Alternative MetaM shares its Applicative.
static META_MONAD: lean_obj::LeanLazy<lean_types::init::prelude::Monad<Obj>> =
    lean_obj::LeanLazy::new(|| {
        use lean_types::init::prelude::{
            Applicative, ApplicativeApi as _, Bind, BindApi as _, Functor, FunctorApi as _, Monad,
            MonadApi as _, Pure, PureApi as _, Seq, SeqApi as _, SeqLeft, SeqLeftApi as _,
            SeqRight, SeqRightApi as _,
        };
        // `pure {α} a`
        let pure = meta_method(2, |_, mut a| Ok(a.remove(1)));
        // `bind {α β} x f`
        let bind = meta_method(4, |m, mut a| {
            let f = a.remove(3);
            let v = run_action(m, a.remove(2))?;
            Closure::from_obj(f).call(m, vec![v])
        });
        // `map {α β} f x`
        let map = meta_method(4, |m, mut a| {
            let x = a.remove(3);
            let f = a.remove(2);
            let v = run_action(m, x)?;
            Ok(Closure::from_obj(f).apply(vec![v]))
        });
        // `mapConst {α β} a x`
        let map_const = meta_method(4, |m, mut a| {
            let x = a.remove(3);
            let c = a.remove(2);
            run_action(m, x)?;
            Ok(c)
        });
        // `seq {α β} f x`
        let seq = meta_method(4, |m, mut a| {
            let x = a.remove(3);
            let g = run_action(m, a.remove(2))?;
            let v = run_action(m, force(x))?;
            Ok(Closure::from_obj(g).apply(vec![v]))
        });
        // `seqLeft {α β} x y`
        let seq_left = meta_method(4, |m, mut a| {
            let y = a.remove(3);
            let v = run_action(m, a.remove(2))?;
            run_action(m, force(y))?;
            Ok(v)
        });
        // `seqRight {α β} x y`
        let seq_right = meta_method(4, |m, mut a| {
            let y = a.remove(3);
            run_action(m, a.remove(2))?;
            run_action(m, force(y))
        });
        let applicative = Applicative::mk(
            Functor::mk(map, map_const),
            Pure::mk(pure),
            Seq::mk(seq),
            SeqLeft::mk(seq_left),
            SeqRight::mk(seq_right),
        );
        Monad::mk(applicative, Bind::mk(bind))
    });

/// `instMonadMetaM`.
pub fn inst_monad_meta_m() -> lean_types::init::prelude::Monad<Obj> {
    META_MONAD.get().clone()
}

/// `instance : Alternative MetaM`: `failure := throwError "failed"` and `orElse := Meta.orElse`
/// (`let s ← saveState; try x catch _ => s.restore; y ()`), over Monad MetaM's Applicative.
pub fn inst_alternative_meta_m() -> lean_types::init::control::basic::Alternative<Obj> {
    use lean_types::init::control::basic::{Alternative, AlternativeApi as _};
    use lean_types::init::prelude::MonadApi as _;
    // `failure {α}`
    let failure = meta_method(1, |m, _| {
        crate::imports::throw_error_meta::<Obj>(m, slean_core::m!("failed"))
            .map_err(Value::into_obj)
    });
    // `orElse {α} x y`
    let or_else = meta_method(3, |m, mut a| {
        let y = a.remove(2);
        let x = a.remove(1);
        let s = crate::basic_state::save_state(m).map_err(Value::into_obj)?;
        lean_obj::except::try_catch(
            m,
            |m| run_action(m, x).map_err(lean_types::lean::exception::Exception::from_obj),
            |m, _ex| {
                crate::basic_state::saved_state_restore(m, &s)?;
                run_action(m, force(y)).map_err(lean_types::lean::exception::Exception::from_obj)
            },
        )
        .map_err(Value::into_obj)
    });
    Alternative::mk(META_MONAD.get().to_applicative().clone(), failure, or_else)
}
