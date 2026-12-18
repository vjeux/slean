//! Port of `Lean.Server.Test.Runner` (`src/Lean/Server/Test/Runner.lean`): the interactive test
//! runner (the client side of `tests/lean/interactive`). Its derived JSON instances stay
//! compiled.

use crate::server::support;
use lean_obj::closure::{Closure, est_out};
use lean_obj::{LArray, LString, Nat, Obj, Shared, Value};
use lean_types::init::prelude::Name;
use lean_types::init::system::io_error::Error as IoError;
use lean_types::lean::data::json::basic::{Json, JsonApi};
use lean_types::lean::data::lsp::diagnostics::DiagnosticWithApi;
use lean_types::lean::server::test::runner::{
    HighlightedMsgEmbed, HighlightedMsgEmbedApi, HighlightedMsgEmbedView, HighlightedSubexprInfo,
    HighlightedSubexprInfoApi, HighlightedSubexprInfoView, Hyp, HypApi, InfoPopup, InfoPopupApi,
    InteractiveGoal, InteractiveGoalApi, InteractiveGoalCore, InteractiveGoalCoreApi,
    InteractiveGoals, InteractiveGoalsApi, InteractiveTermGoal, InteractiveTermGoalApi, MsgEmbed,
    MsgEmbedApi, MsgEmbedView, NormalizeState, NormalizeStateApi, StrictOrLazy, StrictOrLazyApi,
    StrictOrLazyView, SubexprInfo, SubexprInfoApi,
};
use lean_types::lean::widget::tagged_text::{TaggedText, TaggedTextApi, TaggedTextView};
use lean_types::lean_std::data::tree_map::basic::TreeMap;
use lean_types::prelude::*;
use lean_types::{Boxed, Option as LOption, Prod, ProdApi};
use slean_rt::containers::tree_map::TreeMapExt;

// ---------------------------------------------------------------------------------------------
// `Client`: the normalization of RPC references (`NormalizeM := StateM NormalizeState`).

/// The `NormalizeState` threaded through the normalization functions.
struct Norm {
    fresh_ptr: usize,
    known_ptrs: TreeMap<Boxed<usize>, Boxed<usize>>,
}

impl Norm {
    fn of(s: &NormalizeState) -> Norm {
        Norm {
            fresh_ptr: s.fresh_ptr(),
            known_ptrs: s.known_ptrs().clone(),
        }
    }

    fn to_lean(&self) -> NormalizeState {
        NormalizeState::mk(self.fresh_ptr, self.known_ptrs.clone())
    }
}

fn usize_cmp(a: &Boxed<usize>, b: &Boxed<usize>) -> std::cmp::Ordering {
    a.get().cmp(&b.get())
}

/// `Client.normalizedRef ref`: the reference's index in order of first appearance.
fn normalized_ref_(s: &mut Norm, r: usize) -> usize {
    if let Some(ptr) = s.known_ptrs.get(usize_cmp, &Boxed::new(r)) {
        return ptr.get();
    }
    let ptr = s.fresh_ptr;
    s.fresh_ptr = s.fresh_ptr.wrapping_add(1);
    let known = std::mem::replace(&mut s.known_ptrs, TreeMap::empty());
    s.known_ptrs = known.insert(usize_cmp, Boxed::new(r), Boxed::new(ptr));
    ptr
}

/// `TaggedText.mapM f tt` in `NormalizeM`.
fn tagged_text_map_m<A: Value + Clone, B: Value>(
    s: &mut Norm,
    tt: &TaggedText<A>,
    f: &mut dyn FnMut(&mut Norm, &A) -> B,
) -> TaggedText<B> {
    match tt.view() {
        TaggedTextView::Text { a0 } => TaggedText::text(a0.clone()),
        TaggedTextView::Append { a0 } => {
            let xs: Vec<TaggedText<B>> = a0.iter().map(|t| tagged_text_map_m(s, t, f)).collect();
            TaggedText::append(LArray::from_vec(xs))
        }
        TaggedTextView::Tag { a0, a1 } => {
            let t = f(s, a0);
            let a = tagged_text_map_m(s, a1, f);
            TaggedText::tag(t, a)
        }
        _ => unreachable!(),
    }
}

/// `Client.SubexprInfo.normalize i`.
fn subexpr_info_normalize_(s: &mut Norm, i: &SubexprInfo) -> SubexprInfo {
    let info = normalized_ref_(s, i.info());
    i.clone().with_info(info)
}

/// `Client.Hyp.normalize h`.
fn hyp_normalize_(s: &mut Norm, h: &Hyp) -> Hyp {
    let ty = tagged_text_map_m(s, h.r#type(), &mut |s, i| subexpr_info_normalize_(s, i));
    let val = match h.val_q().get() {
        None => LOption::none(),
        Some(v) => LOption::some(tagged_text_map_m(s, v, &mut |s, i| {
            subexpr_info_normalize_(s, i)
        })),
    };
    h.clone()
        .with_type(ty)
        .with_fvar_ids(LArray::new())
        .with_val_q(val)
}

/// `Client.InteractiveGoalCore.normalize g`.
fn interactive_goal_core_normalize_(s: &mut Norm, g: &InteractiveGoalCore) -> InteractiveGoalCore {
    let hyps: Vec<Hyp> = g.hyps().iter().map(|h| hyp_normalize_(s, h)).collect();
    let ty = tagged_text_map_m(s, g.r#type(), &mut |s, i| subexpr_info_normalize_(s, i));
    let ctx = normalized_ref_(s, g.ctx());
    g.clone()
        .with_hyps(LArray::from_vec(hyps))
        .with_type(ty)
        .with_ctx(ctx)
}

/// `Client.InteractiveGoal.normalize goal`.
fn interactive_goal_normalize_(s: &mut Norm, goal: &InteractiveGoal) -> InteractiveGoal {
    let core = interactive_goal_core_normalize_(s, goal.to_interactive_goal_core());
    goal.clone()
        .with_mvar_id(lean_types::lean::expr::MVarId::mk(Name::from_obj(
            Obj::boxed(0),
        )))
        .with_to_interactive_goal_core(core)
}

/// `Client.InteractiveGoals.normalize gs`.
fn interactive_goals_normalize_(s: &mut Norm, gs: &InteractiveGoals) -> InteractiveGoals {
    let goals: Vec<InteractiveGoal> = gs
        .goals()
        .iter()
        .map(|g| interactive_goal_normalize_(s, g))
        .collect();
    InteractiveGoals::mk(LArray::from_vec(goals))
}

/// `Client.InteractiveTermGoal.normalize g`.
fn interactive_term_goal_normalize_(s: &mut Norm, g: &InteractiveTermGoal) -> InteractiveTermGoal {
    let term = normalized_ref_(s, g.term());
    let core = interactive_goal_core_normalize_(s, g.to_interactive_goal_core());
    g.clone()
        .with_term(term)
        .with_to_interactive_goal_core(core)
}

/// `Client.MsgEmbed.normalize m`.
fn msg_embed_normalize_(s: &mut Norm, m: &MsgEmbed) -> MsgEmbed {
    match m.view() {
        MsgEmbedView::Expr { a0 } => MsgEmbed::expr(tagged_text_map_m(s, a0, &mut |s, i| {
            subexpr_info_normalize_(s, i)
        })),
        MsgEmbedView::Goal { a0 } => MsgEmbed::goal(interactive_goal_normalize_(s, a0)),
        MsgEmbedView::Widget { wi, alt } => MsgEmbed::widget(
            wi.clone(),
            tagged_text_map_m(s, alt, &mut |s, e| msg_embed_normalize_(s, e)),
        ),
        MsgEmbedView::Trace {
            indent,
            cls,
            msg,
            collapsed,
            children,
        } => {
            let msg = tagged_text_map_m(s, msg, &mut |s, e| msg_embed_normalize_(s, e));
            let children = match children.view() {
                StrictOrLazyView::Lazy { a0 } => StrictOrLazy::lazy(a0.clone()),
                StrictOrLazyView::Strict { a0 } => {
                    let cs: Vec<TaggedText<MsgEmbed>> = a0
                        .iter()
                        .map(|c| tagged_text_map_m(s, c, &mut |s, e| msg_embed_normalize_(s, e)))
                        .collect();
                    StrictOrLazy::strict(LArray::from_vec(cs))
                }
                _ => unreachable!(),
            };
            MsgEmbed::trace(indent.clone(), cls.clone(), msg, collapsed, children)
        }
        _ => unreachable!(),
    }
}

/// `Client.HighlightedSubexprInfo.normalize i`.
fn highlighted_subexpr_info_normalize_(
    s: &mut Norm,
    i: &HighlightedSubexprInfo,
) -> HighlightedSubexprInfo {
    match i.view() {
        HighlightedSubexprInfoView::Highlighted => HighlightedSubexprInfo::highlighted(),
        HighlightedSubexprInfoView::Subexpr { info } => {
            HighlightedSubexprInfo::subexpr(subexpr_info_normalize_(s, info))
        }
        _ => unreachable!(),
    }
}

/// `Client.HighlightedMsgEmbed.normalize m`.
fn highlighted_msg_embed_normalize_(s: &mut Norm, m: &HighlightedMsgEmbed) -> HighlightedMsgEmbed {
    match m.view() {
        HighlightedMsgEmbedView::Expr { a0 } => {
            HighlightedMsgEmbed::expr(tagged_text_map_m(s, a0, &mut |s, i| {
                highlighted_subexpr_info_normalize_(s, i)
            }))
        }
        HighlightedMsgEmbedView::Goal { a0 } => {
            HighlightedMsgEmbed::goal(interactive_goal_normalize_(s, a0))
        }
        HighlightedMsgEmbedView::Widget { wi, alt } => HighlightedMsgEmbed::widget(
            wi.clone(),
            tagged_text_map_m(s, alt, &mut |s, e| highlighted_msg_embed_normalize_(s, e)),
        ),
        HighlightedMsgEmbedView::Trace {
            indent,
            cls,
            msg,
            collapsed,
            children,
        } => {
            let msg = tagged_text_map_m(s, msg, &mut |s, e| highlighted_msg_embed_normalize_(s, e));
            let children = match children.view() {
                StrictOrLazyView::Lazy { a0 } => StrictOrLazy::lazy(a0.clone()),
                StrictOrLazyView::Strict { a0 } => {
                    let cs: Vec<TaggedText<HighlightedMsgEmbed>> = a0
                        .iter()
                        .map(|c| {
                            tagged_text_map_m(s, c, &mut |s, e| {
                                highlighted_msg_embed_normalize_(s, e)
                            })
                        })
                        .collect();
                    StrictOrLazy::strict(LArray::from_vec(cs))
                }
                _ => unreachable!(),
            };
            HighlightedMsgEmbed::trace(indent.clone(), cls.clone(), msg, collapsed, children)
        }
        HighlightedMsgEmbedView::Highlighted => HighlightedMsgEmbed::highlighted(),
        _ => unreachable!(),
    }
}

/// `Client.InfoPopup.normalize p` (`NormalizeM.run (s := {})`).
fn info_popup_normalize_(p: &InfoPopup) -> InfoPopup {
    let mut s = Norm {
        fresh_ptr: 0,
        known_ptrs: TreeMap::empty(),
    };
    let ty = match p.r#type().get() {
        None => LOption::none(),
        Some(t) => LOption::some(tagged_text_map_m(&mut s, t, &mut |s, i| {
            subexpr_info_normalize_(s, i)
        })),
    };
    let ex = match p.expr_explicit().get() {
        None => LOption::none(),
        Some(t) => LOption::some(tagged_text_map_m(&mut s, t, &mut |s, i| {
            subexpr_info_normalize_(s, i)
        })),
    };
    p.clone().with_type(ty).with_expr_explicit(ex)
}

// The compiled entries of the normalization (`NormalizeM α` = `NormalizeState → α × NormalizeState`).

/// `Client.normalizedRef ref`.
#[lean_obj::lean_export("Lean.Server.Test.Runner.Client.normalizedRef", boxed)]
pub fn normalized_ref(r: usize, s: NormalizeState) -> Prod<Boxed<usize>, NormalizeState> {
    let mut n = Norm::of(&s);
    let p = normalized_ref_(&mut n, r);
    Prod::new(Boxed::new(p), n.to_lean())
}

/// `Client.SubexprInfo.normalize i`.
#[lean_obj::lean_export("Lean.Server.Test.Runner.Client.SubexprInfo.normalize")]
pub fn subexpr_info_normalize(
    i: SubexprInfo,
    s: NormalizeState,
) -> Prod<SubexprInfo, NormalizeState> {
    let mut n = Norm::of(&s);
    let r = subexpr_info_normalize_(&mut n, &i);
    Prod::new(r, n.to_lean())
}

/// `Client.Hyp.normalize h`.
#[lean_obj::lean_export("Lean.Server.Test.Runner.Client.Hyp.normalize")]
pub fn hyp_normalize(h: Hyp, s: NormalizeState) -> Prod<Hyp, NormalizeState> {
    let mut n = Norm::of(&s);
    let r = hyp_normalize_(&mut n, &h);
    Prod::new(r, n.to_lean())
}

/// `Client.InteractiveGoalCore.normalize g`.
#[lean_obj::lean_export("Lean.Server.Test.Runner.Client.InteractiveGoalCore.normalize")]
pub fn interactive_goal_core_normalize(
    g: InteractiveGoalCore,
    s: NormalizeState,
) -> Prod<InteractiveGoalCore, NormalizeState> {
    let mut n = Norm::of(&s);
    let r = interactive_goal_core_normalize_(&mut n, &g);
    Prod::new(r, n.to_lean())
}

/// `Client.InteractiveGoal.normalize goal`.
#[lean_obj::lean_export("Lean.Server.Test.Runner.Client.InteractiveGoal.normalize")]
pub fn interactive_goal_normalize(
    g: InteractiveGoal,
    s: NormalizeState,
) -> Prod<InteractiveGoal, NormalizeState> {
    let mut n = Norm::of(&s);
    let r = interactive_goal_normalize_(&mut n, &g);
    Prod::new(r, n.to_lean())
}

/// `Client.InteractiveGoals.normalize gs`.
#[lean_obj::lean_export("Lean.Server.Test.Runner.Client.InteractiveGoals.normalize")]
pub fn interactive_goals_normalize(
    g: InteractiveGoals,
    s: NormalizeState,
) -> Prod<InteractiveGoals, NormalizeState> {
    let mut n = Norm::of(&s);
    let r = interactive_goals_normalize_(&mut n, &g);
    Prod::new(r, n.to_lean())
}

/// `Client.InteractiveTermGoal.normalize g`.
#[lean_obj::lean_export("Lean.Server.Test.Runner.Client.InteractiveTermGoal.normalize")]
pub fn interactive_term_goal_normalize(
    g: InteractiveTermGoal,
    s: NormalizeState,
) -> Prod<InteractiveTermGoal, NormalizeState> {
    let mut n = Norm::of(&s);
    let r = interactive_term_goal_normalize_(&mut n, &g);
    Prod::new(r, n.to_lean())
}

/// `Client.MsgEmbed.normalize m`.
#[lean_obj::lean_export("Lean.Server.Test.Runner.Client.MsgEmbed.normalize")]
pub fn msg_embed_normalize(m: MsgEmbed, s: NormalizeState) -> Prod<MsgEmbed, NormalizeState> {
    let mut n = Norm::of(&s);
    let r = msg_embed_normalize_(&mut n, &m);
    Prod::new(r, n.to_lean())
}

/// `Client.HighlightedSubexprInfo.normalize i`.
#[lean_obj::lean_export("Lean.Server.Test.Runner.Client.HighlightedSubexprInfo.normalize")]
pub fn highlighted_subexpr_info_normalize(
    i: HighlightedSubexprInfo,
    s: NormalizeState,
) -> Prod<HighlightedSubexprInfo, NormalizeState> {
    let mut n = Norm::of(&s);
    let r = highlighted_subexpr_info_normalize_(&mut n, &i);
    Prod::new(r, n.to_lean())
}

/// `Client.HighlightedMsgEmbed.normalize m`.
#[lean_obj::lean_export("Lean.Server.Test.Runner.Client.HighlightedMsgEmbed.normalize")]
pub fn highlighted_msg_embed_normalize(
    m: HighlightedMsgEmbed,
    s: NormalizeState,
) -> Prod<HighlightedMsgEmbed, NormalizeState> {
    let mut n = Norm::of(&s);
    let r = highlighted_msg_embed_normalize_(&mut n, &m);
    Prod::new(r, n.to_lean())
}

/// `Client.InfoPopup.normalize p`.
#[lean_obj::lean_export("Lean.Server.Test.Runner.Client.InfoPopup.normalize")]
pub fn info_popup_normalize(p: InfoPopup) -> InfoPopup {
    info_popup_normalize_(&p)
}

/// `Client.InteractiveDiagnostic.normalize d`: its message normalized from a fresh state.
fn interactive_diagnostic_normalize_(d: &InteractiveDiagnostic) -> InteractiveDiagnostic {
    let mut s = Norm {
        fresh_ptr: 0,
        known_ptrs: TreeMap::empty(),
    };
    let msg = tagged_text_map_m(&mut s, d.message(), &mut |s, e| msg_embed_normalize_(s, e));
    d.clone().with_message(msg)
}

/// `Client.InteractiveDiagnostic.normalize d`.
#[lean_obj::lean_export("Lean.Server.Test.Runner.Client.InteractiveDiagnostic.normalize")]
pub fn interactive_diagnostic_normalize(d: InteractiveDiagnostic) -> InteractiveDiagnostic {
    interactive_diagnostic_normalize_(&d)
}

/// `Client.normalizeInteractiveDiagnostics diags`: normalized, sorted by full range, then text.
#[lean_obj::lean_export("Lean.Server.Test.Runner.Client.normalizeInteractiveDiagnostics")]
pub fn normalize_interactive_diagnostics(
    diags: LArray<InteractiveDiagnostic>,
) -> LArray<InteractiveDiagnostic> {
    let ord = crate::lean_globals::lean::data::lsp::basic_aux::INST_ORD_RANGE
        .get()
        .clone()
        .into_obj();
    let keyed: Vec<(
        InteractiveDiagnostic,
        lean_types::lean::data::lsp::basic_aux::Range,
        LString,
    )> = diags
        .iter()
        .map(|d| {
            let d = interactive_diagnostic_normalize_(d);
            let r = crate::data::data::lsp::diagnostic_full_range(::lean_obj::Value::cast_ref(
                ::lean_obj::Value::as_obj(&d),
            ));
            let t = crate::server::widget::tagged_text::strip_tags(::lean_obj::Value::from_obj(
                ::lean_obj::Value::into_obj(d.message().clone()),
            ));
            (d, r, t)
        })
        .collect();
    // `List.mergeSort` is stable, so a stable sort by the same order gives the same result.
    let mut keyed = keyed;
    keyed.sort_by(|a, b| {
        let o = Closure::from_obj(ord.clone())
            .apply(vec![a.1.clone().into_obj(), b.1.clone().into_obj()]);
        let o = match o.unbox() {
            Some(0) => std::cmp::Ordering::Less,
            Some(1) => std::cmp::Ordering::Equal,
            _ => std::cmp::Ordering::Greater,
        };
        o.then_with(|| a.2.as_str().cmp(b.2.as_str()))
    });
    LArray::from_vec(keyed.into_iter().map(|k| k.0).collect())
}

/// `GetWidgetsResponse.debugJson r`.
#[lean_obj::lean_export("Lean.Widget.GetWidgetsResponse.debugJson")]
pub fn get_widgets_response_debug_json(
    r: lean_types::lean::widget::user_widget::GetWidgetsResponse,
) -> Json {
    use lean_types::lean::widget::user_widget::{GetWidgetsResponseApi, PanelWidgetInstanceApi};
    let mk_obj = |kvs: Vec<(&str, Json)>| {
        let l: Vec<Prod<LString, Json>> = kvs
            .into_iter()
            .map(|(k, v)| Prod::new(LString::new(k), v))
            .collect();
        crate::data::data::json::mk_obj(&lean_types::List::from_vec(l))
    };
    let widgets: Vec<Json> = r
        .widgets()
        .iter()
        .map(|w| {
            use lean_types::lean::widget::types::WidgetInstanceApi;
            let wi = w.to_widget_instance();
            // `w.props.run' {}`
            let r =
                Closure::from_obj(wi.props().clone()).apply1(empty_rpc_object_store().into_obj());
            let props = Prod::<Json, Obj>::from_obj(r).fst().clone();
            mk_obj(vec![
                (
                    "id",
                    to_json_with(
                        crate::lean_globals::lean::data::json::from_to_json::basic::INST_TO_JSON_NAME
                            .get()
                            .clone()
                            .into_obj(),
                        wi.id().clone().into_obj(),
                    ),
                ),
                (
                    "javascriptHash",
                    to_json_with(
                        crate::lean_globals::lean::data::json::from_to_json::basic::INST_TO_JSON_U_INT64
                            .get()
                            .clone()
                            .into_obj(),
                        Boxed::new(wi.javascript_hash()).into_obj(),
                    ),
                ),
                ("props", props),
                ("range", to_json_option_range(w.range_q())),
            ])
        })
        .collect();
    mk_obj(vec![("widgets", Json::arr(LArray::from_vec(widgets)))])
}

/// `Client.patchUri s`: a `file://` URI of a file under the Lean sources or the tests, made
/// relative to its deepest `/src/{Init,Lean,Std}/` or `/tests/misc_dir/` component.
#[lean_obj::lean_export("Lean.Server.Test.Runner.patchUri", io, boxed)]
pub fn patch_uri(s: LString) -> Result<LString, IoError> {
    let patterns = ["/src/Init/", "/src/Lean/", "/src/Std/", "/tests/misc_dir/"];
    let Some(path) = crate::core::rt::compat::file_uri_to_path_q(&s)
        .get()
        .cloned()
    else {
        return Ok(s);
    };
    let path = match lean_types::externs::init::system::io::real_path(path) {
        Ok(p) => p,
        Err(_) => return Ok(s),
    };
    // `String.intercalate "/" path.components` (the identity on POSIX paths).
    use lean_types::init::system::file_path::FilePathApi;
    let path_s = path.to_string().as_str().to_string();
    let path_s = path_s.split('/').collect::<Vec<_>>().join("/");
    // The last match of each pattern; the deepest of them.
    let deepest = patterns
        .iter()
        .filter_map(|p| path_s.match_indices(p).last().map(|(i, _)| i))
        .rev()
        .fold(0usize, |deepest, m| if m > deepest { m } else { deepest });
    let rest = &path_s[deepest..];
    let p = lean_types::init::system::file_path::FilePath::mk(LString::new(rest));
    let p = slean_init::system::init::system::file_path::normalize(p);
    Ok(slean_init::system::init::system::uri::path_to_uri(p))
}

/// `Client.patchUris j`: `patchUri` on every string in `j`.
#[lean_obj::lean_export("Lean.Server.Test.Runner.patchUris", io, boxed)]
pub fn patch_uris(j: Json) -> Result<Json, IoError> {
    use lean_types::lean::data::json::basic::JsonView;
    match j.view() {
        JsonView::Null | JsonView::Bool { .. } | JsonView::Num { .. } => Ok(rebuild_scalar(&j)),
        JsonView::Arr { elems } => {
            let mut out = Vec::with_capacity(elems.len());
            for e in elems.iter() {
                out.push(patch_uris(e.clone())?);
            }
            Ok(Json::arr(LArray::from_vec(out)))
        }
        JsonView::Obj { kv_pairs } => {
            let kvs: TreeMap<LString, Json> = Value::from_obj((*kv_pairs).clone().into_obj());
            let entries = kvs.foldl(Vec::new(), |mut acc, k, v| {
                acc.push((k.clone(), v.clone()));
                acc
            });
            let mut acc: TreeMap<LString, Json> = TreeMap::empty();
            for (k, v) in entries {
                let v = patch_uris(v)?;
                acc = acc.insert(|a: &LString, b: &LString| a.as_str().cmp(b.as_str()), k, v);
            }
            Ok(Json::obj_(lean_obj::Value::from_obj(
                lean_obj::Value::into_obj(acc),
            )))
        }
        JsonView::Str { s } => Ok(Json::str(patch_uri(s.clone())?)),
        _ => unreachable!(),
    }
}

/// `return .null` / `.bool b` / `.num n`: a fresh node of the same scalar.
fn rebuild_scalar(j: &Json) -> Json {
    use lean_types::lean::data::json::basic::JsonView;
    match j.view() {
        JsonView::Null => Json::null(),
        JsonView::Bool { b } => Json::bool(b),
        JsonView::Num { n } => Json::num(n.clone()),
        _ => j.clone(),
    }
}

/// `Client.printOutputLn j`: `IO.eprintln (← patchUris j)`.
#[lean_obj::lean_export("Lean.Server.Test.Runner.printOutputLn", io, boxed, types(ret = "()"))]
pub fn print_output_ln(j: Json) -> Result<Obj, IoError> {
    let j = patch_uris(j)?;
    let inst = crate::lean_globals::lean::data::json::printer::INST_TO_STRING
        .get()
        .clone();
    slean_init::system::init::system::io::eprintln(lean_obj::retype(inst), j.into_obj())
        .map(|()| Obj::boxed(0))
}

/// `toJson a` with the instance `inst` (`ToJson α` is its `toJson` function).
fn to_json_with(inst: Obj, a: Obj) -> Json {
    Json::from_obj(Closure::from_obj(inst).apply1(a))
}

/// `toJson r?` for an `Option Lsp.Range`.
fn to_json_option_range(r: &LOption<lean_types::lean::data::lsp::basic_aux::Range>) -> Json {
    let inst = crate::data::data::json_from_to::inst_to_json_option(::lean_obj::Value::from_obj(
        ::lean_obj::Value::into_obj(
            crate::lean_globals::lean::data::lsp::basic_aux::INST_TO_JSON_RANGE
                .get()
                .clone(),
        ),
    ));
    to_json_with(inst.into_obj(), r.clone().into_obj())
}

/// `({} : RpcObjectStore)`.
fn empty_rpc_object_store() -> lean_types::lean::server::rpc::basic::RpcObjectStore {
    use lean_types::lean::server::rpc::basic::{RpcObjectStore, RpcObjectStoreApi, RpcWireFormat};
    // `PersistentHashMap.empty` ignores its `BEq`/`Hashable` instances.
    let beq = Value::from_obj(
        slean_init::lean_globals::init::prelude::INST_B_EQ
            .get()
            .clone()
            .into_obj(),
    );
    let hash = Value::from_obj(
        slean_init::lean_globals::init::prelude::INST_HASHABLE_NAME
            .get()
            .clone()
            .into_obj(),
    );
    RpcObjectStore::mk(
        ::lean_obj::retype(crate::data::data::persistent_hash_map::empty(&beq, &hash)),
        ::lean_obj::retype(crate::data::data::persistent_hash_map::empty(&beq, &hash)),
        0,
        RpcWireFormat::V1,
    )
}

/// `Lsp.DiagnosticWith (TaggedText MsgEmbed)`.
type InteractiveDiagnostic =
    lean_types::lean::data::lsp::diagnostics::DiagnosticWith<TaggedText<MsgEmbed>>;

// ---------------------------------------------------------------------------------------------
// `RunnerM := StateT RunnerState Ipc.IpcM`: Rust functions take the state by `&mut` and the
// server process; the compiled entries thread it through `(α × RunnerState)`.

use lean_types::init::system::io::Child;
use lean_types::lean::data::json::from_to_json::basic::{FromJson, ToJson};
use lean_types::lean::data::json_rpc::{
    Notification, NotificationApi, Request, RequestApi, RequestID, RequestIDApi, Response,
    ResponseApi,
};
use lean_types::lean::server::test::runner::{RunnerState, RunnerStateApi};

type St = RunnerState;
type R<T> = Result<T, IoError>;

/// `(n : RequestID)` (`JsonNumber.fromNat`, then `RequestID.num`).
fn request_id(n: &Nat) -> RequestID {
    use lean_types::lean::data::json::basic::{JsonNumber, JsonNumberApi};
    RequestID::num(JsonNumber::mk(lean_obj::Int::of_nat(n), Nat::small(0)))
}

/// Runs a `RunnerM` Rust body as a compiled entry: `(result, state)`.
fn run_entry<T: Value>(
    s: St,
    child: &Child,
    f: impl FnOnce(&mut St, &Child) -> R<T>,
) -> R<Prod<T, St>> {
    let mut s = s;
    let r = f(&mut s, child)?;
    Ok(Prod::new(r, s))
}

fn modify(s: &mut St, f: impl FnOnce(St) -> St) {
    let old = std::mem::replace(s, Value::from_obj(Obj::boxed(0)));
    *s = f(old);
}

/// `advanceRequestNo`.
fn advance_request_no_(s: &mut St) {
    modify(s, |s| {
        let n = s.request_no().add(&Nat::small(1));
        s.with_request_no(n)
    });
}

/// `advanceVersionNo`.
fn advance_version_no_(s: &mut St) {
    modify(s, |s| {
        let n = s.version_no().add(&Nat::small(1));
        s.with_version_no(n)
    });
}

/// `setSynced`.
fn set_synced_(s: &mut St) {
    modify(s, |s| s.with_synced(true));
}

/// `setDesynced`.
fn set_desynced_(s: &mut St) {
    modify(s, |s| s.with_synced(false));
}

/// `toJson a` with the instance `inst`.
fn to_json_inst<A: Value>(inst: &ToJson<A>, a: &A) -> Json {
    to_json_with(inst.clone().into_obj(), a.clone().into_obj())
}

/// `request method p β`: sends the request, then reads its response's result.
fn request_(
    s: &mut St,
    child: &Child,
    method: &LString,
    to_json: &ToJson<Obj>,
    p: &Obj,
    from_json: &FromJson<Obj>,
) -> R<Obj> {
    let req_no = s.request_no().clone();
    let req = Request::<Obj>::mk(request_id(&req_no), method.clone(), p.clone());
    crate::data::data::lsp_ipc::write_request(to_json.clone(), req, child)?;
    advance_request_no_(s);
    let r: Response<Obj> = crate::data::data::lsp_ipc::read_response_as(
        request_id(&req_no),
        from_json.clone(),
        child,
    )?;
    Ok(r.result().clone())
}

/// `requestWithLoggedResponse method p β logParam`.
fn request_with_logged_response_(
    s: &mut St,
    child: &Child,
    method: &LString,
    to_json: &ToJson<Obj>,
    p: &Obj,
    from_json: &FromJson<Obj>,
    to_json_b: &ToJson<Obj>,
    log_param: bool,
) -> R<Obj> {
    if log_param {
        print_output_ln(to_json_inst(to_json, p))?;
    }
    let r = request_(s, child, method, to_json, p, from_json)?;
    print_output_ln(to_json_inst(to_json_b, &r))?;
    Ok(r)
}

/// `logResponse method p β logParam`.
fn log_response_(
    s: &mut St,
    child: &Child,
    method: &str,
    to_json: &ToJson<Obj>,
    p: &Obj,
    from_json: &FromJson<Obj>,
    to_json_b: &ToJson<Obj>,
    log_param: bool,
) -> R<()> {
    request_with_logged_response_(
        s,
        child,
        &LString::new(method),
        to_json,
        p,
        from_json,
        to_json_b,
        log_param,
    )?;
    Ok(())
}

/// `rpcRequest method p β`: connects an RPC session first if there is none.
fn rpc_request_(
    s: &mut St,
    child: &Child,
    method: &Name,
    to_json: &ToJson<Obj>,
    p: &Obj,
    from_json: &FromJson<Obj>,
) -> R<Obj> {
    use lean_types::lean::data::lsp::basic::{
        TextDocumentIdentifier, TextDocumentIdentifierApi, TextDocumentPositionParams,
        TextDocumentPositionParamsApi,
    };
    use lean_types::lean::data::lsp::extra::{
        RpcCallParams, RpcCallParamsApi, RpcConnectParams, RpcConnectParamsApi,
    };
    if s.rpc_session_id().get().is_none() {
        let connect = RpcConnectParams::mk(s.uri().clone());
        let r = request_(
            s,
            child,
            &LString::new("$/lean/rpc/connect"),
            &Value::from_obj(
                crate::lean_globals::lean::data::lsp::extra::INST_TO_JSON_RPC_CONNECT_PARAMS
                    .get()
                    .clone()
                    .into_obj(),
            ),
            &connect.into_obj(),
            &Value::from_obj(
                crate::lean_globals::lean::data::lsp::extra::INST_FROM_JSON_RPC_CONNECTED
                    .get()
                    .clone()
                    .into_obj(),
            ),
        )?;
        // `RpcConnected` is its `sessionId : UInt64`.
        let id = Boxed::<u64>::from_obj(r).get();
        modify(s, |s| s.with_rpc_session_id(LOption::some(Boxed::new(id))));
    }
    let session_id = match s.rpc_session_id().get() {
        Some(id) => id.get(),
        None => unreachable!("connected above"),
    };
    let call = RpcCallParams::mk(
        TextDocumentPositionParams::mk(
            TextDocumentIdentifier::mk(s.uri().clone()),
            s.pos().clone(),
        ),
        session_id,
        method.clone(),
        to_json_inst(to_json, p),
    );
    request_(
        s,
        child,
        &LString::new("$/lean/rpc/call"),
        &Value::from_obj(
            crate::lean_globals::lean::data::lsp::extra::INST_TO_JSON_RPC_CALL_PARAMS
                .get()
                .clone()
                .into_obj(),
        ),
        &call.into_obj(),
        from_json,
    )
}

/// `rpcRequestWithLoggedResponse method p β logParam normalize`.
fn rpc_request_with_logged_response_(
    s: &mut St,
    child: &Child,
    method: &Name,
    to_json: &ToJson<Obj>,
    p: &Obj,
    from_json: &FromJson<Obj>,
    to_json_b: &ToJson<Obj>,
    log_param: bool,
    normalize: &dyn Fn(Obj) -> Obj,
) -> R<Obj> {
    if log_param {
        print_output_ln(to_json_inst(to_json, p))?;
    }
    let r = rpc_request_(s, child, method, to_json, p, from_json)?;
    let r = normalize(r);
    print_output_ln(to_json_inst(to_json_b, &r))?;
    Ok(r)
}

/// `logRpcResponse method p β logParam normalize`.
fn log_rpc_response_(
    s: &mut St,
    child: &Child,
    method: &Name,
    to_json: &ToJson<Obj>,
    p: &Obj,
    from_json: &FromJson<Obj>,
    to_json_b: &ToJson<Obj>,
    log_param: bool,
    normalize: &dyn Fn(Obj) -> Obj,
) -> R<()> {
    rpc_request_with_logged_response_(
        s, child, method, to_json, p, from_json, to_json_b, log_param, normalize,
    )?;
    Ok(())
}

/// `reset`.
fn reset_(s: &mut St) {
    modify(s, |s| {
        s.with_synced(true)
            .with_line_no(Nat::small(0))
            .with_last_actual_line_no(Nat::small(0))
            .with_version_no(Nat::small(2))
            .with_rpc_session_id(LOption::none())
    });
}

/// `skipLineWithDirective`.
fn skip_line_with_directive_(s: &mut St) {
    modify(s, |s| {
        let n = s.line_no().add(&Nat::small(1));
        s.with_line_no(n)
    });
}

/// `skipLineWithoutDirective`.
fn skip_line_without_directive_(s: &mut St) {
    modify(s, |s| {
        let l = s.line_no().clone();
        s.with_last_actual_line_no(l.clone())
            .with_line_no(l.add(&Nat::small(1)))
    });
}

/// `expandTraces msg`: the lazy children of every trace node fetched and expanded.
fn expand_traces_(s: &mut St, child: &Child, msg: &MsgEmbed) -> R<MsgEmbed> {
    let MsgEmbedView::Trace {
        indent,
        cls,
        msg: m,
        children,
        ..
    } = msg.view()
    else {
        return Ok(msg.clone());
    };
    let children: LArray<TaggedText<MsgEmbed>> = match children.view() {
        StrictOrLazyView::Lazy { a0 } => {
            let to_json: ToJson<Obj> = Value::from_obj(
                crate::lean_globals::lean::server::test::runner::INST_TO_JSON_RPC_REF
                    .get()
                    .clone()
                    .into_obj(),
            );
            let from_json = from_json_array(from_json_tagged_text(
                crate::lean_globals::lean::server::test::runner::INST_FROM_JSON_MSG_EMBED
                    .get()
                    .clone()
                    .into_obj(),
            ));
            let r = rpc_request_(
                s,
                child,
                LAZY_TRACE_CHILDREN.get(),
                &to_json,
                &a0.clone().into_obj(),
                &from_json,
            )?;
            Value::from_obj(r)
        }
        StrictOrLazyView::Strict { a0 } => a0.clone(),
        _ => unreachable!(),
    };
    let mut out = Vec::with_capacity(children.len());
    for c in children.iter() {
        out.push(tagged_text_map_r(s, child, c, &mut |s, child, e| {
            expand_traces_(s, child, e)
        })?);
    }
    Ok(MsgEmbed::trace(
        indent.clone(),
        cls.clone(),
        m.clone(),
        false,
        StrictOrLazy::strict(LArray::from_vec(out)),
    ))
}

/// `TaggedText.mapM f tt` in `RunnerM`.
fn tagged_text_map_r<A: Value + Clone, B: Value>(
    s: &mut St,
    child: &Child,
    tt: &TaggedText<A>,
    f: &mut dyn FnMut(&mut St, &Child, &A) -> R<B>,
) -> R<TaggedText<B>> {
    Ok(match tt.view() {
        TaggedTextView::Text { a0 } => TaggedText::text(a0.clone()),
        TaggedTextView::Append { a0 } => {
            let mut xs = Vec::with_capacity(a0.len());
            for t in a0.iter() {
                xs.push(tagged_text_map_r(s, child, t, f)?);
            }
            TaggedText::append(LArray::from_vec(xs))
        }
        TaggedTextView::Tag { a0, a1 } => {
            let t = f(s, child, a0)?;
            let a = tagged_text_map_r(s, child, a1, f)?;
            TaggedText::tag(t, a)
        }
        _ => unreachable!(),
    })
}

/// `instFromJsonArray` at the element instance `inst`.
fn from_json_array(inst: Obj) -> FromJson<Obj> {
    Value::from_obj(
        crate::data::data::json_from_to::inst_from_json_array(Value::from_obj(inst)).into_obj(),
    )
}

/// `instToJsonArray` at the element instance `inst`.
fn to_json_array(inst: Obj) -> ToJson<Obj> {
    Value::from_obj(
        crate::data::data::json_from_to::inst_to_json_array(Value::from_obj(inst)).into_obj(),
    )
}

/// `FromJson (TaggedText α)` at the element instance `inst`.
fn from_json_tagged_text(inst: Obj) -> Obj {
    crate::server::widget::tagged_text::derived::lean_widget_inst_from_json_tagged_text::<Obj>(
        Value::from_obj(inst),
    )
    .into_obj()
}

/// `ToJson (TaggedText α)` at the element instance `inst`.
fn to_json_tagged_text(inst: Obj) -> Obj {
    crate::server::widget::tagged_text::derived::lean_widget_inst_to_json_tagged_text::<Obj>(
        Value::from_obj(inst),
    )
    .into_obj()
}

static LAZY_TRACE_CHILDREN: lean_obj::LeanLazy<Name> = lean_obj::LeanLazy::new(|| {
    support::name(&["Lean", "Widget", "lazyTraceChildrenToInteractive"])
});

/// An instance object at the erased type the runner's generic requests take.
fn erased<T: Value, U: Value>(inst: &T) -> U {
    Value::from_obj(inst.clone().into_obj())
}

fn user_error(s: String) -> IoError {
    IoError::user_error(LString::new(&s))
}

fn text_document(s: &St) -> lean_types::lean::data::lsp::basic::TextDocumentIdentifier {
    use lean_types::lean::data::lsp::basic::{TextDocumentIdentifier, TextDocumentIdentifierApi};
    TextDocumentIdentifier::mk(s.uri().clone())
}

fn text_document_position(
    s: &St,
) -> lean_types::lean::data::lsp::basic::TextDocumentPositionParams {
    use lean_types::lean::data::lsp::basic::{
        TextDocumentPositionParams, TextDocumentPositionParamsApi,
    };
    TextDocumentPositionParams::mk(text_document(s), s.pos().clone())
}

/// `processEdit`: `delete`, `insert` or `change` at the directive's position.
fn process_edit_(s: &mut St, child: &Child) -> R<()> {
    use lean_types::lean::data::lsp::basic::{
        VersionedTextDocumentIdentifier, VersionedTextDocumentIdentifierApi,
    };
    use lean_types::lean::data::lsp::basic_aux::{Position, PositionApi, Range, RangeApi};
    use lean_types::lean::data::lsp::text_sync::{
        DidChangeTextDocumentParams, DidChangeTextDocumentParamsApi,
        TextDocumentContentChangeEvent, TextDocumentContentChangeEventApi,
    };
    if !s.synced() {
        return Err(user_error(format!(
            "cannot use '{}' without syncing first",
            s.method().as_str()
        )));
    }
    let params_s = s.params().as_str().to_string();
    let (delete, insert) = match s.method().as_str() {
        "delete" => (params_s.clone(), "\"\"".to_string()),
        "insert" => ("\"\"".to_string(), params_s.clone()),
        "change" => {
            let parts: Vec<&str> = params_s.split(' ').collect();
            let [d, i] = parts.as_slice() else {
                return Err(user_error(format!(
                    "expected two arguments in {}",
                    params_s
                )));
            };
            (d.to_string(), i.to_string())
        }
        _ => unreachable!(),
    };
    let Some(delete) =
        slean_init::core_data::init::meta::defs::decode_str_lit(LString::new(&delete))
            .get()
            .cloned()
    else {
        return Err(user_error(format!("failed to parse {}", delete)));
    };
    let Some(insert) =
        slean_init::core_data::init::meta::defs::decode_str_lit(LString::new(&insert))
            .get()
            .cloned()
    else {
        return Err(user_error(format!("failed to parse {}", insert)));
    };
    let pos = s.pos().clone();
    let end = Position::mk(
        pos.line().clone(),
        pos.character()
            .add(&Nat::small(delete.as_str().chars().count())),
    );
    let change = TextDocumentContentChangeEvent::range_change(Range::mk(pos, end), insert);
    let params = DidChangeTextDocumentParams::mk(
        VersionedTextDocumentIdentifier::mk(s.uri().clone(), LOption::some(s.version_no().clone())),
        LArray::from_vec(vec![change]),
    );
    let params = to_json_inst(
        &crate::lean_globals::lean::data::lsp::text_sync::INST_TO_JSON_DID_CHANGE_TEXT_DOCUMENT_PARAMS
            .get()
            .clone(),
        &params,
    );
    write_notification(child, "textDocument/didChange", params)?;
    advance_version_no_(s);
    set_desynced_(s);
    Ok(())
}

/// `Ipc.writeNotification ⟨method, params⟩` with a `Json` parameter.
fn write_notification(child: &Child, method: &str, params: Json) -> R<()> {
    let inst = crate::lean_globals::lean::data::json::from_to_json::basic::INST_TO_JSON_JSON
        .get()
        .clone();
    crate::data::data::lsp_ipc::write_notification(
        ::lean_obj::Value::from_obj(::lean_obj::Value::into_obj(inst)),
        Notification::mk(
            LString::new(method),
            ::lean_obj::Value::from_obj(::lean_obj::Value::into_obj(params)),
        ),
        child,
    )?;
    Ok(())
}

/// `processCollectDiagnostics`.
fn process_collect_diagnostics_(s: &mut St, child: &Child) -> R<()> {
    use lean_types::lean::data::json_rpc::NotificationApi;
    let r = crate::data::data::lsp_ipc::collect_diagnostics(
        request_id(s.request_no()),
        s.uri().clone(),
        s.version_no().sub(&Nat::small(1)),
        child,
    )?;
    if let Some(diags) = r.get() {
        let j = to_json_inst(
            &crate::lean_globals::lean::data::lsp::diagnostics::INST_TO_JSON_PUBLISH_DIAGNOSTICS_PARAMS
                .get()
                .clone(),
            diags.param(),
        );
        print_output_ln(j)?;
    }
    advance_request_no_(s);
    set_synced_(s);
    Ok(())
}

/// `processWaitForILeans`.
fn process_wait_for_i_leans_(s: &mut St, child: &Child) -> R<()> {
    crate::data::data::lsp_ipc::wait_for_i_leans(
        request_id(s.request_no()),
        s.uri().clone(),
        s.version_no().sub(&Nat::small(1)),
        child,
    )?;
    advance_request_no_(s);
    Ok(())
}

/// `processSync`.
fn process_sync_(s: &mut St, child: &Child) -> R<()> {
    crate::data::data::lsp_ipc::collect_diagnostics(
        request_id(s.request_no()),
        s.uri().clone(),
        s.version_no().sub(&Nat::small(1)),
        child,
    )?;
    advance_request_no_(s);
    set_synced_(s);
    Ok(())
}

/// `waitForMessage msg`: reads messages until a diagnostic with message `msg` is published.
#[lean_obj::lean_export("Lean.Server.Test.Runner.waitForMessage", io, boxed)]
pub fn wait_for_message(msg: LString, child: &Child) -> R<()> {
    use lean_types::lean::data::json_rpc::MessageView;
    use lean_types::lean::data::lsp::diagnostics::{
        PublishDiagnosticsParams, PublishDiagnosticsParamsApi,
    };
    use lean_types::lean::data::lsp::extra::{LeanFileProgressParams, LeanFileProgressParamsApi};
    loop {
        let m = crate::data::data::lsp_ipc::read_message(child)?;
        let MessageView::Notification { method, params_q } = m.view() else {
            continue;
        };
        match (method.as_str(), params_q.get()) {
            ("textDocument/publishDiagnostics", Some(param)) => {
                let j = to_json_inst(
                    &crate::lean_globals::lean::data::json::from_to_json::basic::INST_TO_JSON_STRUCTURED
                        .get()
                        .clone(),
                    param,
                );
                let r: lean_types::init::prelude::Except<LString, PublishDiagnosticsParams> = Value::from_obj(
                    Closure::from_obj(crate::lean_globals::lean::data::lsp::diagnostics::INST_FROM_JSON_PUBLISH_DIAGNOSTICS_PARAMS.get().clone().into_obj())
                        .apply1(j.into_obj()),
                );
                match r.view() {
                    lean_types::init::prelude::ExceptView::Ok { a0 } => {
                        if a0
                            .diagnostics()
                            .iter()
                            .any(|d| d.message().as_str() == msg.as_str())
                        {
                            return Ok(());
                        }
                    }
                    lean_types::init::prelude::ExceptView::Error { a0 } => {
                        return Err(user_error(format!(
                            "Cannot decode publishDiagnostics parameters\n{}",
                            a0.as_str()
                        )));
                    }
                    _ => unreachable!(),
                }
            }
            ("$/lean/fileProgress", Some(param)) => {
                let j = to_json_inst(
                    &crate::lean_globals::lean::data::json::from_to_json::basic::INST_TO_JSON_STRUCTURED
                        .get()
                        .clone(),
                    param,
                );
                let r: lean_types::init::prelude::Except<LString, LeanFileProgressParams> = Value::from_obj(
                    Closure::from_obj(crate::lean_globals::lean::data::lsp::extra::INST_FROM_JSON_LEAN_FILE_PROGRESS_PARAMS.get().clone().into_obj())
                        .apply1(j.into_obj()),
                );
                if let lean_types::init::prelude::ExceptView::Ok { a0: p } = r.view() {
                    use lean_types::lean::data::lsp::extra::{
                        LeanFileProgressKind, LeanFileProgressProcessingInfoApi,
                    };
                    if p.processing()
                        .iter()
                        .any(|i| matches!(i.kind(), LeanFileProgressKind::FatalError))
                    {
                        let repr =
                            slean_init::core_data::init::data::repr::string_quote(msg.clone());
                        return Err(user_error(format!(
                            "waitForMessage: server reported fatalError before message {} was emitted",
                            repr.as_str()
                        )));
                    }
                }
            }
            _ => {}
        }
    }
}

/// `processWaitFor`.
fn process_wait_for_(s: &mut St, child: &Child) -> R<()> {
    wait_for_message(s.params().clone(), child)?;
    set_synced_(s);
    Ok(())
}

/// `processCodeAction`: the code actions at the position, and the resolution of each.
fn process_code_action_(s: &mut St, child: &Child) -> R<()> {
    use lean_types::lean::data::lsp::basic::{
        PartialResultParams, PartialResultParamsApi, WorkDoneProgressParams,
        WorkDoneProgressParamsApi,
    };
    use lean_types::lean::data::lsp::basic_aux::{Range, RangeApi};
    use lean_types::lean::data::lsp::code_actions::{
        CodeAction, CodeActionApi, CodeActionContext, CodeActionContextApi, CodeActionParams,
        CodeActionParamsApi,
    };
    let params = CodeActionParams::mk(
        WorkDoneProgressParams::mk(LOption::none()),
        PartialResultParams::mk(LOption::none()),
        text_document(s),
        Range::mk(s.pos().clone(), s.pos().clone()),
        CodeActionContext::mk(LArray::new(), LOption::none(), LOption::none()),
    );
    let r = request_with_logged_response_(
        s,
        child,
        &LString::new("textDocument/codeAction"),
        &erased(
            crate::lean_globals::lean::data::lsp::code_actions::INST_TO_JSON_CODE_ACTION_PARAMS
                .get(),
        ),
        &params.into_obj(),
        &from_json_array(
            crate::lean_globals::lean::data::lsp::code_actions::INST_FROM_JSON_CODE_ACTION
                .get()
                .clone()
                .into_obj(),
        ),
        &to_json_array(
            crate::lean_globals::lean::data::lsp::code_actions::INST_TO_JSON_CODE_ACTION
                .get()
                .clone()
                .into_obj(),
        ),
        true,
    )?;
    let r: LArray<CodeAction> = Value::from_obj(r);
    for x in r.iter() {
        if x.data_q().get().is_none() {
            continue;
        }
        eprintln_str(&format!("Resolution of {}:", x.title().as_str()))?;
        log_response_(
            s,
            child,
            "codeAction/resolve",
            &erased(
                crate::lean_globals::lean::data::lsp::code_actions::INST_TO_JSON_CODE_ACTION.get(),
            ),
            &x.clone().into_obj(),
            &erased(
                crate::lean_globals::lean::data::json::from_to_json::basic::INST_FROM_JSON_JSON
                    .get(),
            ),
            &erased(
                crate::lean_globals::lean::data::json::from_to_json::basic::INST_TO_JSON_JSON.get(),
            ),
            false,
        )?;
    }
    Ok(())
}

/// `IO.eprintln s`.
fn eprintln_str(s: &str) -> R<()> {
    // `instToStringString` is the identity.
    let inst = Value::from_obj(Closure::from_fn(1, |a| a.into_iter().next().unwrap()).into_obj());
    slean_init::system::init::system::io::eprintln(inst, ::lean_obj::retype(LString::new(s)))?;
    Ok(())
}

/// `processInteractiveDiagnostics`: the interactive diagnostics up to the position, with
/// their traces expanded or their query matches highlighted when asked.
fn process_interactive_diagnostics_(s: &mut St, child: &Child) -> R<()> {
    use lean_types::lean::data::lsp::extra::{LineRange, LineRangeApi};
    use lean_types::lean::server::file_worker::widget_requests::{
        GetInteractiveDiagnosticsParams, GetInteractiveDiagnosticsParamsApi,
    };
    use lean_types::lean::server::test::runner::{
        HighlightMatchesParams, HighlightMatchesParamsApi,
    };
    let is_expand_traces = s.params().as_str() == "expandTraces";
    let highlight_q = s
        .params()
        .as_str()
        .strip_prefix("highlightMatches:")
        .map(|q| q.to_string());
    let params = GetInteractiveDiagnosticsParams::mk(LOption::some(LineRange::mk(
        Nat::small(0),
        s.pos().line().add(&Nat::small(1)),
    )));
    let to_json_params = crate::lean_globals::lean::server::file_worker::widget_requests::INST_TO_JSON_GET_INTERACTIVE_DIAGNOSTICS_PARAMS.get().clone();
    print_output_ln(to_json_inst(&to_json_params, &params))?;
    let diag_from = diagnostic_from_json();
    let r = rpc_request_(
        s,
        child,
        GET_INTERACTIVE_DIAGNOSTICS.get(),
        &erased(&to_json_params),
        &params.into_obj(),
        &from_json_array(diag_from.into_obj()),
    )?;
    let r: LArray<InteractiveDiagnostic> = normalize_interactive_diagnostics(Value::from_obj(r));
    if is_expand_traces {
        let mut out = Vec::with_capacity(r.len());
        for d in r.iter() {
            let m = tagged_text_map_r(s, child, d.message(), &mut |s, child, e| {
                expand_traces_(s, child, e)
            })?;
            out.push(d.clone().with_message(m));
        }
        let out: Vec<InteractiveDiagnostic> =
            out.iter().map(interactive_diagnostic_normalize_).collect();
        print_output_ln(to_json_with(
            to_json_array(diagnostic_to_json().into_obj()).into_obj(),
            LArray::from_vec(out).into_obj(),
        ))?;
    } else if let Some(q) = highlight_q {
        let hl_to =
            crate::lean_globals::lean::server::test::runner::INST_TO_JSON_HIGHLIGHT_MATCHES_PARAMS
                .get()
                .clone();
        let hme_from = from_json_tagged_text(
            crate::lean_globals::lean::server::test::runner::INST_FROM_JSON_HIGHLIGHTED_MSG_EMBED
                .get()
                .clone()
                .into_obj(),
        );
        let hme_to = to_json_tagged_text(
            crate::lean_globals::lean::server::test::runner::INST_TO_JSON_HIGHLIGHTED_MSG_EMBED
                .get()
                .clone()
                .into_obj(),
        );
        for d in r.iter() {
            let params = HighlightMatchesParams::mk(LString::new(&q), d.message().clone());
            let normalize = |m: Obj| -> Obj {
                let mut n = Norm {
                    fresh_ptr: 0,
                    known_ptrs: TreeMap::empty(),
                };
                let m: TaggedText<HighlightedMsgEmbed> = Value::from_obj(m);
                tagged_text_map_m(&mut n, &m, &mut |n, e| {
                    highlighted_msg_embed_normalize_(n, e)
                })
                .into_obj()
            };
            log_rpc_response_(
                s,
                child,
                HIGHLIGHT_MATCHES.get(),
                &erased(&hl_to),
                &params.into_obj(),
                &Value::from_obj(hme_from.clone()),
                &Value::from_obj(hme_to.clone()),
                true,
                &normalize,
            )?;
        }
    } else {
        let out: Vec<InteractiveDiagnostic> =
            r.iter().map(interactive_diagnostic_normalize_).collect();
        print_output_ln(to_json_with(
            to_json_array(diagnostic_to_json().into_obj()).into_obj(),
            LArray::from_vec(out).into_obj(),
        ))?;
    }
    Ok(())
}

/// `FromJson Client.InteractiveDiagnostic` (`DiagnosticWith (TaggedText MsgEmbed)`).
fn diagnostic_from_json() -> FromJson<Obj> {
    let tt = from_json_tagged_text(
        crate::lean_globals::lean::server::test::runner::INST_FROM_JSON_MSG_EMBED
            .get()
            .clone()
            .into_obj(),
    );
    Value::from_obj(
        crate::derived::lean_lsp_inst_from_json_diagnostic_with::<Obj>(Value::from_obj(tt))
            .into_obj(),
    )
}

/// `ToJson Client.InteractiveDiagnostic`.
fn diagnostic_to_json() -> ToJson<Obj> {
    let tt = to_json_tagged_text(
        crate::lean_globals::lean::server::test::runner::INST_TO_JSON_MSG_EMBED
            .get()
            .clone()
            .into_obj(),
    );
    Value::from_obj(
        crate::derived::lean_lsp_inst_to_json_diagnostic_with::<Obj>(Value::from_obj(tt))
            .into_obj(),
    )
}

static GET_INTERACTIVE_DIAGNOSTICS: lean_obj::LeanLazy<Name> =
    lean_obj::LeanLazy::new(|| support::name(&["Lean", "Widget", "getInteractiveDiagnostics"]));
static HIGHLIGHT_MATCHES: lean_obj::LeanLazy<Name> =
    lean_obj::LeanLazy::new(|| support::name(&["Lean", "Widget", "highlightMatches"]));
static GET_INTERACTIVE_GOALS: lean_obj::LeanLazy<Name> =
    lean_obj::LeanLazy::new(|| support::name(&["Lean", "Widget", "getInteractiveGoals"]));
static INFO_TO_INTERACTIVE: lean_obj::LeanLazy<Name> = lean_obj::LeanLazy::new(|| {
    support::name(&[
        "Lean",
        "Widget",
        "InteractiveDiagnostics",
        "infoToInteractive",
    ])
});
static GET_GO_TO_LOCATION: lean_obj::LeanLazy<Name> =
    lean_obj::LeanLazy::new(|| support::name(&["Lean", "Widget", "getGoToLocation"]));
static GET_INTERACTIVE_TERM_GOAL: lean_obj::LeanLazy<Name> =
    lean_obj::LeanLazy::new(|| support::name(&["Lean", "Widget", "getInteractiveTermGoal"]));
static GET_WIDGETS: lean_obj::LeanLazy<Name> =
    lean_obj::LeanLazy::new(|| support::name(&["Lean", "Widget", "getWidgets"]));
static GET_WIDGET_SOURCE: lean_obj::LeanLazy<Name> =
    lean_obj::LeanLazy::new(|| support::name(&["Lean", "Widget", "getWidgetSource"]));

/// `TaggedText.forM f tt` in `RunnerM` (`f` on each tag and its subtree, then the subtree).
fn tagged_text_for_m<A: Value + Clone>(
    s: &mut St,
    child: &Child,
    tt: &TaggedText<A>,
    f: &mut dyn FnMut(&mut St, &Child, &A, &TaggedText<A>) -> R<()>,
) -> R<()> {
    match tt.view() {
        TaggedTextView::Text { .. } => Ok(()),
        TaggedTextView::Append { a0 } => {
            for t in a0.iter() {
                tagged_text_for_m(s, child, t, f)?;
            }
            Ok(())
        }
        TaggedTextView::Tag { a0, a1 } => {
            f(s, child, a0, a1)?;
            tagged_text_for_m(s, child, a1, f)
        }
        _ => unreachable!(),
    }
}

/// `processGoals`: the interactive goals, then (when asked) the popups or go-to locations of
/// every subexpression of every hypothesis and goal type.
fn process_goals_(s: &mut St, child: &Child) -> R<()> {
    use lean_types::lean::data::lsp::extra::{PlainGoalParams, PlainGoalParamsApi};
    use lean_types::lean::server::test::runner::{GetGoToLocationParams, GetGoToLocationParamsApi};
    let with_popups = s.params().as_str() == "withPopups";
    let with_go_to_loc = s.params().as_str() == "withGoToLoc";
    let params = PlainGoalParams::mk(text_document_position(s));
    let normalize = |g: Obj| -> Obj {
        let mut n = Norm {
            fresh_ptr: 0,
            known_ptrs: TreeMap::empty(),
        };
        interactive_goals_normalize_(&mut n, &InteractiveGoals::from_obj(g)).into_obj()
    };
    let r = rpc_request_with_logged_response_(
        s,
        child,
        GET_INTERACTIVE_GOALS.get(),
        &erased(crate::lean_globals::lean::data::lsp::extra::INST_TO_JSON_PLAIN_GOAL_PARAMS.get()),
        &params.into_obj(),
        &erased(
            crate::lean_globals::lean::server::test::runner::INST_FROM_JSON_INTERACTIVE_GOALS.get(),
        ),
        &erased(
            crate::lean_globals::lean::server::test::runner::INST_TO_JSON_INTERACTIVE_GOALS.get(),
        ),
        true,
        &normalize,
    )?;
    let r = InteractiveGoals::from_obj(r);
    // `r.goals.flatMap fun goal => goal.hyps.map (…) |>.push ("goal", goal.type)`
    let mut terms: Vec<(String, TaggedText<SubexprInfo>)> = Vec::new();
    for goal in r.goals().iter() {
        let core = goal.to_interactive_goal_core();
        for h in core.hyps().iter() {
            let names: Vec<&str> = h.names().iter().map(|n| n.as_str()).collect();
            terms.push((names.join(" "), h.r#type().clone()));
        }
        terms.push(("goal".to_string(), core.r#type().clone()));
    }
    if with_popups {
        for (term_name, term) in &terms {
            eprintln_str(&format!("Popups for type of {}:", term_name))?;
            tagged_text_for_m(s, child, term, &mut |s, child, i, subtree| {
                let st = crate::server::widget::tagged_text::strip_tags(
                    ::lean_obj::Value::from_obj(::lean_obj::Value::into_obj(subtree.clone())),
                );
                eprintln_str(&format!("Popup for {}:", st.as_str()))?;
                let normalize =
                    |p: Obj| -> Obj { info_popup_normalize_(&InfoPopup::from_obj(p)).into_obj() };
                log_rpc_response_(
                    s,
                    child,
                    INFO_TO_INTERACTIVE.get(),
                    &erased(
                        crate::lean_globals::lean::server::test::runner::INST_TO_JSON_RPC_REF.get(),
                    ),
                    &Boxed::new(i.info()).into_obj(),
                    &erased(
                        crate::lean_globals::lean::server::test::runner::INST_FROM_JSON_INFO_POPUP
                            .get(),
                    ),
                    &erased(
                        crate::lean_globals::lean::server::test::runner::INST_TO_JSON_INFO_POPUP
                            .get(),
                    ),
                    true,
                    &normalize,
                )
            })?;
        }
    }
    if with_go_to_loc {
        for (term_name, term) in &terms {
            eprintln_str(&format!("GoToLoc responses for type of {}:", term_name))?;
            tagged_text_for_m(s, child, term, &mut |s, child, i, subtree| {
                let st = crate::server::widget::tagged_text::strip_tags(
                    ::lean_obj::Value::from_obj(::lean_obj::Value::into_obj(subtree.clone())),
                );
                eprintln_str(&format!("GoToLoc response for {}:", st.as_str()))?;
                let params = GetGoToLocationParams::mk(
                    lean_types::lean::server::go_to::GoToKind::Definition,
                    i.info(),
                );
                log_rpc_response_(
                    s,
                    child,
                    GET_GO_TO_LOCATION.get(),
                    &erased(crate::lean_globals::lean::server::test::runner::INST_TO_JSON_GET_GO_TO_LOCATION_PARAMS.get()),
                    &params.into_obj(),
                    &erased(
                        crate::lean_globals::lean::data::json::from_to_json::basic::INST_FROM_JSON_JSON
                            .get(),
                    ),
                    &erased(
                        crate::lean_globals::lean::data::json::from_to_json::basic::INST_TO_JSON_JSON.get(),
                    ),
                    true,
                    &|x| x,
                )
            })?;
        }
    }
    Ok(())
}

/// `processTermGoal`.
fn process_term_goal_(s: &mut St, child: &Child) -> R<()> {
    use lean_types::lean::data::lsp::extra::{PlainTermGoalParams, PlainTermGoalParamsApi};
    let params = PlainTermGoalParams::mk(text_document_position(s));
    let from: FromJson<Obj> = Value::from_obj(
        crate::data::data::json_from_to::inst_from_json_option(erased(
            crate::lean_globals::lean::server::test::runner::INST_FROM_JSON_INTERACTIVE_TERM_GOAL
                .get(),
        ))
        .into_obj(),
    );
    let to: ToJson<Obj> = Value::from_obj(
        crate::data::data::json_from_to::inst_to_json_option(erased(
            crate::lean_globals::lean::server::test::runner::INST_TO_JSON_INTERACTIVE_TERM_GOAL
                .get(),
        ))
        .into_obj(),
    );
    let normalize = |g: Obj| -> Obj {
        let g: LOption<InteractiveTermGoal> = Value::from_obj(g);
        match g.get() {
            None => g.into_obj(),
            Some(g) => {
                let mut n = Norm {
                    fresh_ptr: 0,
                    known_ptrs: TreeMap::empty(),
                };
                LOption::some(interactive_term_goal_normalize_(&mut n, g)).into_obj()
            }
        }
    };
    log_rpc_response_(
        s,
        child,
        GET_INTERACTIVE_TERM_GOAL.get(),
        &erased(
            crate::lean_globals::lean::data::lsp::extra::INST_TO_JSON_PLAIN_TERM_GOAL_PARAMS.get(),
        ),
        &params.into_obj(),
        &from,
        &to,
        true,
        &normalize,
    )
}

/// `processWidgets`: the panel widgets at the position, and each one's source.
fn process_widgets_(s: &mut St, child: &Child) -> R<()> {
    use lean_types::lean::widget::user_widget::{
        GetWidgetSourceParams, GetWidgetSourceParamsApi, GetWidgetsResponse, GetWidgetsResponseApi,
    };
    let pos = s.pos().clone();
    let r = rpc_request_(
        s,
        child,
        GET_WIDGETS.get(),
        &erased(crate::lean_globals::lean::data::lsp::basic_aux::INST_TO_JSON_POSITION.get()),
        &pos.into_obj(),
        &erased(
            crate::lean_globals::lean::server::test::runner::INST_FROM_JSON_GET_WIDGETS_RESPONSE
                .get(),
        ),
    )?;
    let r = GetWidgetsResponse::from_obj(r);
    print_output_ln(get_widgets_response_debug_json(r.clone()))?;
    for w in r.widgets().iter() {
        use lean_types::lean::widget::types::WidgetInstanceApi;
        use lean_types::lean::widget::user_widget::PanelWidgetInstanceApi;
        let params =
            GetWidgetSourceParams::mk(w.to_widget_instance().javascript_hash(), s.pos().clone());
        log_rpc_response_(
            s,
            child,
            GET_WIDGET_SOURCE.get(),
            &erased(
                crate::lean_globals::lean::widget::user_widget::INST_TO_JSON_GET_WIDGET_SOURCE_PARAMS.get(),
            ),
            &params.into_obj(),
            &erased(crate::lean_globals::lean::data::json::from_to_json::basic::INST_FROM_JSON_JSON.get()),
            &erased(crate::lean_globals::lean::data::json::from_to_json::basic::INST_TO_JSON_JSON.get()),
            true,
            &|x| x,
        )?;
    }
    Ok(())
}

/// `processCompletion`: the completions at the position, and the resolution of each.
fn process_completion_(s: &mut St, child: &Child) -> R<()> {
    use lean_types::lean::data::lsp::language_features::{
        CompletionItem, CompletionItemApi, CompletionList, CompletionListApi, CompletionParams,
        CompletionParamsApi,
    };
    let p = CompletionParams::mk(text_document_position(s));
    let r = request_with_logged_response_(
        s,
        child,
        &LString::new("textDocument/completion"),
        &erased(
            crate::lean_globals::lean::data::lsp::language_features::INST_TO_JSON_COMPLETION_PARAMS
                .get(),
        ),
        &p.into_obj(),
        &erased(
            crate::lean_globals::lean::data::lsp::language_features::INST_FROM_JSON_COMPLETION_LIST
                .get(),
        ),
        &erased(
            crate::lean_globals::lean::data::lsp::language_features::INST_TO_JSON_COMPLETION_LIST
                .get(),
        ),
        true,
    )?;
    let r = CompletionList::from_obj(r);
    for i in r.items().iter() {
        let i: CompletionItem = Value::from_obj(i.clone().into_obj());
        if i.data_q().get().is_none() {
            continue;
        }
        eprintln_str(&format!("Resolution of {}:", i.label().as_str()))?;
        log_response_(
            s,
            child,
            "completionItem/resolve",
            &erased(crate::lean_globals::lean::data::lsp::language_features::INST_TO_JSON_COMPLETION_ITEM.get()),
            &i.into_obj(),
            &erased(crate::lean_globals::lean::data::json::from_to_json::basic::INST_FROM_JSON_JSON.get()),
            &erased(crate::lean_globals::lean::data::json::from_to_json::basic::INST_TO_JSON_JSON.get()),
            false,
        )?;
    }
    Ok(())
}

/// `processIncomingCallHierarchy`.
fn process_incoming_call_hierarchy_(s: &mut St, child: &Child) -> R<()> {
    let r = crate::data::data::lsp_ipc::expand_incoming_call_hierarchy(
        s.request_no().clone(),
        s.uri().clone(),
        s.pos().clone(),
        child,
    )?;
    let to = to_json_array(
        crate::lean_globals::lean::data::lsp::ipc::INST_TO_JSON_CALL_HIERARCHY
            .get()
            .clone()
            .into_obj(),
    );
    print_output_ln(to_json_with(to.into_obj(), r.fst().clone().into_obj()))?;
    let n = r.snd().clone();
    modify(s, |s| s.with_request_no(n));
    Ok(())
}

/// `processOutgoingCallHierarchy`.
fn process_outgoing_call_hierarchy_(s: &mut St, child: &Child) -> R<()> {
    let r = crate::data::data::lsp_ipc::expand_outgoing_call_hierarchy(
        s.request_no().clone(),
        s.uri().clone(),
        s.pos().clone(),
        child,
    )?;
    let to = to_json_array(
        crate::lean_globals::lean::data::lsp::ipc::INST_TO_JSON_CALL_HIERARCHY
            .get()
            .clone()
            .into_obj(),
    );
    print_output_ln(to_json_with(to.into_obj(), r.fst().clone().into_obj()))?;
    let n = r.snd().clone();
    modify(s, |s| s.with_request_no(n));
    Ok(())
}

/// `processReferences`.
fn process_references_(s: &mut St, child: &Child) -> R<()> {
    use lean_types::lean::data::lsp::language_features::{ReferenceParams, ReferenceParamsApi};
    let p = ReferenceParams::mk(text_document_position(s), true);
    log_response_(
        s,
        child,
        "textDocument/references",
        &erased(
            crate::lean_globals::lean::data::lsp::language_features::INST_TO_JSON_REFERENCE_PARAMS
                .get(),
        ),
        &p.into_obj(),
        &erased(
            crate::lean_globals::lean::data::json::from_to_json::basic::INST_FROM_JSON_JSON.get(),
        ),
        &erased(
            crate::lean_globals::lean::data::json::from_to_json::basic::INST_TO_JSON_JSON.get(),
        ),
        true,
    )
}

/// `processSymbols`.
fn process_symbols_(s: &mut St, child: &Child) -> R<()> {
    use lean_types::lean::data::lsp::language_features::{
        WorkspaceSymbolParams, WorkspaceSymbolParamsApi,
    };
    let p = WorkspaceSymbolParams::mk(s.params().clone());
    log_response_(
        s,
        child,
        "workspace/symbol",
        &erased(
            crate::lean_globals::lean::data::lsp::language_features::INST_TO_JSON_WORKSPACE_SYMBOL_PARAMS
                .get(),
        ),
        &p.into_obj(),
        &erased(crate::lean_globals::lean::data::json::from_to_json::basic::INST_FROM_JSON_JSON.get()),
        &erased(crate::lean_globals::lean::data::json::from_to_json::basic::INST_TO_JSON_JSON.get()),
        true,
    )
}

/// `processModuleHierarchyImports`.
fn process_module_hierarchy_imports_(s: &mut St, child: &Child) -> R<()> {
    let r = crate::data::data::lsp_ipc::expand_module_hierarchy_imports(
        s.request_no().clone(),
        s.uri().clone(),
        child,
    )?;
    print_module_hierarchy(&r.fst().clone())?;
    let n = r.snd().clone();
    modify(s, |s| s.with_request_no(n));
    Ok(())
}

/// `processModuleHierarchyImportedBy`.
fn process_module_hierarchy_imported_by_(s: &mut St, child: &Child) -> R<()> {
    let r = crate::data::data::lsp_ipc::expand_module_hierarchy_imported_by(
        s.request_no().clone(),
        s.uri().clone(),
        child,
    )?;
    print_module_hierarchy(&r.fst().clone())?;
    let n = r.snd().clone();
    modify(s, |s| s.with_request_no(n));
    Ok(())
}

/// `printOutputLn (toJson moduleHierarchy?)`.
fn print_module_hierarchy(h: &LOption<lean_types::lean::data::lsp::ipc::ModuleHierarchy>) -> R<()> {
    let inst = crate::data::data::json_from_to::inst_to_json_option(erased(
        crate::lean_globals::lean::data::lsp::ipc::INST_TO_JSON_MODULE_HIERARCHY.get(),
    ));
    print_output_ln(to_json_with(inst.into_obj(), h.clone().into_obj()))?;
    Ok(())
}

/// `processInlayHints`: the inlay hints from the start of the file to the position.
fn process_inlay_hints_(s: &mut St, child: &Child) -> R<()> {
    use lean_types::lean::data::lsp::basic::{WorkDoneProgressParams, WorkDoneProgressParamsApi};
    use lean_types::lean::data::lsp::basic_aux::{Position, PositionApi, Range, RangeApi};
    use lean_types::lean::data::lsp::language_features::{InlayHintParams, InlayHintParamsApi};
    let p = InlayHintParams::mk(
        WorkDoneProgressParams::mk(LOption::none()),
        text_document(s),
        Range::mk(Position::mk(Nat::small(0), Nat::small(0)), s.pos().clone()),
    );
    log_response_(
        s,
        child,
        "textDocument/inlayHint",
        &erased(
            crate::lean_globals::lean::data::lsp::language_features::INST_TO_JSON_INLAY_HINT_PARAMS
                .get(),
        ),
        &p.into_obj(),
        &erased(
            crate::lean_globals::lean::data::json::from_to_json::basic::INST_FROM_JSON_JSON.get(),
        ),
        &erased(
            crate::lean_globals::lean::data::json::from_to_json::basic::INST_TO_JSON_JSON.get(),
        ),
        true,
    )
}

/// `processGenericRequest`: the directive's method with its JSON parameters, plus the
/// document and position.
fn process_generic_request_(s: &mut St, child: &Child) -> R<()> {
    use lean_types::init::prelude::ExceptView;
    let parsed = crate::data::data::json_parse::parse(s.params().clone());
    let ExceptView::Ok { a0: params } = parsed.view() else {
        return Err(user_error(format!(
            "failed to parse {}",
            s.params().as_str()
        )));
    };
    let td = to_json_inst(
        &crate::lean_globals::lean::data::lsp::basic::INST_TO_JSON_TEXT_DOCUMENT_IDENTIFIER
            .get()
            .clone(),
        &text_document(s),
    );
    let params =
        crate::data::data::json::set_obj_val_bang(params.clone(), LString::new("textDocument"), td);
    let pos = to_json_inst(
        &crate::lean_globals::lean::data::lsp::basic_aux::INST_TO_JSON_POSITION
            .get()
            .clone(),
        s.pos(),
    );
    let params = crate::data::data::json::set_obj_val_bang(params, LString::new("position"), pos);
    let method = s.method().as_str().to_string();
    log_response_(
        s,
        child,
        &method,
        &erased(
            crate::lean_globals::lean::data::json::from_to_json::basic::INST_TO_JSON_JSON.get(),
        ),
        &params.into_obj(),
        &erased(
            crate::lean_globals::lean::data::json::from_to_json::basic::INST_FROM_JSON_JSON.get(),
        ),
        &erased(
            crate::lean_globals::lean::data::json::from_to_json::basic::INST_TO_JSON_JSON.get(),
        ),
        true,
    )
}

/// `String.Slice.trimAscii`: without leading and trailing ASCII whitespace.
fn trim_ascii(s: &str) -> &str {
    s.trim_matches(|c: char| c == ' ' || c == '\t' || c == '\r' || c == '\n')
}

/// `processDirective ws directive lineNo column`: records the directive's method, parameters
/// and position, then runs it.
fn process_directive_(
    s: &mut St,
    child: &Child,
    directive: &str,
    line_no: Nat,
    column: Nat,
) -> R<()> {
    use lean_types::lean::data::lsp::basic_aux::{Position, PositionApi};
    // `directive.drop 1`
    let mut chars = directive.chars();
    chars.next();
    let d = chars.as_str();
    let colon = d.find(':');
    let method = trim_ascii(&d[..colon.unwrap_or(d.len())]).to_string();
    let pos = Position::mk(line_no, column);
    let params = match colon {
        Some(c) => trim_ascii(&d[c + 1..]).to_string(),
        None => "{}".to_string(),
    };
    let (m2, p2) = (LString::new(&method), LString::new(&params));
    modify(s, |s| s.with_pos(pos).with_method(m2).with_params(p2));
    match method.as_str() {
        "delete" | "insert" | "change" => process_edit_(s, child),
        "collectDiagnostics" => process_collect_diagnostics_(s, child),
        "waitForILeans" => process_wait_for_i_leans_(s, child),
        "sync" => process_sync_(s, child),
        "waitFor" => process_wait_for_(s, child),
        "codeAction" => process_code_action_(s, child),
        "interactiveDiagnostics" => process_interactive_diagnostics_(s, child),
        "goals" => process_goals_(s, child),
        "termGoal" => process_term_goal_(s, child),
        "widgets" => process_widgets_(s, child),
        "completion" => process_completion_(s, child),
        "incomingCallHierarchy" => process_incoming_call_hierarchy_(s, child),
        "outgoingCallHierarchy" => process_outgoing_call_hierarchy_(s, child),
        "references" => process_references_(s, child),
        "symbols" => process_symbols_(s, child),
        "moduleHierarchyImports" => process_module_hierarchy_imports_(s, child),
        "moduleHierarchyImportedBy" => process_module_hierarchy_imported_by_(s, child),
        "inlayHints" => process_inlay_hints_(s, child),
        _ => process_generic_request_(s, child),
    }
}

/// `processLine line`: runs the line's `--` directive, if it has one.
fn process_line_(s: &mut St, child: &Child, line: &str) -> R<()> {
    let parts: Vec<&str> = line.split("--").collect();
    let [ws, directive] = parts.as_slice() else {
        skip_line_without_directive_(s);
        return Ok(());
    };
    // `directive.front` (`'A'` for an empty string).
    let front = directive.chars().next().unwrap_or('A');
    let line_no = match front {
        'v' => s.line_no().add(&Nat::small(1)),
        '^' | '⬑' => s.last_actual_line_no().clone(),
        _ => {
            skip_line_without_directive_(s);
            return Ok(());
        }
    };
    let column = if front == '⬑' {
        ws.len()
    } else {
        ws.len() + 2
    };
    process_directive_(s, child, directive, line_no, Nat::small(column))?;
    skip_line_with_directive_(s);
    Ok(())
}

/// `main args`: runs the server (`lean --server`, or `lake serve` with `-p`) on the file and
/// processes each of its `-- RESET`-separated parts.
#[lean_obj::lean_export("Lean.Server.Test.Runner.main", io, boxed)]
pub fn main(args: lean_types::List<LString>) -> R<()> {
    let args: Vec<LString> = args.iter().cloned().collect();
    let is_project = args.first().is_some_and(|a| a.as_str() == "-p");
    let (ipc_cmd, ipc_args): (&str, Vec<&str>) = if is_project {
        (
            "lake",
            vec![
                "serve",
                "--",
                "-DstderrAsMessages=false",
                "-Dexperimental.module=true",
            ],
        )
    } else {
        (
            "lean",
            vec![
                "--server",
                "-DstderrAsMessages=false",
                "-Dexperimental.module=true",
            ],
        )
    };
    let path = if args.len() == 1 {
        array_get_bang(&args, 0)
    } else {
        array_get_bang(&args, 1)
    };
    let uri = LString::new(&format!("file:///{}", path.as_str()));
    let ipc_args = LArray::from_vec(ipc_args.into_iter().map(LString::new).collect());
    let (path2, uri2) = (Shared::new(path), Shared::new(uri));
    let body = Closure::from_fn(2, move |args| {
        let child = Child::from_obj(args.into_iter().next().unwrap());
        est_out(
            run_main(&child, path2.get(), uri2.get())
                .map(|()| Obj::boxed(0))
                .map_err(Value::into_obj),
        )
    });
    let _: Obj =
        crate::data::data::lsp_ipc::run_with(LString::new(ipc_cmd), ipc_args, body.into_obj())?;
    Ok(())
}

/// `args[i]!` (Lean's out-of-bounds message, then `default`).
fn array_get_bang(args: &[LString], i: usize) -> LString {
    match args.get(i) {
        Some(a) => a.clone(),
        None => {
            // `lean_array_get_panic`: `panicCore` with the runtime's message.
            let inst: lean_types::init::prelude::Inhabited<LString> =
                Value::from_obj(LString::new("").into_obj());
            lean_types::externs::init::prelude::panic_core(
                &inst,
                LString::new("Error: index out of bounds"),
            )
        }
    }
}

/// The `Ipc.runWith` body of `main`.
fn run_main(child: &Child, path: &LString, uri: &LString) -> R<()> {
    use lean_types::lean::data::lsp::basic::{
        TextDocumentIdentifier, TextDocumentIdentifierApi, TextDocumentItem, TextDocumentItemApi,
    };
    use lean_types::lean::data::lsp::basic_aux::{Position, PositionApi};
    use lean_types::lean::data::lsp::text_sync::{
        DidCloseTextDocumentParams, DidCloseTextDocumentParamsApi, DidOpenTextDocumentParams,
        DidOpenTextDocumentParamsApi,
    };
    let init_params = initialize_params();
    let req = Request::<Obj>::mk(
        request_id(&Nat::small(0)),
        LString::new("initialize"),
        init_params.into_obj(),
    );
    crate::data::data::lsp_ipc::write_request(
        erased(
            crate::lean_globals::lean::data::lsp::init_shutdown::INST_TO_JSON_INITIALIZE_PARAMS
                .get(),
        ),
        req,
        child,
    )?;
    let _: Response<Obj> = crate::data::data::lsp_ipc::read_response_as(
        request_id(&Nat::small(0)),
        erased(
            crate::lean_globals::lean::data::lsp::init_shutdown::INST_FROM_JSON_INITIALIZE_RESULT
                .get(),
        ),
        child,
    )?;
    // `InitializedParams.mk` (a structure without fields).
    crate::data::data::lsp_ipc::write_notification(
        erased::<_, ToJson<Obj>>(
            crate::lean_globals::lean::data::lsp::init_shutdown::INST_TO_JSON_INITIALIZED_PARAMS
                .get(),
        ),
        Notification::mk(LString::new("initialized"), Obj::boxed(0)),
        child,
    )?;
    let text =
        slean_init::system::init::system::io::read_file(&Value::from_obj(path.clone().into_obj()))?;
    let mut s = St::mk(
        uri.clone(),
        true,
        LOption::none(),
        Nat::small(0),
        Nat::small(0),
        Position::mk(Nat::small(0), Nat::small(0)),
        LString::new(""),
        LString::new(""),
        Nat::small(2),
        Nat::small(1),
    );
    let s = &mut s;
    for part in text.as_str().split("-- RESET") {
        let open = DidOpenTextDocumentParams::mk(TextDocumentItem::mk(
            uri.clone(),
            LString::new("lean"),
            Nat::small(1),
            LString::new(part),
        ));
        crate::data::data::lsp_ipc::write_notification(
            erased::<_, ToJson<Obj>>(crate::lean_globals::lean::data::lsp::text_sync::INST_TO_JSON_DID_OPEN_TEXT_DOCUMENT_PARAMS.get()),
            Notification::mk(LString::new("textDocument/didOpen"), open.into_obj()),
            child,
        )?;
        reset_(s);
        for line in part.split('\n') {
            process_line_(s, child, line)?;
        }
        crate::data::data::lsp_ipc::collect_diagnostics(
            request_id(s.request_no()),
            uri.clone(),
            s.version_no().sub(&Nat::small(1)),
            child,
        )?;
        advance_request_no_(s);
        let close = DidCloseTextDocumentParams::mk(TextDocumentIdentifier::mk(uri.clone()));
        crate::data::data::lsp_ipc::write_notification(
            erased::<_, ToJson<Obj>>(crate::lean_globals::lean::data::lsp::text_sync::INST_TO_JSON_DID_CLOSE_TEXT_DOCUMENT_PARAMS.get()),
            Notification::mk(LString::new("textDocument/didClose"), close.into_obj()),
            child,
        )?;
    }
    crate::data::data::lsp_ipc::shutdown(s.request_no().clone(), child)?;
    crate::data::data::lsp_ipc::wait_for_exit(child)?;
    Ok(())
}

/// The runner's `initialize` parameters: widgets on, insert-replace completions, incremental
/// and silent diagnostics, RPC wire format v1.
fn initialize_params() -> lean_types::lean::data::lsp::init_shutdown::InitializeParams {
    use lean_types::lean::data::lsp::capabilities::{
        ClientCapabilities, ClientCapabilitiesApi, CompletionClientCapabilities,
        CompletionClientCapabilitiesApi, CompletionItemCapabilities, CompletionItemCapabilitiesApi,
        LeanClientCapabilities, LeanClientCapabilitiesApi, TextDocumentClientCapabilities,
        TextDocumentClientCapabilitiesApi,
    };
    use lean_types::lean::data::lsp::init_shutdown::{
        InitializationOptions, InitializationOptionsApi, InitializeParams, InitializeParamsApi,
        Trace,
    };
    let opts = InitializationOptions::mk(LOption::some(Boxed::new(true)), LOption::none());
    let completion = CompletionClientCapabilities::mk(LOption::some(
        CompletionItemCapabilities::mk(LOption::some(Boxed::new(true))),
    ));
    let text_document = TextDocumentClientCapabilities::mk(
        LOption::some(completion),
        LOption::none(),
        LOption::none(),
    );
    let lean = LeanClientCapabilities::mk(
        LOption::some(Boxed::new(true)),
        LOption::some(Boxed::new(true)),
        LOption::some(Boxed::new(
            lean_types::lean::server::rpc::basic::RpcWireFormat::V1,
        )),
    );
    let caps = ClientCapabilities::mk(
        LOption::some(text_document),
        LOption::none(),
        LOption::none(),
        LOption::some(lean),
    );
    InitializeParams::mk(
        LOption::none(),
        LOption::none(),
        LOption::none(),
        LOption::some(opts),
        caps,
        Trace::Off,
        LOption::none(),
    )
}

// ---------------------------------------------------------------------------------------------
// The compiled entries of the `RunnerM` functions (`RunnerState → Child → IO (α × RunnerState)`).

macro_rules! runner_entry {
    ($($(#[$name_lean:meta])* $name:ident => $body:ident;)*) => {
        $(
            #[doc = concat!("The compiled entry of `", stringify!($body), "`.")]
            $(#[$name_lean])* pub fn $name(s: St, child: &Child) -> R<Prod<Obj, St>> {
                run_entry(s, child, |s, child| $body(s, child).map(|()| Obj::boxed(0)))
            }
        )*
    };
}

fn st_only(f: fn(&mut St)) -> impl Fn(&mut St, &Child) -> R<()> {
    move |s, _| {
        f(s);
        Ok(())
    }
}

fn advance_request_no_r(s: &mut St, c: &Child) -> R<()> {
    st_only(advance_request_no_)(s, c)
}
fn advance_version_no_r(s: &mut St, c: &Child) -> R<()> {
    st_only(advance_version_no_)(s, c)
}
fn set_synced_r(s: &mut St, c: &Child) -> R<()> {
    st_only(set_synced_)(s, c)
}
fn set_desynced_r(s: &mut St, c: &Child) -> R<()> {
    st_only(set_desynced_)(s, c)
}
fn reset_r(s: &mut St, c: &Child) -> R<()> {
    st_only(reset_)(s, c)
}
fn skip_line_with_directive_r(s: &mut St, c: &Child) -> R<()> {
    st_only(skip_line_with_directive_)(s, c)
}
fn skip_line_without_directive_r(s: &mut St, c: &Child) -> R<()> {
    st_only(skip_line_without_directive_)(s, c)
}

runner_entry! {
    #[lean_obj::lean_export("Lean.Server.Test.Runner.advanceRequestNo", io, boxed, red_arg(x0, void), red_arg_boxed)] advance_request_no => advance_request_no_r;
    #[lean_obj::lean_export("Lean.Server.Test.Runner.advanceVersionNo", io, boxed, red_arg(x0, void), red_arg_boxed)] advance_version_no => advance_version_no_r;
    #[lean_obj::lean_export("Lean.Server.Test.Runner.setSynced", io, boxed, red_arg(x0, void), red_arg_boxed)] set_synced => set_synced_r;
    #[lean_obj::lean_export("Lean.Server.Test.Runner.setDesynced", io, boxed, red_arg(x0, void), red_arg_boxed)] set_desynced => set_desynced_r;
    #[lean_obj::lean_export("Lean.Server.Test.Runner.reset", io, boxed, red_arg(x0, void), red_arg_boxed)] reset => reset_r;
    #[lean_obj::lean_export("Lean.Server.Test.Runner.skipLineWithDirective", io, boxed, red_arg(x0, void), red_arg_boxed)] skip_line_with_directive => skip_line_with_directive_r;
    #[lean_obj::lean_export("Lean.Server.Test.Runner.skipLineWithoutDirective", io, boxed, red_arg(x0, void), red_arg_boxed)] skip_line_without_directive => skip_line_without_directive_r;
    #[lean_obj::lean_export("Lean.Server.Test.Runner.processEdit", io, boxed)] process_edit => process_edit_;
    #[lean_obj::lean_export("Lean.Server.Test.Runner.processCollectDiagnostics", io, boxed)] process_collect_diagnostics => process_collect_diagnostics_;
    #[lean_obj::lean_export("Lean.Server.Test.Runner.processWaitForILeans", io, boxed)] process_wait_for_i_leans => process_wait_for_i_leans_;
    #[lean_obj::lean_export("Lean.Server.Test.Runner.processSync", io, boxed)] process_sync => process_sync_;
    #[lean_obj::lean_export("Lean.Server.Test.Runner.processWaitFor", io, boxed)] process_wait_for => process_wait_for_;
    #[lean_obj::lean_export("Lean.Server.Test.Runner.processCodeAction", io, boxed)] process_code_action => process_code_action_;
    #[lean_obj::lean_export("Lean.Server.Test.Runner.processInteractiveDiagnostics", io, boxed)] process_interactive_diagnostics => process_interactive_diagnostics_;
    #[lean_obj::lean_export("Lean.Server.Test.Runner.processGoals", io, boxed)] process_goals => process_goals_;
    #[lean_obj::lean_export("Lean.Server.Test.Runner.processTermGoal", io, boxed)] process_term_goal => process_term_goal_;
    #[lean_obj::lean_export("Lean.Server.Test.Runner.processWidgets", io, boxed)] process_widgets => process_widgets_;
    #[lean_obj::lean_export("Lean.Server.Test.Runner.processCompletion", io, boxed)] process_completion => process_completion_;
    #[lean_obj::lean_export("Lean.Server.Test.Runner.processIncomingCallHierarchy", io, boxed)] process_incoming_call_hierarchy => process_incoming_call_hierarchy_;
    #[lean_obj::lean_export("Lean.Server.Test.Runner.processOutgoingCallHierarchy", io, boxed)] process_outgoing_call_hierarchy => process_outgoing_call_hierarchy_;
    #[lean_obj::lean_export("Lean.Server.Test.Runner.processReferences", io, boxed)] process_references => process_references_;
    #[lean_obj::lean_export("Lean.Server.Test.Runner.processSymbols", io, boxed)] process_symbols => process_symbols_;
    #[lean_obj::lean_export("Lean.Server.Test.Runner.processModuleHierarchyImports", io, boxed)] process_module_hierarchy_imports => process_module_hierarchy_imports_;
    #[lean_obj::lean_export("Lean.Server.Test.Runner.processModuleHierarchyImportedBy", io, boxed)] process_module_hierarchy_imported_by => process_module_hierarchy_imported_by_;
    #[lean_obj::lean_export("Lean.Server.Test.Runner.processInlayHints", io, boxed)] process_inlay_hints => process_inlay_hints_;
    #[lean_obj::lean_export("Lean.Server.Test.Runner.processGenericRequest", io, boxed)] process_generic_request => process_generic_request_;
}

/// `RunnerM.run act init`: `discard <| StateT.run act init`.
#[lean_obj::lean_export("Lean.Server.Test.Runner.RunnerM.run", erased = [0], io, boxed, red_arg(x1, x2, x3 borrowed, void), red_arg_boxed, types(ret = "()"))]
pub fn runner_m_run(act: Obj, init: St, child: &Child) -> R<Obj> {
    support::run_io(&act, vec![init.into_obj(), child.clone().into_obj()])
        .map_err(IoError::from_obj)?;
    Ok(Obj::boxed(0))
}

/// `request method p β`.
#[lean_obj::lean_export("Lean.Server.Test.Runner.request", erased = [0, 4], io, boxed, red_arg(x1, x2, x3, x5, x6, x7 borrowed, void), red_arg_boxed)]
pub fn request(
    method: LString,
    to_json: ToJson<Obj>,
    p: Obj,
    from_json: FromJson<Obj>,
    s: St,
    child: &Child,
) -> R<Prod<Obj, St>> {
    run_entry(s, child, |s, child| {
        request_(s, child, &method, &to_json, &p, &from_json)
    })
}

/// `requestWithLoggedResponse method p β logParam`.
#[allow(clippy::too_many_arguments)]
#[lean_obj::lean_export("Lean.Server.Test.Runner.requestWithLoggedResponse", erased = [0, 4], io, boxed, red_arg(x1, x2, x3, x5, x6, x7, x8, x9 borrowed, void), red_arg_boxed)]
pub fn request_with_logged_response(
    method: LString,
    to_json: ToJson<Obj>,
    p: Obj,
    from_json: FromJson<Obj>,
    to_json_b: ToJson<Obj>,
    log_param: bool,
    s: St,
    child: &Child,
) -> R<Prod<Obj, St>> {
    run_entry(s, child, |s, child| {
        request_with_logged_response_(
            s, child, &method, &to_json, &p, &from_json, &to_json_b, log_param,
        )
    })
}

/// `logResponse method p β logParam`.
#[allow(clippy::too_many_arguments)]
#[lean_obj::lean_export("Lean.Server.Test.Runner.logResponse", erased = [0, 4], io, boxed, red_arg(x1, x2, x3, x5, x6, x7, x8, x9 borrowed, void), red_arg_boxed)]
pub fn log_response(
    method: LString,
    to_json: ToJson<Obj>,
    p: Obj,
    from_json: FromJson<Obj>,
    to_json_b: ToJson<Obj>,
    log_param: bool,
    s: St,
    child: &Child,
) -> R<Prod<Obj, St>> {
    run_entry(s, child, |s, child| {
        log_response_(
            s,
            child,
            method.as_str(),
            &to_json,
            &p,
            &from_json,
            &to_json_b,
            log_param,
        )
        .map(|()| Obj::boxed(0))
    })
}

/// `rpcRequest method p β`.
#[lean_obj::lean_export("Lean.Server.Test.Runner.rpcRequest", erased = [0, 4], io, boxed, red_arg(x1, x2, x3, x5, x6, x7 borrowed, void), red_arg_boxed)]
pub fn rpc_request(
    method: Name,
    to_json: ToJson<Obj>,
    p: Obj,
    from_json: FromJson<Obj>,
    s: St,
    child: &Child,
) -> R<Prod<Obj, St>> {
    run_entry(s, child, |s, child| {
        rpc_request_(s, child, &method, &to_json, &p, &from_json)
    })
}

/// `normalize r |>.run {}` with a compiled `β → NormalizeM β` closure.
fn run_normalize_closure(normalize: &Obj) -> impl Fn(Obj) -> Obj + '_ {
    move |r| {
        let empty = Norm {
            fresh_ptr: 0,
            known_ptrs: TreeMap::empty(),
        }
        .to_lean();
        let out = Closure::from_obj(normalize.clone()).apply(vec![r, empty.into_obj()]);
        Prod::<Obj, Obj>::from_obj(out).fst().clone()
    }
}

/// `rpcRequestWithLoggedResponse method p β logParam normalize`.
#[allow(clippy::too_many_arguments)]
#[lean_obj::lean_export("Lean.Server.Test.Runner.rpcRequestWithLoggedResponse", erased = [0, 4], io, boxed, red_arg(x1, x2, x3, x5, x6, x7, x8, x9, x10 borrowed, void), red_arg_boxed)]
pub fn rpc_request_with_logged_response(
    method: Name,
    to_json: ToJson<Obj>,
    p: Obj,
    from_json: FromJson<Obj>,
    to_json_b: ToJson<Obj>,
    log_param: bool,
    normalize: Obj,
    s: St,
    child: &Child,
) -> R<Prod<Obj, St>> {
    run_entry(s, child, |s, child| {
        let n = run_normalize_closure(&normalize);
        rpc_request_with_logged_response_(
            s, child, &method, &to_json, &p, &from_json, &to_json_b, log_param, &n,
        )
    })
}

/// `logRpcResponse method p β logParam normalize`.
#[allow(clippy::too_many_arguments)]
#[lean_obj::lean_export("Lean.Server.Test.Runner.logRpcResponse", erased = [0, 4], io, boxed, red_arg(x1, x2, x3, x5, x6, x7, x8, x9, x10 borrowed, void), red_arg_boxed)]
pub fn log_rpc_response(
    method: Name,
    to_json: ToJson<Obj>,
    p: Obj,
    from_json: FromJson<Obj>,
    to_json_b: ToJson<Obj>,
    log_param: bool,
    normalize: Obj,
    s: St,
    child: &Child,
) -> R<Prod<Obj, St>> {
    run_entry(s, child, |s, child| {
        let n = run_normalize_closure(&normalize);
        log_rpc_response_(
            s, child, &method, &to_json, &p, &from_json, &to_json_b, log_param, &n,
        )
        .map(|()| Obj::boxed(0))
    })
}

/// `expandTraces msg`.
#[lean_obj::lean_export("Lean.Server.Test.Runner.expandTraces", io, boxed)]
pub fn expand_traces(msg: MsgEmbed, s: St, child: &Child) -> R<Prod<MsgEmbed, St>> {
    run_entry(s, child, |s, child| expand_traces_(s, child, &msg))
}

/// `processDirective ws directive lineNo column`.
#[lean_obj::lean_export("Lean.Server.Test.Runner.processDirective", io, boxed, red_arg(x1, x2, x3, x4, x5 borrowed, void), red_arg_boxed)]
pub fn process_directive(
    _ws: &LString,
    directive: LString,
    line_no: Nat,
    column: Nat,
    s: St,
    child: &Child,
) -> R<Prod<Obj, St>> {
    run_entry(s, child, |s, child| {
        process_directive_(s, child, directive.as_str(), line_no, column).map(|()| Obj::boxed(0))
    })
}

/// `processLine line`.
#[lean_obj::lean_export("Lean.Server.Test.Runner.processLine", io, boxed)]
pub fn process_line(line: LString, s: St, child: &Child) -> R<Prod<Obj, St>> {
    run_entry(s, child, |s, child| {
        process_line_(s, child, line.as_str()).map(|()| Obj::boxed(0))
    })
}

/// `Client.NormalizeM.run x s`: `StateT.run' x s`.
#[lean_obj::lean_export("Lean.Server.Test.Runner.Client.NormalizeM.run", erased = [0], red_arg(x1, x2))]
pub fn normalize_m_run(x: Obj, s: NormalizeState) -> Obj {
    let out = Closure::from_obj(x).apply1(s.into_obj());
    Prod::<Obj, Obj>::from_obj(out).fst().clone()
}

/// `waitForMessage.loop msg` (the loop is `waitForMessage` itself).
#[lean_obj::lean_export(
    "_private.Lean.Server.Test.Runner.0.Lean.Server.Test.Runner.waitForMessage.loop",
    io,
    boxed
)]
pub fn wait_for_message_loop(msg: LString, child: &Child) -> R<()> {
    wait_for_message(msg, child)
}

// ---------------------------------------------------------------------------------------------
// The constants of `Lean.Server.Test.Runner` (spec 002 FR16): its instances, built once (each a
// `global` port, stored at initialization).

/// The explicit instances (the derived ones are lean-derive's, spec 002 FR17).
pub mod consts {
    use lean_obj::closure::Closure;
    use lean_obj::{LString, Obj, Value};
    use lean_types::init::prelude::{ExceptApi, ExceptView};
    use lean_types::lean::data::json::basic::Json;
    use lean_types::prelude::*;

    lean_obj::import! {
        // `StateT.pure` (`σ`, `m`, the `Monad m` instance, `α`, the value; then the state).
        pap fn state_t_pure(sigma: Obj, m: Obj, inst: Obj, alpha: Obj, a: Obj) -> Closure = "l_StateT_pure" / 6;
    }

    /// `j.getObjValAs? α k`: `fromJson? (← j.getObjVal? k)` with `α`'s `FromJson` instance.
    fn get_obj_val_as(inst: Obj, j: &Json, k: &str) -> Result<Obj, Obj> {
        let v = crate::data::data::json::get_obj_val_q(j.clone(), &LString::new(k));
        let v = match v.view() {
            ExceptView::Error { a0 } => return Err(a0.clone().into_obj()),
            ExceptView::Ok { a0 } => a0.clone(),
        };
        let r: lean_types::init::prelude::Except<Obj, Obj> =
            Value::from_obj(Closure::from_obj(inst).apply1(v.into_obj()));
        match r.view() {
            ExceptView::Error { a0 } => Err(a0.clone()),
            ExceptView::Ok { a0 } => Ok(a0.clone()),
        }
    }

    fn except(r: Result<Obj, Obj>) -> Obj {
        let e: lean_types::init::prelude::Except<Obj, Obj> = match r {
            Ok(v) => lean_types::init::prelude::Except::ok(v),
            Err(e) => lean_types::init::prelude::Except::error(e),
        };
        e.into_obj()
    }

    /// `Client.instToJsonRpcRef`: `toJson r := Json.mkObj [("__rpcref", toJson r.p)]`.
    #[lean_obj::lean_export(
        "Lean.Server.Test.Runner.Client.instToJsonRpcRef",
        module = "Lean.Server.Test.Runner"
    )]
    pub fn inst_to_json_rpc_ref() -> Obj {
        Closure::from_fn(1, |a| {
            // `RpcRef` is a structure of one `USize`: the argument is that `USize`, boxed.
            let p = a.into_iter().next().expect("the reference");
            let inst =
                crate::lean_globals::lean::data::json::from_to_json::basic::INST_TO_JSON_U_SIZE
                    .get()
                    .clone()
                    .into_obj();
            let j = Json::from_obj(Closure::from_obj(inst).apply1(p));
            let fields = lean_types::List::from_vec(vec![lean_types::Prod::new(
                LString::new("__rpcref"),
                j,
            )]);
            crate::data::data::json::mk_obj(&fields).into_obj()
        })
        .into_obj()
    }

    /// `Client.instFromJsonRpcRef`: `fromJson? j := return ⟨← j.getObjValAs? USize "__rpcref"⟩`.
    #[lean_obj::lean_export(
        "Lean.Server.Test.Runner.Client.instFromJsonRpcRef",
        module = "Lean.Server.Test.Runner"
    )]
    pub fn inst_from_json_rpc_ref() -> Obj {
        Closure::from_fn(1, |a| {
            let j = Json::from_obj(a.into_iter().next().expect("the JSON"));
            let inst =
                crate::lean_globals::lean::data::json::from_to_json::basic::INST_FROM_JSON_U_SIZE
                    .get()
                    .clone()
                    .into_obj();
            except(get_obj_val_as(inst, &j, "__rpcref"))
        })
        .into_obj()
    }

    /// `{ id, javascriptHash, props := pure props, range? }` (`name? := none`).
    fn panel_widget_instance(id: Obj, hash: Obj, props: Json, range: Obj) -> Obj {
        use lean_types::lean::widget::types::{WidgetInstance, WidgetInstanceApi};
        use lean_types::lean::widget::user_widget::{PanelWidgetInstance, PanelWidgetInstanceApi};
        // `pure props : StateM RpcObjectStore Json`: `StateT.pure` over `Id`, awaiting the state.
        let props = state_t_pure(
            Obj::boxed(0),
            Obj::boxed(0),
            slean_init::lean_globals::init::control::id::INST_MONAD
                .get()
                .clone()
                .into_obj(),
            Obj::boxed(0),
            props.into_obj(),
        );
        let wi = WidgetInstance::mk(
            lean_types::init::prelude::Name::from_obj(id),
            lean_types::Boxed::<u64>::from_obj(hash).get(),
            props.into_obj(),
        );
        PanelWidgetInstance::mk(wi, Value::from_obj(range), lean_types::Option::none()).into_obj()
    }

    /// `instFromJsonPanelWidgetInstance` (a test-only instance): the id, the hash, the props (as
    /// `pure props`) and the range.
    #[lean_obj::lean_export(
        "Lean.Server.Test.Runner.instFromJsonPanelWidgetInstance",
        module = "Lean.Server.Test.Runner"
    )]
    pub fn inst_from_json_panel_widget_instance() -> Obj {
        Closure::from_fn(1, |a| {
            let j = Json::from_obj(a.into_iter().next().expect("the JSON"));
            except((|| {
                let id =
                    get_obj_val_as(crate::lean_globals::lean::data::json::from_to_json::basic::INST_FROM_JSON_NAME.get().clone().into_obj(), &j, "id")?;
                let hash = get_obj_val_as(
                    crate::lean_globals::lean::data::json::from_to_json::basic::INST_FROM_JSON_U_INT64.get().clone().into_obj(),
                    &j,
                    "javascriptHash",
                )?;
                let props =
                    match crate::data::data::json::get_obj_val_q(j.clone(), &LString::new("props"))
                        .view()
                    {
                        ExceptView::Error { a0 } => return Err(a0.clone().into_obj()),
                        ExceptView::Ok { a0 } => a0.clone(),
                    };
                let range_inst = crate::data::data::json_from_to::inst_from_json_option(
                    ::lean_obj::Value::from_obj(::lean_obj::Value::into_obj(
                        crate::lean_globals::lean::data::lsp::basic_aux::INST_FROM_JSON_RANGE
                            .get()
                            .clone(),
                    )),
                );
                let range = get_obj_val_as(range_inst.into_obj(), &j, "range")?;
                Ok(panel_widget_instance(id, hash, props, range).into_obj())
            })())
        })
        .into_obj()
    }
}

/// The compiled code of this module's derived instances that no derive writes (spec 002 FR17).
#[path = "runner/derived.rs"]
pub mod derived;

/// `panic._at_.Lean.Server.Test.Runner.rpcRequest._at_.Lean.Server.Test.Runner.expandTraces.spec_2.spec_4._boxed_const_1`
/// (v4.33.1: `box (instInhabitedUInt64 : UInt64)` = boxed `0u64`, the default a panicking RPC
/// request returns): a computed constant of the module's initializer.
#[lean_obj::lean_export(
    "panic._at_.Lean.Server.Test.Runner.rpcRequest._at_.Lean.Server.Test.Runner.expandTraces.spec_2.spec_4._boxed_const_1",
    module = "Lean.Server.Test.Runner"
)]
pub fn rpc_request_panic_default() -> lean_obj::Obj {
    use lean_types::containers::BoxedApi as _;
    lean_obj::Value::into_obj(lean_types::Boxed::<u64>::new(0))
}
