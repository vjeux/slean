//! Port of `Lean.Widget.InteractiveCode` (`src/Lean/Widget/InteractiveCode.lean`): code
//! fragments (usually expressions) pretty-printed with the infos of their subexpressions for
//! the infoview. The instance objects are built
//! here; the functions `deriving RpcEncodable` generated for `SubexprInfo` stay compiled.

use crate::server::rpc::basic::with_rpc_ref_mk;
use crate::support;
use crate::widget::tagged_text::{pretty_tagged, strip_tags};
use lean_calls::lean::data::persistent_array as pa_calls;
use lean_calls::lean::data::position as position_calls;
use lean_calls::lean::expr as expr_calls;
use lean_calls::lean::pretty_printer as pp_calls;
use lean_calls::lean::pretty_printer::delaborator::options as pp_options;
use lean_containers::tree_map::raw as tree_raw;
use lean_obj::{LArray, LString, LeanLazy, Nat, Obj, Value};
use lean_types::init::prelude::Name;
use lean_types::lean::elab::info_tree::types::{CommandContextInfo, ContextInfo, Info};
use lean_types::lean::elab::info_tree::util::InfoWithCtx;
use lean_types::lean::exception::Exception;
use lean_types::lean::expr::Expr;
use lean_types::lean::widget::interactive_code::{DiffTag, SubexprInfo};
use lean_types::lean::widget::tagged_text::{TaggedText, TaggedTextView};
use lean_types::lean_std::data::tree_map::basic::TreeMap;
use lean_types::monad::MetaM;
use lean_types::prelude::*;
use lean_types::{Boxed, List, Option as LOption, Prod};
use slean_meta::basic::MetaOps;

/// `Lean.Widget.CodeWithInfos.pretty tt`: `tt.stripTags`.
pub fn code_with_infos_pretty(tt: TaggedText<SubexprInfo>) -> LString {
    strip_tags(TaggedText::from_obj(tt.into_obj()))
}

/// `Lean.Widget.SubexprInfo.withDiffTag tag c`: `{ c with diffStatus? := some tag }`.
pub fn subexpr_info_with_diff_tag(tag: DiffTag, c: SubexprInfo) -> SubexprInfo {
    c.with_diff_status_q(LOption::some(Boxed::new(tag)))
}

/// `infos.get? n` in a `SubExpr.PosMap` (a tree map on `Nat` positions, ordered by `compare`).
pub(crate) fn pos_map_get<'a>(infos: &'a Obj, n: &Nat) -> Option<&'a Obj> {
    tree_raw::get_entry(
        &|a: &Obj, b: &Obj| Nat::cast_ref(a).cmp(Nat::cast_ref(b)),
        infos,
        n.as_obj(),
    )
    .map(|(_, v)| v)
}

/// `Lean.Widget.tagCodeInfos ctx infos tt` (BaseIO): `tt`'s tags replaced by the infos the
/// delaborator recorded at their positions (each behind a fresh RPC reference), tags without
/// one dropped.
pub fn tag_code_infos(
    ctx: ContextInfo,
    infos: Obj,
    tt: TaggedText<Prod<Nat, Nat>>,
) -> TaggedText<SubexprInfo> {
    tag_code_infos_go(ctx, infos, tt)
}

/// `Lean.Widget.tagCodeInfos.go` (BaseIO): `tt.rewriteM` in `BaseIO`, a tag's reference made
/// before its subtree is visited.
pub fn tag_code_infos_go(
    ctx: ContextInfo,
    infos: Obj,
    tt: TaggedText<Prod<Nat, Nat>>,
) -> TaggedText<SubexprInfo> {
    go(&ctx, &infos, &tt)
}

fn go(ctx: &ContextInfo, infos: &Obj, tt: &TaggedText<Prod<Nat, Nat>>) -> TaggedText<SubexprInfo> {
    match tt.view() {
        TaggedTextView::Text { a0: s } => TaggedText::text(s.clone()),
        TaggedTextView::Append { a0: as_ } => {
            TaggedText::append(as_.iter().map(|a| go(ctx, infos, a)).collect())
        }
        TaggedTextView::Tag { a0: t, a1: sub } => {
            let n = t.fst();
            match pos_map_get(infos, n) {
                None => go(ctx, infos, sub),
                Some(i) => {
                    let iwc =
                        InfoWithCtx::mk(ctx.clone(), Info::from_obj(i.clone()), pa_calls::empty());
                    let info = with_rpc_ref_mk(iwc.into_obj());
                    let t = SubexprInfo::mk(
                        lean_types::lean::server::rpc::basic::WithRpcRef::from_obj(info.into_obj()),
                        n.clone(),
                        LOption::none(),
                    );
                    TaggedText::tag(t, go(ctx, infos, sub))
                }
            }
        }
        _ => unreachable!(),
    }
}

/// `pp.raw` (registered in `Lean.Util.PPExt`, default `false`).
fn pp_raw_name() -> &'static Name {
    static N: LeanLazy<Name> = LeanLazy::new(|| support::name(&["pp", "raw"]));
    N.get()
}

/// `Lean.Widget.ppExprTagged e delab` (MetaM): `e` pretty-printed with `delab`, its tags the
/// infos of its subexpressions; with `pp.raw`, the expression's `toString` untagged.
pub fn pp_expr_tagged(
    m: &mut MetaM<'_>,
    e: Expr,
    delab: Obj,
) -> Result<TaggedText<SubexprInfo>, Exception> {
    let opts = m.options();
    if support::get_bool(opts, pp_raw_name(), false) {
        let e = if pp_options::get_pp_instantiate_m_vars(m.options()) {
            m.instantiate_mvars(e)
        } else {
            e
        };
        return Ok(TaggedText::text(expr_calls::dbg_to_string(&e)));
    }
    let empty_opts = TreeMap::from_obj(tree_raw::empty());
    let fwi = pp_calls::pp_expr_with_infos(m, e, empty_opts, delab)?;
    let tt = pretty_tagged(fwi.fmt_().clone(), Nat::small(0), &Nat::small(120));
    let core_ctx = m.core().ctx().to_cold();
    let (curr_namespace, open_decls) = (
        core_ctx.curr_namespace().clone(),
        core_ctx.open_decls().clone(),
    );
    let ngen = m.core().with_state(|s| s.ngen().clone());
    let cci = CommandContextInfo::mk(
        m.env(),
        LOption::none(),
        position_calls::INST_INHABITED_FILE_MAP_DEFAULT
            .get()
            .clone(),
        m.mctx(),
        m.options().clone(),
        curr_namespace,
        open_decls,
        ngen,
    );
    let ctx = ContextInfo::mk(cci, LOption::none(), LArray::new());
    Ok(tag_code_infos(ctx, fwi.infos().clone().into_obj(), tt))
}

#[allow(dead_code)]
fn _unused(_: List<Obj>) {}

// The module's constants and instances, built here (spec 002 FR16).

lean_obj::import! {
    pap fn inst_to_json_diff_tag_to_json_pap() -> lean_obj::closure::Closure = "l_Lean_Widget_instToJsonDiffTag_toJson___boxed" / 1;
    pap fn inst_from_json_diff_tag_from_json_pap() -> lean_obj::closure::Closure = "l_Lean_Widget_instFromJsonDiffTag_fromJson" / 1;
    pap fn subexpr_info_enc_pap() -> lean_obj::closure::Closure = "l_Lean_Widget_instRpcEncodableSubexprInfo_enc_00___x40_Lean_Widget_InteractiveCode_3233133395____hygCtx___hyg_1_" / 2;
    pap fn subexpr_info_dec_pap() -> lean_obj::closure::Closure = "l_Lean_Widget_instRpcEncodableSubexprInfo_dec_00___x40_Lean_Widget_InteractiveCode_3233133395____hygCtx___hyg_1____boxed" / 2;
}

/// `Lean.Widget.instToJsonDiffTag` (`deriving ToJson`).
pub fn inst_to_json_diff_tag() -> lean_types::lean::data::json::from_to_json::basic::ToJson<
    lean_types::Boxed<lean_types::lean::widget::interactive_code::DiffTag>,
> {
    lean_types::lean::data::json::from_to_json::basic::ToJson::from_obj(
        inst_to_json_diff_tag_to_json_pap().into_obj(),
    )
}

/// `Lean.Widget.instFromJsonDiffTag` (`deriving FromJson`).
pub fn inst_from_json_diff_tag() -> lean_types::lean::data::json::from_to_json::basic::FromJson<
    lean_types::Boxed<lean_types::lean::widget::interactive_code::DiffTag>,
> {
    lean_types::lean::data::json::from_to_json::basic::FromJson::from_obj(
        inst_from_json_diff_tag_from_json_pap().into_obj(),
    )
}

/// `Lean.Widget.instRpcEncodableSubexprInfo` (`deriving RpcEncodable`).
pub fn inst_rpc_encodable_subexpr_info() -> lean_types::lean::server::rpc::basic::RpcEncodable<
    lean_types::lean::widget::interactive_code::SubexprInfo,
> {
    crate::support::rpc_encodable(subexpr_info_enc_pap(), subexpr_info_dec_pap())
}

/// `Lean.Widget.CodeWithInfos.mergePosMap merger pm tt` (monad-generic): `merger` on each tag
/// whose position `pm` maps, the other tags kept; `tt` itself when `pm` is empty.
pub fn code_with_infos_merge_pos_map(
    inst: lean_types::init::prelude::Monad<Obj>,
    merger: Obj,
    pm: Obj,
    tt: TaggedText<SubexprInfo>,
) -> Obj {
    let d = std::rc::Rc::new(slean_data::monad::Dict::new(&inst));
    if tree_raw::size(&pm) == 0 {
        return d.pure(tt.into_obj());
    }
    let f = lean_obj::closure::Closure::from_fn(1, move |mut args| {
        let info = SubexprInfo::from_obj(args.pop().expect("the info"));
        match pos_map_get(&pm, info.subexpr_pos()) {
            Some(a) => {
                lean_obj::closure::Closure::cast_ref(&merger).apply2(info.into_obj(), a.clone())
            }
            None => d.pure(info.into_obj()),
        }
    });
    crate::widget::tagged_text::map_m(inst, f.into_obj(), TaggedText::from_obj(tt.into_obj()))
}
