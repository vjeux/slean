//! Port of `Lean.Widget.InteractiveCode` (`src/Lean/Widget/InteractiveCode.lean`): code
//! fragments (usually expressions) pretty-printed with the infos of their subexpressions for
//! the infoview. Its derived instances
//! (`DiffTag`'s JSON, `SubexprInfo`'s `RpcEncodable`) are lean-derive's.

use crate::meta::basic::MetaOps;
use crate::server::server::rpc::basic::with_rpc_ref_mk;
use crate::server::support;
use crate::server::widget::tagged_text::{pretty_tagged, strip_tags};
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

/// `Lean.Widget.CodeWithInfos.pretty tt`: `tt.stripTags`.
#[lean_obj::lean_export("Lean.Widget.CodeWithInfos.pretty")]
pub fn code_with_infos_pretty(tt: TaggedText<SubexprInfo>) -> LString {
    strip_tags(TaggedText::from_obj(tt.into_obj()))
}

/// `Lean.Widget.SubexprInfo.withDiffTag tag c`: `{ c with diffStatus? := some tag }`.
#[lean_obj::lean_export("Lean.Widget.SubexprInfo.withDiffTag", boxed, repr(x0 = u8))]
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
#[lean_obj::lean_export("Lean.Widget.tagCodeInfos", world, boxed)]
pub fn tag_code_infos(
    ctx: ContextInfo,
    infos: Obj,
    tt: TaggedText<Prod<Nat, Nat>>,
) -> TaggedText<SubexprInfo> {
    tag_code_infos_go(ctx, infos, tt)
}

/// `Lean.Widget.tagCodeInfos.go` (BaseIO): `tt.rewriteM` in `BaseIO`, a tag's reference made
/// before its subtree is visited.
#[lean_obj::lean_export(
    "_private.Lean.Widget.InteractiveCode.0.Lean.Widget.tagCodeInfos.go",
    world,
    boxed
)]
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
                    let iwc = InfoWithCtx::mk(
                        ctx.clone(),
                        Info::from_obj(i.clone()),
                        ::lean_obj::retype(crate::data::data::persistent_array::empty()),
                    );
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
#[lean_obj::lean_export("Lean.Widget.ppExprTagged", boxed)]
pub fn pp_expr_tagged(
    m: &mut MetaM<'_>,
    e: Expr,
    delab: Obj,
) -> Result<TaggedText<SubexprInfo>, Exception> {
    let opts = m.options();
    if support::get_bool(opts, pp_raw_name(), false) {
        let e = if crate::pp::delab_options::get_pp_instantiate_mvars(m.options()) {
            m.instantiate_mvars(e)
        } else {
            e
        };
        return Ok(TaggedText::text(slean_leanobj::print::dbg_to_string(&e)));
    }
    let empty_opts = TreeMap::from_obj(tree_raw::empty());
    let fwi = crate::pp::pretty_printer::entries3::pp_expr_with_infos(m, e, empty_opts, delab)?;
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
        crate::lean_globals::lean::data::position::INST_INHABITED_FILE_MAP_DEFAULT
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

/// `Lean.Widget.CodeWithInfos.mergePosMap merger pm tt` (monad-generic): `merger` on each tag
/// whose position `pm` maps, the other tags kept; `tt` itself when `pm` is empty.
#[lean_obj::lean_export("Lean.Widget.CodeWithInfos.mergePosMap", erased = [0, 1], red_arg(x2, x3, x4, x5))]
pub fn code_with_infos_merge_pos_map(
    inst: lean_types::init::prelude::Monad<Obj>,
    merger: Obj,
    pm: Obj,
    tt: TaggedText<SubexprInfo>,
) -> Obj {
    if tree_raw::size(&pm) == 0 {
        return crate::data::monad::Dict::new(&inst).pure(tt.into_obj());
    }
    // The position map, merger and monad instance are the closure's captures (spec 003 FR13).
    let kaps = vec![pm, merger, inst.clone().into_obj()];
    let f = lean_obj::closure::Closure::from_fn_with(kaps, 1, |kaps, mut args| {
        let info = SubexprInfo::from_obj(args.pop().expect("the info"));
        match pos_map_get(&kaps[0], info.subexpr_pos()) {
            Some(a) => {
                lean_obj::closure::Closure::cast_ref(&kaps[1]).apply2(info.into_obj(), a.clone())
            }
            None => crate::data::monad::Dict::new(
                lean_types::init::prelude::Monad::<Obj>::cast_ref(&kaps[2]),
            )
            .pure(info.into_obj()),
        }
    });
    crate::server::widget::tagged_text::map_m(
        inst,
        f.into_obj(),
        TaggedText::from_obj(tt.into_obj()),
    )
}

/// This module's closed constants (spec 016 FR70): compiled Rust, each computed once, on first
/// use, and kept persistent.
pub mod lean_consts {
    use lean_obj::cst::{ctor, obj};
    lean_obj::import! {
        pap fn p_l_lean_widget_instrpcencodablesubexprinfo_dec_00_x40_lean_widget_interactivecode_3233133395_hygctx_hyg_1_boxed_0() -> lean_obj::closure::Closure = "l_Lean_Widget_instRpcEncodableSubexprInfo_dec_00___x40_Lean_Widget_InteractiveCode_3233133395____hygCtx___hyg_1____boxed" / 2;
        pap fn p_l_lean_widget_instrpcencodablesubexprinfo_enc_00_x40_lean_widget_interactivecode_3233133395_hygctx_hyg_1_0() -> lean_obj::closure::Closure = "l_Lean_Widget_instRpcEncodableSubexprInfo_enc_00___x40_Lean_Widget_InteractiveCode_3233133395____hygCtx___hyg_1_" / 2;
    }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Widget.instRpcEncodableSubexprInfo", module = "Lean.Widget.InteractiveCode")] pub c_l_lean_widget_instrpcencodablesubexprinfo "Lean.Widget.instRpcEncodableSubexprInfo" = {
        let v1857_x_1 = obj(p_l_lean_widget_instrpcencodablesubexprinfo_dec_00_x40_lean_widget_interactivecode_3233133395_hygctx_hyg_1_boxed_0());
        let v1857_x_2 = obj(p_l_lean_widget_instrpcencodablesubexprinfo_enc_00_x40_lean_widget_interactivecode_3233133395_hygctx_hyg_1_0());
        ctor(0, [v1857_x_2.clone(), v1857_x_1.clone()], 0).finish()
    } }
}
