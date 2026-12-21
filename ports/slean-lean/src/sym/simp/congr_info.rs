//! Port of Lean v4.37.0's `src/Lean/Meta/Sym/Simp/CongrInfo.lean` (Copyright Amazon.com, Inc.
//! or its affiliates, Apache 2.0): how `Sym.simp` rewrites the arguments of a function
//! (`CongrInfo`), cached by the function's address in `Sym.State.congrInfo`.
//!
//! Safe code over lean-types handles
//! and lean-containers; its C entries are generated
//! (by its `#[lean_export]` attributes).

use lean_obj::{LArray, Nat, Value};
use lean_types::Option as LOption;
use lean_types::lean::data::persistent_hash_map::PersistentHashMap;
use lean_types::lean::exception::Exception;
use lean_types::lean::expr::{Expr, ExprView};
use lean_types::lean::meta::congr_theorems::CongrArgKind;
use lean_types::lean::meta::sym::expr_ptr::{ExprPtr, ExprPtrApi};
use lean_types::lean::meta::sym::sym_m::CongrInfo;
use lean_types::monad::SymM;
use lean_types::prelude::*;
use lean_types::{Boxed, BoxedApi};
use slean_rt::containers::PersistentHashMapExt;

type Res<T> = Result<T, Exception>;

/// `CongrArgKind.fixed`.
const FIXED: usize = 0;
/// `CongrArgKind.eq`.
const EQ: usize = 2;

/// The constructor index of an argument kind.
fn kind(k: &Boxed<CongrArgKind>) -> usize {
    k.get() as usize
}

/// `isFixedPrefix? argKinds` (private): the number of leading `fixed` arguments when the rest
/// are all `eq` (and there is at least one).
pub fn is_fixed_prefix_q(arg_kinds: &[usize]) -> Option<usize> {
    // `go i`.
    let mut i = 0;
    loop {
        if i >= arg_kinds.len() {
            return None;
        }
        match arg_kinds[i] {
            FIXED => i += 1,
            EQ => break,
            _ => return None,
        }
    }
    // `goEq pre (i+1)`.
    let pre = i;
    let mut i = i + 1;
    while i < arg_kinds.len() {
        match arg_kinds[i] {
            EQ => i += 1,
            _ => return None,
        }
    }
    Some(pre)
}

/// `mkCongrInfo f` (private).
pub fn mk_congr_info(s: &mut SymM<'_>, f: &Expr) -> Res<CongrInfo> {
    if crate::meta::infer_type::exports::is_proof(s.inner_mut(), f.clone())? {
        return Ok(CongrInfo::none());
    }
    let info = crate::meta::fun_info::exports::get_fun_info_ported(
        s.inner_mut(),
        f.clone(),
        LOption::none(),
    )?;
    let arg_kinds = crate::meta::congr_theorems::exports::get_congr_simp_kinds(
        s.inner_mut(),
        f.clone(),
        &info,
    )?;
    let kinds: Vec<usize> = arg_kinds.iter().map(kind).collect();
    if kinds.iter().all(|&k| k == FIXED || k == EQ) {
        if kinds.iter().all(|&k| k == FIXED) {
            return Ok(CongrInfo::none());
        } else if let Some(prefix_size) = is_fixed_prefix_q(&kinds) {
            return Ok(CongrInfo::fixed_prefix(
                Nat::small(prefix_size),
                Nat::small(kinds.len() - prefix_size),
            ));
        } else {
            let mask: Vec<Boxed<bool>> = kinds.iter().map(|&k| Boxed::new(k == EQ)).collect();
            return Ok(CongrInfo::interlaced(LArray::from_vec(mask)));
        }
    } else if let ExprView::Const { decl_name, us } = f.view() {
        if let Some(thm) = crate::meta::congr_theorems::exports::mk_congr_simp_for_const_q(
            s.inner_mut(),
            decl_name.clone(),
            us.clone(),
        )?
        .get()
        .cloned()
        {
            let same = {
                let a: Vec<usize> = thm.arg_kinds().iter().map(kind).collect();
                a == kinds
            };
            if same {
                return Ok(mk_congr_theorem_info(thm));
            }
        }
    }
    match crate::meta::congr_theorems::exports::mk_congr_simp_core_q(
        s.inner_mut(),
        f.clone(),
        info,
        arg_kinds,
        true,
    )?
    .get()
    .cloned()
    {
        Some(thm) => Ok(mk_congr_theorem_info(thm)),
        None => Ok(CongrInfo::none()),
    }
}

/// `mkCongrTheoremInfo thm`: `.congrTheorem thm (rhs.looseBVarMask thm.type.getForallArity)` (Lean v4.38).
fn mk_congr_theorem_info(thm: lean_types::lean::meta::congr_theorems::CongrTheorem) -> CongrInfo {
    use lean_types::lean::meta::congr_theorems::CongrTheoremApi as _;
    let mut ty = thm.r#type().clone();
    let mut arity = 0usize;
    while let lean_types::lean::expr::ExprView::ForallE { body, .. } = ty.view() {
        arity += 1;
        ty = body.clone();
    }
    let rhs = match ty.view() {
        lean_types::lean::expr::ExprView::App { arg, .. } => arg.clone(),
        _ => ty,
    };
    let mask = loose_bvar_mask(&rhs, arity);
    CongrInfo::congr_theorem(thm, mask)
}

/// `e.looseBVarMask numVars` (Lean v4.38's `src/Lean/Util/CollectLooseBVars.lean`): bit `i` set
/// iff the loose bound variable `numVars - 1 - i` occurs in `e`. Uses `loose_bvar_range` pruning
/// and DAG memoization so shared terms stay linear.
pub(crate) fn loose_bvar_mask(e: &Expr, arity: usize) -> Nat {
    fn go(
        e: &Expr,
        depth: usize,
        arity: usize,
        bits: &mut [bool],
        seen: &mut std::collections::HashSet<(usize, usize)>,
    ) {
        use lean_types::lean::expr::ExprView;
        if (crate::data::vocab::expr::loose_bvar_range(e)
            .to_u64()
            .unwrap_or(u64::MAX) as usize)
            <= depth
        {
            return;
        }
        if !seen.insert((e.as_obj().addr(), depth)) {
            return;
        }
        match e.view() {
            ExprView::Bvar { de_bruijn_index } => {
                if let Some(i) = de_bruijn_index.to_small()
                    && i >= depth
                {
                    let idx = i - depth;
                    if idx < arity {
                        bits[arity - 1 - idx] = true;
                    }
                }
            }
            ExprView::App { r#fn, arg } => {
                go(r#fn, depth, arity, bits, seen);
                go(arg, depth, arity, bits, seen);
            }
            ExprView::Lam {
                binder_type, body, ..
            }
            | ExprView::ForallE {
                binder_type, body, ..
            } => {
                go(binder_type, depth, arity, bits, seen);
                go(body, depth + 1, arity, bits, seen);
            }
            ExprView::LetE {
                r#type,
                value,
                body,
                ..
            } => {
                go(r#type, depth, arity, bits, seen);
                go(value, depth, arity, bits, seen);
                go(body, depth + 1, arity, bits, seen);
            }
            ExprView::Mdata { expr, .. } | ExprView::Proj { r#struct: expr, .. } => {
                go(expr, depth, arity, bits, seen);
            }
            _ => {}
        }
    }
    let mut bits = vec![false; arity];
    let mut seen = std::collections::HashSet::new();
    go(e, 0, arity, &mut bits, &mut seen);
    bits.iter().rev().fold(Nat::small(0), |mask, &b| {
        let mask = mask.mul(&Nat::small(2));
        if b { mask.add(&Nat::small(1)) } else { mask }
    })
}

/// `getCongrInfo f`: [`mk_congr_info`], cached by `f`'s address.
#[lean_obj::lean_export("Lean.Meta.Sym.getCongrInfo", boxed, red_arg(x0, x2 borrowed, x3 borrowed, x4 borrowed, x5 borrowed, x6 borrowed, void), red_arg_boxed)]
pub fn get_congr_info(s: &mut SymM<'_>, f: Expr) -> Res<CongrInfo> {
    type Cache = PersistentHashMap<ExprPtr, CongrInfo>;
    let key = ExprPtr::mk(f.clone());
    if let Some(info) = s.with_state(|st| Cache::cast_ref(st.congr_info()).find(&key).cloned()) {
        return Ok(info);
    }
    let info = mk_congr_info(s, &f)?;
    s.state().update(|st| {
        let c = Cache::from_obj(st.congr_info().clone()).insert(key, info.clone());
        st.with_congr_info(c.into_obj())
    });
    Ok(info)
}

/// The C entry of `isFixedPrefix? argKinds`.
#[lean_obj::lean_export(
    "_private.Lean.Meta.Sym.Simp.CongrInfo.0.Lean.Meta.Sym.isFixedPrefix?",
    boxed
)]
pub fn entry_is_fixed_prefix_q(arg_kinds: &LArray<Boxed<CongrArgKind>>) -> LOption<Nat> {
    let kinds: Vec<usize> = arg_kinds.iter().map(kind).collect();
    LOption::from_option(is_fixed_prefix_q(&kinds).map(Nat::small))
}

/// The C entry of `mkCongrInfo f`.
#[lean_obj::lean_export("_private.Lean.Meta.Sym.Simp.CongrInfo.0.Lean.Meta.Sym.mkCongrInfo", boxed, red_arg(x0, x3 borrowed, x4 borrowed, x5 borrowed, x6 borrowed, void), red_arg_boxed)]
pub fn entry_mk_congr_info(s: &mut SymM<'_>, f: Expr) -> Res<CongrInfo> {
    mk_congr_info(s, &f)
}

/// `CongrInfo.toMessageData info` (private): its constructor and fields, for traces.
pub fn congr_info_to_message_data(info: &CongrInfo) -> crate::core::rt::message::MessageData {
    use crate::core::rt::message::{MessageData, of_expr, of_list, of_str, of_text_string};
    use lean_types::lean::meta::sym::sym_m::CongrInfoView;
    let nat = |n: &Nat| {
        of_text_string(slean_init::core_data::init::data::repr::nat_repr_fast(
            n.clone(),
        ))
    };
    match info.view() {
        CongrInfoView::None => of_str("none"),
        CongrInfoView::FixedPrefix {
            prefix_size,
            suffix_size,
        } => MessageData::compose(
            MessageData::compose(
                MessageData::compose(of_str("fixedPrefix "), nat(prefix_size)),
                of_str(" "),
            ),
            nat(suffix_size),
        ),
        CongrInfoView::Interlaced { rewritable } => {
            let items: Vec<MessageData> = rewritable
                .iter()
                .map(|b| crate::core::rt::message::of_text(if b.get() { "true" } else { "false" }))
                .collect();
            let list = items
                .into_iter()
                .rev()
                .fold(lean_types::List::nil(), |l, m| lean_types::List::cons(m, l));
            MessageData::compose(of_str("interlaced "), of_list(list))
        }
        CongrInfoView::CongrTheorem { thm, .. } => {
            use lean_types::lean::meta::congr_theorems::CongrTheoremApi;
            MessageData::compose(of_str("congrTheorem "), of_expr(thm.proof()))
        }
        CongrInfoView::_Phantom(..) => unreachable!(),
    }
}

/// `CongrInfo.toMessageData info`.
#[lean_obj::lean_export(
    "_private.Lean.Meta.Sym.Simp.CongrInfo.0.Lean.Meta.Sym.CongrInfo.toMessageData"
)]
pub fn entry_congr_info_to_message_data(info: CongrInfo) -> crate::core::rt::message::MessageData {
    congr_info_to_message_data(&info)
}

lean_obj::import! {
    pap fn to_message_data_pap() -> lean_obj::closure::Closure = "l___private_Lean_Meta_Sym_Simp_CongrInfo_0__Lean_Meta_Sym_CongrInfo_toMessageData" / 1;
}

/// `instToMessageDataCongrInfo` (private): `⟨CongrInfo.toMessageData⟩`.
#[lean_obj::lean_export(
    "_private.Lean.Meta.Sym.Simp.CongrInfo.0.Lean.Meta.Sym.instToMessageDataCongrInfo",
    module = "Lean.Meta.Sym.Simp.CongrInfo"
)]
pub fn inst_to_message_data_congr_info() -> lean_obj::Obj {
    lean_obj::Value::into_obj(to_message_data_pap())
}
