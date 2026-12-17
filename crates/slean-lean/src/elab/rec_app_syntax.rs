//! Port of Lean v4.36.0's `src/Lean/Elab/RecAppSyntax.lean` (Copyright Microsoft Corporation,
//! Apache 2.0): the syntax stored at recursive applications, for well-founded and structural
//! recursion's error messages. Safe Rust over lean-types (SAFETY.md tier 3); it replaces the
//! first attempt's `legacy/elab_rec_app_syntax.rs` once its exports come from IR's `export!`.

use lean_obj::{LArray, LString, LeanLazy, Nat};
use lean_types::init::prelude::{
    Name, PosRaw, SourceInfo, SourceInfoView, SubstringRaw, Syntax, SyntaxView,
};
use lean_types::lean::data::kv_map::{DataValue, DataValueView, KVMap};
use lean_types::lean::expr::{Expr, ExprView};
use lean_types::prelude::*;
use lean_types::{List, Option as LOption, Prod};

/// `recAppKey := `_recApp` (private in Lean).
static REC_APP_KEY: LeanLazy<Name> =
    LeanLazy::new(|| Name::str(Name::anonymous(), LString::new("_recApp")));
/// `recAppPosKey := `_recAppPos` (private in Lean).
static REC_APP_POS_KEY: LeanLazy<Name> =
    LeanLazy::new(|| Name::str(Name::anonymous(), LString::new("_recAppPos")));

/// `detachSourceInfo` (private in Lean): an `original` info becomes a canonical `synthetic` one
/// with the same range.
fn detach_source_info(info: &SourceInfo) -> SourceInfo {
    match info.view() {
        SourceInfoView::Original { pos, end_pos, .. } => {
            SourceInfo::synthetic(pos.clone(), end_pos.clone(), true)
        }
        _ => info.clone(),
    }
}

/// `Substring.Raw.toString`: the bytes between the two positions (`String.Pos.Raw.extract`, empty
/// when the start is not before the stop).
fn substring_to_string(s: &SubstringRaw) -> LString {
    let v = s.view();
    let (b, e) = (
        v.start_pos.byte_idx().to_u64(),
        v.stop_pos.byte_idx().to_u64(),
    );
    let text = v.str.as_str();
    match (b, e) {
        (Some(b), Some(e)) if b < e && (e as usize) <= text.len() => {
            LString::new(text.get(b as usize..e as usize).unwrap_or_default())
        }
        _ => LString::new(""),
    }
}

/// `String.toRawSubstring`: the whole string.
fn to_raw_substring(s: LString) -> SubstringRaw {
    let end = PosRaw::mk(Nat::from_u64(s.as_str().len() as u64));
    SubstringRaw::mk(s, PosRaw::mk(Nat::small(0)), end)
}

/// `detachSyntax` (private in Lean): a copy of `stx` that does not reference the input string.
fn detach_syntax(stx: &Syntax) -> Syntax {
    match stx.view() {
        SyntaxView::Node { info, kind, args } => Syntax::node(
            detach_source_info(info),
            kind.clone(),
            LArray::from_vec(args.iter().map(detach_syntax).collect()),
        ),
        SyntaxView::Atom { info, val } => Syntax::atom(detach_source_info(info), val.clone()),
        SyntaxView::Ident {
            info,
            raw_val,
            val,
            preresolved,
        } => Syntax::ident(
            detach_source_info(info),
            to_raw_substring(substring_to_string(raw_val)),
            val.clone(),
            preresolved.clone(),
        ),
        SyntaxView::Missing => stx.clone(),
    }
}

/// `SourceInfo.getPos? (canonicalOnly := false)`.
fn source_info_pos(info: &SourceInfo) -> Option<PosRaw> {
    match info.view() {
        SourceInfoView::Original { pos, .. } | SourceInfoView::Synthetic { pos, .. } => {
            Some(pos.clone())
        }
        SourceInfoView::None => None,
    }
}

/// `Syntax.getHeadInfo?`: the left-most token's info, or a node's own when it has one.
fn head_info(stx: &Syntax) -> Option<SourceInfo> {
    match stx.view() {
        SyntaxView::Atom { info, .. } | SyntaxView::Ident { info, .. } => Some(info.clone()),
        SyntaxView::Node { info, args, .. } => match info.view() {
            SourceInfoView::None => args.iter().find_map(head_info),
            _ => Some(info.clone()),
        },
        SyntaxView::Missing => None,
    }
}

/// `Syntax.getPos? (canonicalOnly := false)`: `stx.getHeadInfo.getPos?`.
fn syntax_pos(stx: &Syntax) -> Option<PosRaw> {
    head_info(stx).as_ref().and_then(source_info_pos)
}

/// `KVMap.insertCore`: replaces the value of an existing key in place, else appends.
fn kv_insert_core(
    m: &List<Prod<Name, DataValue>>,
    k: &Name,
    v: DataValue,
) -> List<Prod<Name, DataValue>> {
    let entries: Vec<&Prod<Name, DataValue>> = m.iter().collect();
    match entries.iter().position(|e| e.fst() == k) {
        Some(i) => {
            let mut out: Vec<Prod<Name, DataValue>> =
                entries.iter().map(|e| (*e).clone()).collect();
            out[i] = Prod::new(entries[i].fst().clone(), v);
            List::from_vec(out)
        }
        None => {
            let mut out: Vec<Prod<Name, DataValue>> =
                entries.iter().map(|e| (*e).clone()).collect();
            out.push(Prod::new(k.clone(), v));
            List::from_vec(out)
        }
    }
}

/// `KVMap.insert`.
fn kv_insert(m: &KVMap, k: &Name, v: DataValue) -> KVMap {
    KVMap::mk(kv_insert_core(m.entries(), k, v))
}

/// `KVMap.find`.
fn kv_find<'a>(m: &'a KVMap, k: &Name) -> Option<&'a DataValue> {
    m.entries().iter().find(|e| e.fst() == k).map(|e| e.snd())
}

/// `mkRecAppWithSyntax e stx`: `e` under an `mdata` holding the detached syntax and, when it has
/// one, its position (so that structurally equal calls from different places stay distinct).
#[lean_obj::lean_export("Lean.mkRecAppWithSyntax")]
pub fn mk_rec_app_with_syntax(e: Expr, stx: Syntax) -> Expr {
    // version-diff 4.35..4.36 (V4_36): v4.36 stores the syntax detached from the input string.
    let stx = detach_syntax(&stx);
    let pos = syntax_pos(&stx);
    let m = kv_insert(
        &KVMap::mk(List::nil()),
        REC_APP_KEY.get(),
        DataValue::of_syntax(stx),
    );
    let m = match pos {
        Some(p) => kv_insert(
            &m,
            REC_APP_POS_KEY.get(),
            DataValue::of_nat(p.byte_idx().clone()),
        ),
        None => m,
    };
    Expr::mdata(m, e)
}

/// `getRecAppSyntax? e`: the syntax attached to a recursive application, if any.
pub fn get_rec_app_syntax(e: &Expr) -> Option<Syntax> {
    match e.view() {
        ExprView::Mdata { data_0, .. } => {
            match kv_find(data_0, REC_APP_KEY.get()).map(|v| v.view()) {
                Some(DataValueView::OfSyntax { v }) => Some(v.clone()),
                _ => None,
            }
        }
        _ => None,
    }
}

/// `getRecAppSyntax?`'s entry, the result as a Lean `Option`.
#[lean_obj::lean_export("Lean.getRecAppSyntax?", boxed)]
pub fn get_rec_app_syntax_entry(e: &Expr) -> LOption<Syntax> {
    LOption::from_option(get_rec_app_syntax(e))
}

/// `MData.isRecApp d`.
#[lean_obj::lean_export("Lean.MData.isRecApp", boxed)]
pub fn mdata_is_rec_app(d: &KVMap) -> bool {
    kv_find(d, REC_APP_KEY.get()).is_some()
}

/// `hasRecAppSyntax e`: an `mdata` whose map has the key.
#[lean_obj::lean_export("Lean.hasRecAppSyntax", boxed)]
pub fn has_rec_app_syntax(e: &Expr) -> bool {
    match e.view() {
        ExprView::Mdata { data_0, .. } => mdata_is_rec_app(data_0),
        _ => false,
    }
}
