//! Port of Lean v4.36.0's `src/Lean/Elab/StructInstHint.lean` (Copyright Microsoft
//! Corporation, Apache 2.0) on lean-obj's safe API: the syntax inspection behind the "fields
//! missing" hint of structure instances (`mkMissingFieldsHint`'s `where` helpers).

#![forbid(unsafe_code)]

use crate::quot::{arg, name};
use lean_obj::{LString, Nat, Obj, Value};
use lean_types::init::data::string::defs::StringPosApi as _;
use lean_types::init::prelude::{PosRaw, PosRawApi, Syntax};
use lean_types::lean::elab::struct_inst_hint::{FieldsHintView, FieldsHintViewApi};
use lean_types::prelude::*;

fn pos_raw(n: usize) -> PosRaw {
    PosRaw::mk(Nat::from_u64(n as u64))
}

fn byte_idx(p: &PosRaw) -> Option<usize> {
    p.byte_idx().to_u64().map(|n| n as usize)
}

/// `mkMissingFieldsHint.findLineEnd s p`: the position of the first `'\n'` at or after `p`
/// (`(s.pos! p).find '\n'`), or the end of `s`.
pub fn find_line_end(s: LString, p: &PosRaw) -> PosRaw {
    let bytes = s.as_str().as_bytes();
    let start = match byte_idx(p) {
        Some(i) if i <= bytes.len() && s.as_str().is_char_boundary(i) => i,
        // `pos!` panics (its message) and continues from its default position.
        _ => {
            let vp = lean_calls::init::data::string::basic::string_pos_bang(s.clone(), p);
            byte_idx(vp.offset()).unwrap_or(0).min(bytes.len())
        }
    };
    let end = bytes[start..]
        .iter()
        .position(|&b| b == b'\n')
        .map_or(bytes.len(), |i| start + i);
    pos_raw(end)
}

/// `stx.getPos?` (not only canonical positions).
fn pos(stx: &Syntax) -> Option<PosRaw> {
    lean_calls::init::prelude::syntax_get_pos_q(stx, false)
        .get()
        .cloned()
}

/// `stx.getTailPos?` (not only canonical positions).
fn tail_pos(stx: &Syntax) -> Option<PosRaw> {
    lean_calls::init::prelude::syntax_get_tail_pos_q(stx, false)
        .get()
        .cloned()
}

/// `mkMissingFieldsHint.mkFieldsHintView? stx`: the positions the hint needs, for user-entered
/// structure instance notation (`none` for synthetic or malformed syntax).
pub fn mk_fields_hint_view_q(stx: &Syntax) -> Option<FieldsHintView> {
    // `stx.getHeadInfo matches .original ..`
    let info = lean_calls::init::prelude::get_head_info(stx);
    if info.as_obj().ctor().map(|c| c.tag()) != Some(0) {
        return None;
    }
    if lean_calls::init::prelude::get_kind(stx.clone())
        != name(&["Lean", "Parser", "Term", "structInst"])
    {
        return None;
    }
    let with_src = arg(&arg(stx, 1), 1);
    // `Syntax.missing` (no fields: a scalar).
    let (leader, has_with) = if with_src.as_obj().unbox() == Some(0) {
        (arg(stx, 0), false)
    } else {
        (with_src, true)
    };
    let fields = lean_calls::init::meta::defs::get_sep_args(&arg(&arg(stx, 2), 0));
    let fields: Vec<Syntax> = fields.iter().cloned().collect();
    let leader_pos = pos(&leader)?;
    let leader_tail_pos = tail_pos(&leader)?;
    let opening_pos = pos(&arg(stx, 0))?;
    let closing_pos = pos(&arg(stx, 5))?;
    let n = fields.len();
    let init_field_pos = fields.first().and_then(pos);
    // `fields[fields.size - 1]?` (natural subtraction: `fields[0]?` when empty)
    let last_field_tail_pos = fields.get(n.saturating_sub(1)).and_then(tail_pos);
    Some(FieldsHintView::mk(
        lean_types::Option::from_option(init_field_pos),
        lean_types::Option::from_option(last_field_tail_pos),
        has_with,
        Nat::from_u64(n as u64),
        opening_pos,
        leader_pos,
        leader_tail_pos,
        closing_pos,
    ))
}

/// Port entries of `StructInstHint`.
pub mod entries {
    use super::*;

    /// `mkMissingFieldsHint.findLineEnd`.
    pub fn find_line_end(s: LString, p: &PosRaw) -> PosRaw {
        super::find_line_end(s, p)
    }

    /// `mkMissingFieldsHint.mkFieldsHintView?`.
    pub fn mk_fields_hint_view_q(stx: Syntax) -> lean_types::Option<FieldsHintView> {
        lean_types::Option::from_option(super::mk_fields_hint_view_q(&stx))
    }

    #[allow(dead_code)]
    fn _o(o: Obj) -> Obj {
        o
    }
}

/// `mkMissingFieldsHint.isSingleLineStyle stx view`: whether the last two fields are
/// comma-separated and on one line, or indented in a way one field per line cannot be.
pub fn is_single_line_style(
    m: &mut lean_types::monad::MetaM<'_>,
    stx: &Syntax,
    view: &FieldsHintView,
) -> Result<bool, lean_types::lean::exception::Exception> {
    use lean_types::lean::data::lsp::basic_aux::PositionApi as _;
    if view.num_fields().to_u64().is_some_and(|n| n < 2) {
        return Ok(false);
    }
    let raw = arg(&arg(stx, 2), 0);
    let n = crate::quot::num_args(&raw);
    // A trailing separator is possible (natural subtraction throughout).
    let sep = n.saturating_sub(2).saturating_sub((n + 1) % 2);
    if lean_calls::init::prelude::get_kind(arg(&raw, sep)) != name(&[","]) {
        return Ok(false);
    }
    let Some(penultimate) = pos(&arg(&raw, sep.saturating_sub(1))) else {
        return Ok(false);
    };
    let last = arg(&raw, sep + 1);
    let Some(last_pos) = pos(&last) else {
        return Ok(false);
    };
    if tail_pos(&last).is_none() {
        return Ok(false);
    }
    let fm = m.inner().ctx().to_cold().file_map().clone();
    let a = lean_calls::lean::data::lsp::utf16::utf8_pos_to_lsp_pos(fm.clone(), &penultimate);
    let b = lean_calls::lean::data::lsp::utf16::utf8_pos_to_lsp_pos(fm, &last_pos);
    Ok(b.line() == a.line() || b.character() < a.character())
}

/// Port entry of `isSingleLineStyle`.
pub mod style_entries {
    use super::*;

    /// `mkMissingFieldsHint.isSingleLineStyle`.
    pub fn is_single_line_style(
        m: &mut lean_types::monad::MetaM<'_>,
        stx: &Syntax,
        view: &FieldsHintView,
    ) -> Result<bool, lean_types::lean::exception::Exception> {
        super::is_single_line_style(m, stx, view)
    }
}
