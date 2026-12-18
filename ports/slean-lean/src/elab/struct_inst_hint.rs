//! Port of Lean v4.37.0's `src/Lean/Elab/StructInstHint.lean` (Copyright Microsoft
//! Corporation, Apache 2.0) on lean-obj's safe API: the syntax inspection behind the "fields
//! missing" hint of structure instances (`mkMissingFieldsHint`'s `where` helpers).

#![forbid(unsafe_code)]

use crate::elab::quot::{arg, name};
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
            let vp =
                slean_init::core_data::init::data::string::basic::string_pos_bang(s.clone(), p);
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
    slean_init::core_data::init::prelude::syntax_get_pos_q(stx, false)
        .get()
        .cloned()
}

/// `stx.getTailPos?` (not only canonical positions).
fn tail_pos(stx: &Syntax) -> Option<PosRaw> {
    slean_init::core_data::init::prelude::syntax_get_tail_pos_q(stx, false)
        .get()
        .cloned()
}

/// `mkMissingFieldsHint.mkFieldsHintView? stx`: the positions the hint needs, for user-entered
/// structure instance notation (`none` for synthetic or malformed syntax).
pub fn mk_fields_hint_view_q(stx: &Syntax) -> Option<FieldsHintView> {
    // `stx.getHeadInfo matches .original ..`
    let info = slean_init::core_data::init::prelude::syntax_get_head_info(stx);
    if info.as_obj().ctor().map(|c| c.tag()) != Some(0) {
        return None;
    }
    if slean_init::core_data::init::prelude::syntax_get_kind(stx.clone())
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
    let fields =
        slean_init::core_data::init::meta::defs::syntax_get_sep_args(&arg(&arg(stx, 2), 0));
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
    #[lean_obj::lean_export(
        "_private.Lean.Elab.StructInstHint.0.Lean.Elab.Term.StructInst.mkMissingFieldsHint.findLineEnd",
        boxed
    )]
    pub fn find_line_end(s: LString, p: &PosRaw) -> PosRaw {
        super::find_line_end(s, p)
    }

    /// `mkMissingFieldsHint.mkFieldsHintView?`.
    #[lean_obj::lean_export(
        "_private.Lean.Elab.StructInstHint.0.Lean.Elab.Term.StructInst.mkMissingFieldsHint.mkFieldsHintView?"
    )]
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
    let n = crate::elab::quot::num_args(&raw);
    // A trailing separator is possible (natural subtraction throughout).
    let sep = n.saturating_sub(2).saturating_sub((n + 1) % 2);
    if slean_init::core_data::init::prelude::syntax_get_kind(arg(&raw, sep)) != name(&[","]) {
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
    let a = crate::data::data::lsp_utf16::utf8_pos_to_lsp_pos(fm.clone(), &penultimate);
    let b = crate::data::data::lsp_utf16::utf8_pos_to_lsp_pos(fm, &last_pos);
    Ok(b.line() == a.line() || b.character() < a.character())
}

/// Port entry of `isSingleLineStyle`.
pub mod style_entries {
    use super::*;

    /// `mkMissingFieldsHint.isSingleLineStyle`.
    #[lean_obj::lean_export("_private.Lean.Elab.StructInstHint.0.Lean.Elab.Term.StructInst.mkMissingFieldsHint.isSingleLineStyle", boxed, red_arg(x0 borrowed, x1 borrowed, x4 borrowed, void), red_arg_boxed)]
    pub fn is_single_line_style(
        m: &mut lean_types::monad::MetaM<'_>,
        stx: &Syntax,
        view: &FieldsHintView,
    ) -> Result<bool, lean_types::lean::exception::Exception> {
        super::is_single_line_style(m, stx, view)
    }
}

// ----- `mkMissingFieldsHint`

lean_obj::import! {
    pap fn code_action_title_pap() -> lean_obj::closure::Closure = "l_Lean_Elab_Term_StructInst_mkMissingFieldsHint___lam__0___boxed" / 1;
}

/// `String.Pos.Raw.next s p`: past the character at `p` (one byte past the end).
fn raw_next(s: &str, p: &PosRaw) -> PosRaw {
    let i = byte_idx(p).unwrap_or(usize::MAX);
    let n = s
        .get(i..)
        .and_then(|t| t.chars().next())
        .map_or(1, char::len_utf8);
    pos_raw(i.saturating_add(n))
}

/// `String.Pos.Raw.isValid s p`: `p` is a character boundary of `s` (its end included).
fn raw_is_valid(s: &str, p: &PosRaw) -> bool {
    byte_idx(p).is_some_and(|i| i <= s.len() && s.is_char_boundary(i))
}

/// The column of `p` (`(fileMap.utf8PosToLspPos p).character`).
fn col(fm: &lean_types::lean::data::position::FileMap, p: &PosRaw) -> usize {
    use lean_types::lean::data::lsp::basic_aux::PositionApi as _;
    let lsp = crate::data::data::lsp_utf16::utf8_pos_to_lsp_pos(fm.clone(), p);
    lsp.character().to_u64().map_or(usize::MAX, |n| n as usize)
}

/// The line of `p`.
fn line_of(fm: &lean_types::lean::data::position::FileMap, p: &PosRaw) -> usize {
    use lean_types::lean::data::lsp::basic_aux::PositionApi as _;
    let lsp = crate::data::data::lsp_utf16::utf8_pos_to_lsp_pos(fm.clone(), p);
    lsp.line().to_u64().map_or(usize::MAX, |n| n as usize)
}

/// `Lean.Elab.Term.StructInst.mkMissingFieldsHint fields stx`: a "Add missing fields:" hint
/// whose suggestion inserts `f := v` for each missing field, laid out in the instance's style
/// (single line, or one per line at the fields' indentation).
#[lean_obj::lean_export("Lean.Elab.Term.StructInst.mkMissingFieldsHint", boxed)]
pub fn mk_missing_fields_hint(
    m: &mut lean_types::monad::MetaM<'_>,
    fields: lean_obj::LArray<
        lean_types::Prod<
            lean_types::init::prelude::Name,
            lean_types::Option<lean_types::lean::expr::Expr>,
        >,
    >,
    stx: Syntax,
) -> Result<lean_types::lean::message::MessageData, lean_types::lean::exception::Exception> {
    let fields = fields.into_obj();
    use lean_types::init::data::format::basic::Format;
    use lean_types::lean::elab::struct_inst_hint::FieldsHintViewApi as _;
    let Some(view) = mk_fields_hint_view_q(&stx) else {
        return Ok(crate::lean_globals::lean::message::NIL.get().clone());
    };
    let size = lean_obj::LArray::<lean_obj::Obj>::cast_ref(&fields).len();
    let new_fields = map_fields(m, size, 0, fields)?;
    let single = is_single_line_style(m, &stx, &view)?;
    let text = if single {
        let acc = fold_single_line(&new_fields, 0, new_fields.len(), Format::nil());
        // `.group (behavior := .fill)`.
        Format::group(
            acc,
            lean_types::init::data::format::basic::FlattenBehavior::Fill,
        )
    } else {
        let list = lean_types::List::from_vec(new_fields.iter().cloned().collect());
        join_sep(list, Format::line())
    };
    let fm = m.inner().ctx().to_cold().file_map().clone();
    let indent = match view.init_field_pos_q().get() {
        Some(p) => col(&fm, p),
        None => col(&fm, view.opening_pos()).min(col(&fm, view.closing_pos())) + 2,
    };
    let leader_line = line_of(&fm, view.leader_pos());
    let closing_line = line_of(&fm, view.closing_pos());
    let separated = leader_line < closing_line;
    let intervening: Option<PosRaw> = if closing_line <= leader_line + 1 {
        None
    } else {
        let src = lean_types::lean::data::position::FileMapApi::source(&fm).clone();
        let leader_line_end = find_line_end(src.clone(), view.leader_tail_pos());
        let indent_pos = next_n(
            &src,
            lean_obj::Nat::from_u64(indent as u64 + 1),
            leader_line_end.clone(),
        );
        let after = raw_next(src.as_str(), &leader_line_end);
        let intervening_end = find_line_end(src.clone(), &after);
        // `Substring.Raw.mk src leaderTailPos interveningEnd`, as a slice (`get!`).
        let (start, stop) = (view.leader_tail_pos().clone(), intervening_end.clone());
        let valid = raw_is_valid(src.as_str(), &start)
            && raw_is_valid(src.as_str(), &stop)
            && byte_idx(&start) <= byte_idx(&stop);
        let slice = if valid {
            lean_obj::Obj::new_ctor(
                0,
                [src.clone().into_obj(), start.into_obj(), stop.into_obj()],
                0,
            )
            .finish()
        } else {
            panic_slice(slean_init::system::init::util::mk_panic_message_with_decl(
                &lean_obj::LString::new("Init.Data.Option.BasicAux"),
                &lean_obj::LString::new("Option.get!"),
                lean_obj::Nat::from_u64(22),
                lean_obj::Nat::from_u64(14),
                &lean_obj::LString::new("value is none"),
            ))
        };
        let c = slice.ctor().expect("a slice").clone();
        let len = lean_obj::Nat::cast_ref(c.field(2))
            .to_u64()
            .unwrap_or(0)
            .saturating_sub(lean_obj::Nat::cast_ref(c.field(1)).to_u64().unwrap_or(0));
        let skipped = skip_whitespace(&slice, lean_obj::Nat::from_u64(0));
        if skipped.to_u64() == Some(len) {
            Some(if byte_idx(&indent_pos) <= byte_idx(&intervening_end) {
                indent_pos
            } else {
                intervening_end
            })
        } else {
            None
        }
    };
    let (pre, post) = if single {
        (Format::nil(), Format::nil())
    } else if view.num_fields().to_u64() != Some(0) || (view.has_with() && !separated) {
        (Format::line(), Format::nil())
    } else if !separated {
        (
            Format::text(lean_obj::LString::new(" ")),
            Format::text(lean_obj::LString::new(" ")),
        )
    } else {
        match &intervening {
            None => (Format::line(), Format::nil()),
            Some(p) => {
                let n = indent.saturating_sub(col(&fm, p));
                (
                    Format::text(lean_obj::LString::new(&" ".repeat(n))),
                    Format::nil(),
                )
            }
        }
    };
    let text = Format::append(Format::append(pre, text), post);
    let ins = match view.last_field_tail_pos_q().get() {
        Some(p) => p.clone(),
        None => intervening.unwrap_or_else(|| view.leader_tail_pos().clone()),
    };
    let opts = crate::env::core_m_ops::checked_options(m.inner().ctx());
    let width = crate::meta::try_this::exports::get_input_width(&opts);
    let s = slean_init::core_data::init::data::format::basic::pretty(
        text,
        &width,
        lean_obj::Nat::from_u64(indent as u64),
        lean_obj::Nat::from_u64(col(&fm, &ins) as u64),
    );
    let sugg = lean_types::lean::meta::try_this::Suggestion::mk(
        lean_types::lean::meta::try_this::SuggestionText::string(s),
        lean_types::Option::none(),
        lean_types::Option::none(),
        lean_types::Option::none(),
        lean_types::Option::none(),
        lean_types::Option::some(code_action_title_pap().into_obj()),
    );
    let range = lean_types::lean::syntax::Range::mk(ins.clone(), ins);
    let span = crate::data::vocab::syntax::of_range(range, true);
    let hint = lean_types::lean::meta::hint::Suggestion::mk(
        sugg,
        lean_types::Option::some(span),
        lean_types::Option::none(),
        lean_types::lean::meta::hint::DiffGranularity::Auto,
    );
    crate::meta::hint::exports::message_data_hint(
        m.inner_mut(),
        crate::data::vocab::message_format::string_to_message_data_port(lean_obj::LString::new(
            "Add missing fields:",
        )),
        &lean_obj::LArray::from_vec(vec![hint]),
        lean_types::Option::none(),
        lean_types::Option::none(),
        false,
    )
}

/// `mkMissingFieldsHint._lam_0`: the code action's title.
#[lean_obj::lean_export("Lean.Elab.Term.StructInst.mkMissingFieldsHint._lam_0", boxed)]
pub fn code_action_title(_s: &lean_obj::Obj) -> lean_obj::LString {
    lean_obj::LString::new("Add missing fields")
}

// ----- `mkMissingFieldsHint`'s helpers in Rust (no compiled specializations)

/// `(n).fold (init := p) fun _ _ p => p.next s`.
fn next_n(s: &lean_obj::LString, n: lean_obj::Nat, p: PosRaw) -> PosRaw {
    let k = n.to_u64().unwrap_or(u64::MAX);
    let mut p = p;
    for _ in 0..k {
        p = raw_next(s.as_str(), &p);
    }
    p
}

/// `slice.skipWhile Char.isWhitespace` from the slice's start: the byte offset (from the
/// slice's start) of its first non-whitespace character, or its length.
fn skip_whitespace(slice: &lean_obj::Obj, _from: lean_obj::Nat) -> lean_obj::Nat {
    let c = slice.ctor().expect("a slice");
    let s = LString::cast_ref(c.field(0)).as_str();
    let start = Nat::cast_ref(c.field(1)).to_u64().unwrap_or(0) as usize;
    let stop = Nat::cast_ref(c.field(2)).to_u64().unwrap_or(0) as usize;
    let text = s.get(start..stop).unwrap_or("");
    // `Char.isWhitespace`: space, tab, carriage return, newline.
    let n: usize = text
        .chars()
        .take_while(|ch| matches!(ch, ' ' | '\t' | '\r' | '\n'))
        .map(char::len_utf8)
        .sum();
    Nat::from_u64(n as u64)
}

/// `Format.joinSep fields sep`: the texts separated by `sep`.
fn join_sep(
    fields: lean_types::List<lean_obj::LString>,
    sep: lean_types::init::data::format::basic::Format,
) -> lean_types::init::data::format::basic::Format {
    use lean_types::containers::ListApi as _;
    use lean_types::init::data::format::basic::Format;
    let mut it = fields.iter();
    let Some(first) = it.next() else {
        return Format::nil();
    };
    let mut acc = Format::text(first.clone());
    for f in it {
        acc = Format::append(Format::append(acc, sep.clone()), Format::text(f.clone()));
    }
    acc
}

/// `fields.foldl (init := nil) fun acc s => acc ++ "," ++ .line ++ format s` over `[start, stop)`.
fn fold_single_line(
    fields: &lean_obj::LArray<lean_obj::LString>,
    start: usize,
    stop: usize,
    init: lean_types::init::data::format::basic::Format,
) -> lean_types::init::data::format::basic::Format {
    use lean_types::init::data::format::basic::Format;
    let mut acc = init;
    for f in fields.iter().skip(start).take(stop.saturating_sub(start)) {
        let comma = Format::append(acc, Format::text(LString::new(",")));
        acc = Format::append(
            Format::append(comma, Format::line()),
            Format::text(f.clone()),
        );
    }
    acc
}

/// `panic msg` with `String.Slice`'s default (`"".toSlice`).
fn panic_slice(msg: lean_obj::LString) -> lean_obj::Obj {
    let default = Obj::new_ctor(
        0,
        [
            LString::new("").into_obj(),
            Nat::from_u64(0).into_obj(),
            Nat::from_u64(0).into_obj(),
        ],
        0,
    )
    .finish();
    let inst = <lean_types::init::prelude::Inhabited<Obj> as Value>::from_obj(default);
    lean_types::externs::init::prelude::panic_core(&inst, msg)
}

/// `newFields`: each `fieldName := value`, the value delaborated (with `pp.mvars` off) and
/// pretty-printed as a term, or `_`.
fn map_fields(
    m: &mut lean_types::monad::MetaM<'_>,
    _size: usize,
    _start: usize,
    fields: lean_obj::Obj,
) -> Result<lean_obj::LArray<lean_obj::LString>, lean_types::lean::exception::Exception> {
    let fields = lean_obj::LArray::<Obj>::from_obj(fields);
    let mut out = Vec::new();
    for p in fields.iter() {
        let c = p.ctor().expect("a pair");
        let field_name = <lean_types::init::prelude::Name as Value>::from_obj(c.field(0).clone());
        let value = match c.field(1).ctor() {
            Some(v) => {
                let val = <lean_types::lean::expr::Expr as Value>::from_obj(v.field(0).clone());
                // `withOptions (pp.mvars.set · false)` (a violation report when recording deps).
                let recording =
                    lean_types::lean::core_m::ContextApi::is_recording_deps(m.inner().ctx());
                let stx = crate::meta::synth_instance::with_options_unrestricted_meta(
                    m,
                    move |opts| {
                        if recording {
                            crate::env::globals::core_report_violation(opts)
                        } else {
                            crate::data::data::options::set_bool(
                                opts,
                                name(&["pp", "mvars"]),
                                false,
                            )
                        }
                    },
                    &|m| {
                        let empty = <lean_types::lean_std::data::tree_map::basic::TreeMap<
                            Nat,
                            lean_types::lean::data::options::Options,
                        > as Value>::from_obj(Obj::boxed(1));
                        crate::pp::delab_basic::entries7::delab_at_meta(m, val.clone(), empty)
                    },
                )?;
                let stx = <Syntax as Value>::from_obj(stx.into_obj());
                let fmt = crate::pp::pretty_printer::entries2::pp_category(
                    m.inner_mut(),
                    name(&["term"]),
                    stx,
                )?;
                let width = slean_init::lean_globals::init::data::format::basic::DEF_WIDTH
                    .get()
                    .clone();
                slean_init::core_data::init::data::format::basic::pretty(
                    fmt,
                    &width,
                    Nat::from_u64(0),
                    Nat::from_u64(0),
                )
            }
            None => LString::new("_"),
        };
        let n =
            slean_init::core_data::init::data::to_string::name::name_to_string(field_name, true);
        out.push(LString::new(&format!(
            "{} := {}",
            n.as_str(),
            value.as_str()
        )));
    }
    Ok(lean_obj::LArray::from_vec(out))
}

/// This module's closed constants (spec 016): compiled Rust, each computed once, on first
/// use, and kept persistent.
pub mod lean_consts {
    use lean_obj::cst::boxed;
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Elab.Term.StructInst.mkMissingFieldsHint._boxed_const_1", module = "Lean.Elab.StructInstHint")] pub c_l_lean_elab_term_structinst_mkmissingfieldshint_boxed_const_1 "Lean.Elab.Term.StructInst.mkMissingFieldsHint._boxed_const_1" = { let x_1 = 32u32; boxed(x_1 as usize) } }
}
