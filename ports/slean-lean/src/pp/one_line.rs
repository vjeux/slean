//! `OneLine`'s `MonadPrettyFormat` instance of Lean v4.36.0's
//! `src/Lean/PrettyPrinter/Formatter.lean` (Copyright Microsoft Corporation, Apache 2.0): its
//! lambdas ported (`EStateM Unit State`: a state in, an `EStateM.Result` out), the instance the
//! closures of their exported symbols, built once (spec 002 FR16) as the compiled closed terms build
//! it (elab-decl: the module whole; `OneLine.pretty` is runtime's).

use lean_obj::closure::Closure;
use lean_obj::{LString, Nat, Obj, Value};
use lean_types::init::data::format::basic::{Format, FormatApi as _};
use lean_types::lean::pretty_printer::formatter::{OneLineState, OneLineStateApi as _};
use lean_types::{List, ListApi as _, OptionApi as _, Prod, ProdApi as _};

/// `EStateM.Result.ok a s`.
fn ok(a: Obj, s: OneLineState) -> Obj {
    Obj::new_ctor(0, [a, s.into_obj()], 0).finish()
}

/// `EStateM.Result.error () s`.
fn throw_unit(s: OneLineState) -> Obj {
    Obj::new_ctor(1, [Obj::boxed(0), s.into_obj()], 0).finish()
}

/// `continuation`, as a `Format`.
fn continuation_text() -> Format {
    Format::text(crate::pp::formatter::entries_or_else::one_line_continuation())
}

/// Port entries of the instance's lambdas.
pub mod lam_entries {
    use super::*;

    /// `instMonadPrettyFormatM._lam_0`: the step of `s.find '\n'`'s loop from byte `pos` (to
    /// `stop`): `dflt` at the end, `some pos` at a newline, else the recursion `rec` at the next
    /// character.
    #[lean_obj::lean_export("Lean.PrettyPrinter.OneLine.instMonadPrettyFormatM._lam_0", erased = [5], boxed)]
    pub fn find_newline_step(stop: &Obj, s: &Obj, x3: Obj, pos: Obj, dflt: &Obj, rec: Obj) -> Obj {
        let stop = Nat::cast_ref(stop);
        let pos = Nat::from_obj(pos);
        if &pos == stop {
            return dflt.clone();
        }
        let s = LString::cast_ref(s);
        let i = pos.to_small().unwrap_or(usize::MAX);
        let rest = s.as_str().get(i..).unwrap_or("");
        match rest.chars().next() {
            Some('\n') => lean_types::Option::<Nat>::some(pos).into_obj(),
            c => {
                let next = Nat::from_u64((i + c.map_or(1, |c| c.len_utf8())) as u64);
                Closure::from_obj(rec).into_apply4(
                    next.into_obj(),
                    x3,
                    Obj::boxed(0),
                    Obj::boxed(0),
                )
            }
        }
    }

    /// `pushOutput s` (`_lam_1`): at a newline, the line's text up to it (trailing whitespace
    /// trimmed) and the continuation, then `throw ()`; otherwise `s` appended and the column moved
    /// by its length.
    #[lean_obj::lean_export("Lean.PrettyPrinter.OneLine.instMonadPrettyFormatM._lam_1")]
    pub fn push_output(s: Obj, st: Obj) -> Obj {
        let s = LString::from_obj(s);
        let st = OneLineState::from_obj(st);
        let text = s.as_str();
        match text.find('\n') {
            Some(i) => {
                let head = text[..i].trim_end_matches([' ', '\t', '\r', '\n']);
                let piece = Format::text(LString::new(&format!(
                    "{head}{}",
                    crate::pp::formatter::entries_or_else::one_line_continuation().as_str()
                )));
                let line = Format::append(st.line().clone(), piece);
                throw_unit(st.with_line(line))
            }
            None => {
                let len = text.chars().count() as u64;
                let line = Format::append(st.line().clone(), Format::text(s.clone()));
                let column = st.column().add(&Nat::from_u64(len));
                ok(Obj::boxed(0), st.with_line(line).with_column(column))
            }
        }
    }

    /// `pushNewline _` (`_lam_2`): the continuation appended, then `throw ()`.
    #[lean_obj::lean_export("Lean.PrettyPrinter.OneLine.instMonadPrettyFormatM._lam_2", boxed)]
    pub fn push_newline(_indent: &Obj, st: Obj) -> Obj {
        let st = OneLineState::from_obj(st);
        let line = Format::append(st.line().clone(), continuation_text());
        throw_unit(st.with_line(line))
    }

    /// `currColumn`'s continuation (`_lam_3`): the read state's column.
    #[lean_obj::lean_export("Lean.PrettyPrinter.OneLine.instMonadPrettyFormatM._lam_3", boxed)]
    pub fn curr_column_k(read: &Obj, st: Obj) -> Obj {
        let read = OneLineState::cast_ref(read);
        ok(read.column().clone().into_obj(), OneLineState::from_obj(st))
    }

    /// `startTag tag` (`_lam_4`): a new line, the current one pushed with the tag.
    #[lean_obj::lean_export("Lean.PrettyPrinter.OneLine.instMonadPrettyFormatM._lam_4")]
    pub fn start_tag(tag: Obj, st: Obj) -> Obj {
        let st = OneLineState::from_obj(st);
        let pushed = List::cons(
            Prod::<Nat, Format>::new(Nat::from_obj(tag), st.line().clone()),
            st.tags().clone(),
        );
        ok(Obj::boxed(0), st.with_line(Format::nil()).with_tags(pushed))
    }

    /// `endTags`'s fold step (`_lam_5`): `line'.append (acc.tag t)`.
    #[lean_obj::lean_export("Lean.PrettyPrinter.OneLine.instMonadPrettyFormatM._lam_5")]
    pub fn end_tags_step(acc: Obj, entry: Obj) -> Obj {
        let entry = Prod::<Nat, Format>::from_obj(entry);
        let tagged = Format::tag(entry.fst().clone(), Format::from_obj(acc));
        Format::append(entry.snd().clone(), tagged).into_obj()
    }

    /// `endTags num` (`_lam_6`): the `num` innermost tags closed over the line (`f` the fold step),
    /// and dropped.
    #[lean_obj::lean_export("Lean.PrettyPrinter.OneLine.instMonadPrettyFormatM._lam_6")]
    pub fn end_tags(f: Obj, num: Obj, st: Obj) -> Obj {
        let st = OneLineState::from_obj(st);
        let num = Nat::from_obj(num).to_small().unwrap_or(usize::MAX);
        let tags: Vec<Obj> = st.tags().iter().map(|t| t.clone().into_obj()).collect();
        let f = Closure::cast_ref(&f);
        let acc = tags
            .iter()
            .take(num)
            .fold(st.line().clone().into_obj(), |acc, t| {
                f.apply2(acc, t.clone())
            });
        let rest = List::from_vec(
            tags.into_iter()
                .skip(num)
                .map(Prod::<Nat, Format>::from_obj)
                .collect(),
        );
        ok(
            Obj::boxed(0),
            st.with_line(Format::from_obj(acc)).with_tags(rest),
        )
    }
}

lean_obj::import! {
    pap fn push_output_pap() -> Closure =
        "l_Lean_PrettyPrinter_OneLine_instMonadPrettyFormatM___lam__1" / 2;
    pap fn push_newline_pap() -> Closure =
        "l_Lean_PrettyPrinter_OneLine_instMonadPrettyFormatM___lam__2___boxed" / 2;
    pap fn curr_column_k_pap() -> Closure =
        "l_Lean_PrettyPrinter_OneLine_instMonadPrettyFormatM___lam__3___boxed" / 2;
    pap fn start_tag_pap() -> Closure =
        "l_Lean_PrettyPrinter_OneLine_instMonadPrettyFormatM___lam__4" / 2;
    pap fn end_tags_step_pap() -> Closure =
        "l_Lean_PrettyPrinter_OneLine_instMonadPrettyFormatM___lam__5" / 2;
    pap fn end_tags_pap(f: Obj) -> Closure =
        "l_Lean_PrettyPrinter_OneLine_instMonadPrettyFormatM___lam__6" / 3;
    pap fn e_state_m_get_pap(e: Obj, s: Obj) -> Closure = "l_EStateM_get" / 3;
    pap fn e_state_m_bind_pap(e: Obj, s: Obj, a: Obj, b: Obj, x: Obj, f: Obj) -> Closure =
        "l_EStateM_bind" / 7;
}

static INSTANCE: lean_obj::LeanLazy<Obj> = lean_obj::LeanLazy::new(|| {
    let e = || Obj::boxed(0);
    let get = e_state_m_get_pap(e(), e()).into_obj();
    let curr_column =
        e_state_m_bind_pap(e(), e(), e(), e(), get, curr_column_k_pap().into_obj()).into_obj();
    Obj::new_ctor(
        0,
        [
            push_output_pap().into_obj(),
            push_newline_pap().into_obj(),
            curr_column,
            start_tag_pap().into_obj(),
            end_tags_pap(end_tags_step_pap().into_obj()).into_obj(),
        ],
        0,
    )
    .finish()
});

/// `OneLine.instMonadPrettyFormatM`: `pushOutput`, `pushNewline`, `currColumn` (`get` bound to
/// the column), `startTag`, `endTags`.
#[lean_obj::lean_export(
    "Lean.PrettyPrinter.OneLine.instMonadPrettyFormatM",
    module = "Lean.PrettyPrinter.Formatter"
)]
pub fn inst_monad_pretty_format_m() -> Obj {
    INSTANCE.get().clone()
}
