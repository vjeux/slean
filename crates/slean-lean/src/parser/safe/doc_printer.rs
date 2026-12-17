//! Port of the Verso printer of Lean v4.36.0's `src/Lean/DocString/Formatter.lean` (Copyright Lean
//! FRO, LLC, Apache 2.0): `versoSyntaxToString'` and its helpers, which print Verso syntax back to
//! source text (the docstring formatter and `versoDocumentToString`).

#![forbid(unsafe_code)]

use super::doc_formatter::{code_string, reindented, text_string, trailing_line_endings};
use super::view::*;
use lean_obj::{LArray, LString, Nat, Obj, Value};
use lean_types::init::prelude::{Syntax, SyntaxView, TSyntax, TSyntaxApi};
use lean_types::lean::doc_string::types::MathMode;
use lean_types::lean::doc_string::view::*;
use lean_types::prelude::*;

fn arr(o: &Obj) -> Vec<Syntax> {
    LArray::<Syntax>::cast_ref(o).iter().cloned().collect()
}

fn s(l: LString) -> String {
    l.as_str().to_owned()
}

fn is_ws(c: char) -> bool {
    matches!(c, ' ' | '\t' | '\r' | '\n')
}

fn verso_text(t: &TSyntax) -> String {
    s(crate::parser::safe::doc_syntax::entries::get_verso_text(t))
}

fn stx_to_string(stx: &Syntax) -> String {
    let f = slean_init::core_data::init::data::format::syntax::syntax_format_stx(
        stx.clone(),
        lean_types::Option::none(),
        false,
    );
    let w = slean_init::lean_globals::init::data::format::basic::DEF_WIDTH.get();
    s(slean_init::core_data::init::data::format::basic::pretty(
        f,
        w,
        Nat::small(0),
        Nat::small(0),
    ))
}

/// `atomString`.
pub fn atom_string(stx: &Syntax) -> String {
    match stx.view() {
        SyntaxView::Node { args, .. } if args.len() == 1 => {
            atom_string(args.iter().next().unwrap())
        }
        SyntaxView::Atom { val, .. } => val.as_str().to_owned(),
        _ => format!("NON-ATOM {}", stx_to_string(stx)),
    }
}

/// `identString`.
pub fn ident_string(stx: &Syntax) -> String {
    match stx.view() {
        SyntaxView::Node { args, .. } if args.len() == 1 => {
            ident_string(args.iter().next().unwrap())
        }
        SyntaxView::Ident { val, .. } => s(
            slean_init::core_data::init::data::to_string::name::name_to_string(
                slean_init::core_data::init::prelude::name_erase_macro_scopes(val),
                true,
            ),
        ),
        _ => format!("NON-IDENT {}", stx_to_string(stx)),
    }
}

/// `emphRun char inls`.
pub fn emph_run(ch: char, inls: &[Syntax]) -> usize {
    fn depth(ch: char, inls: &[Syntax]) -> usize {
        inls.iter().fold(0, |best, inl| {
            match inline_view_of(inl).as_ref().map(|v| v.view()) {
                Some(InlineViewView::Emph { view_ }) => {
                    best.max(usize::from(ch == '_') + depth(ch, &arr(view_.content())))
                }
                Some(InlineViewView::Bold { view_ }) => {
                    best.max(usize::from(ch == '*') + depth(ch, &arr(view_.content())))
                }
                Some(InlineViewView::Link { view_ }) => best.max(depth(ch, &arr(view_.content()))),
                Some(InlineViewView::Role { view_ }) => best.max(depth(ch, &arr(view_.content()))),
                _ => best,
            }
        })
    }
    1 + depth(ch, inls)
}

/// `directiveRun blks`.
pub fn directive_run(blks: &[Syntax]) -> usize {
    fn deepest(blks: &[Syntax]) -> usize {
        blks.iter().fold(0, |best, blk| {
            match block_view_of(blk).as_ref().map(|v| v.view()) {
                Some(BlockViewView::Directive { view_ }) => {
                    best.max(3.max(deepest(&arr(view_.content()))) + 1)
                }
                Some(BlockViewView::Blockquote { view_ }) => {
                    best.max(deepest(&arr(view_.content())))
                }
                Some(BlockViewView::Ul { view_ }) => view_
                    .items()
                    .iter()
                    .fold(best, |b, item| b.max(deepest(&arr(item.contents())))),
                Some(BlockViewView::Ol { view_ }) => view_
                    .items()
                    .iter()
                    .fold(best, |b, item| b.max(deepest(&arr(item.contents())))),
                Some(BlockViewView::Dl { view_ }) => view_
                    .items()
                    .iter()
                    .fold(best, |b, item| b.max(deepest(&arr(item.desc())))),
                _ => best,
            }
        })
    }
    3.max(deepest(blks))
}

/// `printsBlank inl`.
pub fn prints_blank(inl: &Syntax) -> bool {
    if linebreak_view_of(inl).is_some() {
        true
    } else if let Some(t) = text_view_of(inl) {
        text_string(true, &verso_text(t.content()))
            .chars()
            .all(is_ws)
    } else {
        false
    }
}

/// `needsLineStart stx`.
pub fn needs_line_start(stx: &Syntax) -> bool {
    matches!(
        block_view_of(stx).as_ref().map(|v| v.view()),
        Some(
            BlockViewView::Header { .. }
                | BlockViewView::LinkRef { .. }
                | BlockViewView::FootnoteRef { .. }
                | BlockViewView::Metadata { .. }
        )
    )
}

/// `blankInline inl`.
pub fn blank_inline(inl: &Syntax) -> bool {
    if linebreak_view_of(inl).is_some() {
        true
    } else if let Some(t) = text_view_of(inl) {
        s(crate::parser::safe::doc_syntax::entries::get_verso_text_source(t.content()))
            .chars()
            .all(is_ws)
    } else {
        false
    }
}

/// `blankParagraph stx`.
pub fn blank_paragraph(stx: &Syntax) -> bool {
    match para_view_of(stx) {
        Some(p) => arr(p.content()).iter().all(blank_inline),
        None => false,
    }
}

/// `isLinebreak stx`.
pub fn is_linebreak(stx: &Syntax) -> bool {
    linebreak_view_of(stx).is_some()
}

/// `selfDelimiting? inls`.
pub fn self_delimiting(inls: &[Syntax]) -> Option<Syntax> {
    if inls.len() != 1 {
        return None;
    }
    let inl = &inls[0];
    match inline_view_of(inl).as_ref().map(|v| v.view()) {
        Some(
            InlineViewView::Emph { .. }
            | InlineViewView::Bold { .. }
            | InlineViewView::Code { .. }
            | InlineViewView::Math { .. }
            | InlineViewView::Image { .. }
            | InlineViewView::Role { .. },
        ) => Some(inl.clone()),
        _ => None,
    }
}

fn target_closer(t: &LinkTargetView) -> char {
    match t.view() {
        LinkTargetViewView::Url { .. } => ')',
        _ => ']',
    }
}

/// `closerChar inl`.
pub fn closer_char(inl: &Syntax) -> Option<char> {
    match inline_view_of(inl).as_ref().map(|v| v.view()) {
        Some(InlineViewView::Emph { .. }) => Some('_'),
        Some(InlineViewView::Bold { .. }) => Some('*'),
        Some(InlineViewView::Code { .. }) | Some(InlineViewView::Math { .. }) => Some('`'),
        Some(InlineViewView::Link { view_ }) => Some(target_closer(view_.target())),
        Some(InlineViewView::Image { view_ }) => Some(target_closer(view_.target())),
        Some(InlineViewView::Footnote { .. }) => Some(']'),
        Some(InlineViewView::Role { view_ }) => match self_delimiting(&arr(view_.content())) {
            Some(i) => closer_char(&i),
            None => Some(']'),
        },
        _ => None,
    }
}

/// `openerChar stx`.
pub fn opener_char(stx: &Syntax) -> Option<char> {
    match inline_view_of(stx).as_ref().map(|v| v.view()) {
        Some(InlineViewView::Emph { .. }) => Some('_'),
        Some(InlineViewView::Bold { .. }) => Some('*'),
        Some(InlineViewView::Code { .. }) => Some('`'),
        Some(InlineViewView::Math { .. }) => Some('$'),
        _ => None,
    }
}

/// `runsInto inl next?`.
pub fn runs_into(inl: &Syntax, next: Option<&Syntax>) -> bool {
    match (closer_char(inl), next.and_then(opener_char)) {
        (Some(a), Some(b)) => a == b,
        _ => false,
    }
}

/// `mergesInto inl next?`.
pub fn merges_into(inl: &Syntax, next: Option<&Syntax>) -> bool {
    matches!(
        (closer_char(inl), next.and_then(opener_char)),
        (Some('`'), Some('`'))
    )
}

/// `leadingSpace inls`.
pub fn leading_space(inls: &[Syntax]) -> bool {
    match inls.first().and_then(text_view_of) {
        Some(t) => verso_text(t.content()).starts_with(' '),
        None => false,
    }
}

/// `ListKind`.
#[derive(Clone, Copy, PartialEq, Eq)]
pub enum ListKind {
    Ordered,
    Unordered,
}

/// `MarkerChoice`.
#[derive(Clone, Copy)]
pub struct MarkerChoice {
    pub(crate) kind: ListKind,
    pub(crate) alternate: bool,
}

/// `listKind? stx`.
pub fn list_kind(stx: &Syntax) -> Option<ListKind> {
    match block_view_of(stx).as_ref().map(|v| v.view()) {
        Some(BlockViewView::Ul { .. }) => Some(ListKind::Unordered),
        Some(BlockViewView::Ol { .. }) => Some(ListKind::Ordered),
        _ => None,
    }
}

/// `markerFor prev? stx`.
pub fn marker_for(prev: Option<MarkerChoice>, stx: &Syntax) -> Option<MarkerChoice> {
    let kind = list_kind(stx)?;
    let alternate = match prev {
        Some(p) => kind == p.kind && !p.alternate,
        None => false,
    };
    Some(MarkerChoice { kind, alternate })
}

const ZWSP: &str = "\u{200B}";

/// `VersoStringM`'s state, with the indentation read from its reader passed along.
struct Printer {
    out: String,
}

impl Printer {
    fn out(&mut self, s: &str) {
        self.out.push_str(s);
    }

    /// `startBlock`.
    fn start_block(&mut self, i: usize) {
        if self.out.ends_with('\n') {
            self.out.push_str(&" ".repeat(i));
        }
    }

    /// `endBlock`.
    fn end_block(&mut self) {
        let n = 2usize.saturating_sub(trailing_line_endings(&self.out));
        self.out.push_str(&"\n".repeat(n));
    }

    /// `linkTargetToString`.
    fn link_target(&mut self, t: &LinkTargetView) {
        match t.view() {
            LinkTargetViewView::Ref { name, .. } => {
                self.out("[");
                self.out(&s(
                    crate::parser::safe::doc_syntax::entries::get_verso_ref_name(name),
                ));
                self.out("]");
            }
            LinkTargetViewView::Url { url, .. } => {
                self.out("(");
                let u = crate::parser::safe::doc_syntax::entries::get_verso_link_url(url);
                self.out(&s(
                    crate::parser::safe::doc_syntax::entries::escape_verso_link_url(&u),
                ));
                self.out(")");
            }
        }
    }

    fn args(&mut self, args: &Obj, i: usize) {
        for a in arr(args) {
            self.out(" ");
            self.go(&a, None, false, false, i);
        }
    }

    /// `versoSyntaxToString'.seq`.
    fn seq(&mut self, stxs: &[Syntax], line_start: bool, i: usize) {
        let stxs: Vec<Syntax> = stxs
            .iter()
            .filter(|s| !blank_paragraph(s))
            .cloned()
            .collect();
        let mut at_line_start = line_start;
        let mut prev: Option<MarkerChoice> = None;
        for (k, stx) in stxs.iter().enumerate() {
            let choice = marker_for(prev, stx);
            let next = stxs.get(k + 1);
            self.go(
                stx,
                next,
                at_line_start,
                choice.is_some_and(|c| c.alternate),
                i,
            );
            if let Some(next) = next {
                let is_role = role_view_of(stx).is_some();
                if !is_role && merges_into(stx, Some(next)) {
                    self.out(ZWSP);
                }
            }
            at_line_start = is_linebreak(stx);
            prev = choice;
        }
    }

    /// `versoSyntaxToString'.emphLike`.
    fn emph_like(&mut self, ch: char, inls: &[Syntax], i: usize) {
        let delim: String = std::iter::repeat_n(ch, emph_run(ch, inls)).collect();
        self.out(&delim);
        if inls.first().and_then(opener_char) == Some(ch) {
            self.out(ZWSP);
        }
        self.seq(inls, false, i);
        self.out(&delim);
    }

    /// `versoSyntaxToString'.itemStart`.
    fn item_start(&mut self, marker: &str, contents: &[Syntax]) {
        let alone = marker.trim_end_matches(' ');
        match contents.first() {
            None => self.out(alone),
            Some(first) => {
                if needs_line_start(first) {
                    self.out(&format!("{alone}\n"));
                } else {
                    self.out(marker);
                }
            }
        }
    }

    /// `versoSyntaxToString' stx next? atLineStart alternate`, at indentation `i`.
    fn go(
        &mut self,
        stx: &Syntax,
        next: Option<&Syntax>,
        at_line_start: bool,
        alternate: bool,
        i: usize,
    ) {
        if slean_init::core_data::init::prelude::syntax_get_kind(stx.clone()) == null_kind() {
            self.seq(
                &arr(&slean_init::core_data::init::prelude::syntax_get_args(stx).into_obj()),
                false,
                i,
            );
        } else if let Some(v) = arg_val_view_of(stx) {
            match v.view() {
                ArgValViewView::Str { lit, .. } => self.out(&atom_string(lit.raw())),
                ArgValViewView::Num { lit, .. } => self.out(&atom_string(lit.raw())),
                ArgValViewView::Name { x } => self.out(&ident_string(x.raw())),
            }
        } else if let Some(v) = arg_view_of(stx) {
            match v.view() {
                ArgViewView::Anon { val, .. } => self.go(val.raw(), None, false, false, i),
                ArgViewView::Named { name, val, .. } => {
                    self.out("(");
                    self.out(&ident_string(name.raw()));
                    self.out(" := ");
                    self.go(val.raw(), None, false, false, i);
                    self.out(")");
                }
                ArgViewView::Flag { name, is_on, .. } => {
                    self.out(if is_on { "+" } else { "-" });
                    self.out(&ident_string(name.raw()));
                }
            }
        } else if let Some(v) = link_target_view_of(stx) {
            self.link_target(&v);
        } else if let Some(v) = inline_view_of(stx) {
            self.inline(&v, next, at_line_start, i);
        } else if let Some(v) = block_view_of(stx) {
            self.block(stx, &v, alternate, i);
        } else {
            self.out(&stx_to_string(stx));
        }
    }

    fn inline(&mut self, v: &InlineView, next: Option<&Syntax>, at_line_start: bool, i: usize) {
        match v.view() {
            InlineViewView::Text { view_ } => {
                self.out(&text_string(at_line_start, &verso_text(view_.content())))
            }
            InlineViewView::Emph { view_ } => self.emph_like('_', &arr(view_.content()), i),
            InlineViewView::Bold { view_ } => self.emph_like('*', &arr(view_.content()), i),
            InlineViewView::Link { view_ } => {
                self.out("[");
                self.seq(&arr(view_.content()), false, i);
                self.out("]");
                self.link_target(view_.target());
            }
            InlineViewView::Image { view_ } => {
                self.out("![");
                let alt =
                    crate::parser::safe::doc_syntax::entries::get_verso_image_alt(view_.alt());
                self.out(&s(
                    crate::parser::safe::doc_syntax::entries::escape_verso_image_alt(&alt),
                ));
                self.out("]");
                self.link_target(view_.target());
            }
            InlineViewView::Role { view_ } => {
                self.out("{");
                self.out(&ident_string(view_.name().raw()));
                self.args(view_.args(), i);
                self.out("}");
                let content = arr(view_.content());
                let needs_brackets = match self_delimiting(&content) {
                    Some(inl) => runs_into(&inl, next),
                    None => true,
                };
                if needs_brackets {
                    self.out("[");
                    self.seq(&content, false, i);
                    self.out("]");
                } else {
                    self.seq(&content, false, i);
                }
            }
            InlineViewView::Code { view_ } => self.out(&code_string(&s(
                crate::parser::safe::doc_syntax::entries::get_verso_code(view_.content()),
            ))),
            InlineViewView::Footnote { view_ } => {
                self.out("[^");
                self.out(&s(
                    crate::parser::safe::doc_syntax::entries::get_verso_ref_name(view_.name()),
                ));
                self.out("]");
            }
            InlineViewView::Linebreak { .. } => self.out("\n"),
            InlineViewView::Math { view_ } => {
                self.out(match view_.mode() {
                    MathMode::Inline => "$",
                    _ => "$$",
                });
                self.out(&code_string(&s(
                    crate::parser::safe::doc_syntax::entries::get_verso_code(
                        view_.code().content(),
                    ),
                )));
            }
        }
    }

    fn block(&mut self, stx: &Syntax, v: &BlockView, alternate: bool, i: usize) {
        match v.view() {
            BlockViewView::Header { view_ } => {
                self.start_block(i);
                let level = view_.level().to_u64().unwrap_or(0) as usize;
                self.out(&format!("#{} ", "#".repeat(level)));
                let content = arr(view_.content());
                if leading_space(&content) {
                    self.out("\\");
                }
                self.seq(&content, false, i);
                self.end_block();
            }
            BlockViewView::Para { view_ } => {
                let content = arr(view_.content());
                if !content.iter().all(blank_inline) {
                    self.start_block(i);
                    if content.iter().all(prints_blank) {
                        self.out("\\");
                    }
                    self.seq(&content, true, i);
                    self.end_block();
                }
            }
            BlockViewView::Ul { view_ } => {
                let marker = if alternate { "- " } else { "* " };
                for item in view_.items().iter() {
                    self.start_block(i);
                    let contents = arr(item.contents());
                    self.item_start(marker, &contents);
                    self.seq(&contents, false, i + marker.chars().count());
                    self.end_block();
                }
                self.end_block();
            }
            BlockViewView::Ol { view_ } => {
                let mut n = view_.start().clone();
                for item in view_.items().iter() {
                    self.start_block(i);
                    let marker = if alternate {
                        format!("{n}) ")
                    } else {
                        format!("{n}. ")
                    };
                    let contents = arr(item.contents());
                    self.item_start(&marker, &contents);
                    self.seq(&contents, false, i + marker.chars().count());
                    self.end_block();
                    n = n.add(&Nat::small(1));
                }
                self.end_block();
            }
            BlockViewView::Blockquote { view_ } => {
                self.start_block(i);
                let content = arr(view_.content());
                self.out(if content.is_empty() { ">" } else { "> " });
                self.seq(&content, false, i + 2);
                self.end_block();
            }
            BlockViewView::Codeblock { view_ } => {
                self.start_block(i);
                let written = s(
                    crate::parser::safe::doc_syntax::entries::get_verso_code_block(view_.content()),
                );
                let run = super::markdown::longest_backtick_run(&written) + 1;
                let fence = "`".repeat(3.max(run));
                self.out(&fence);
                if let Some(name) = view_.name_q().get() {
                    self.out(&ident_string(name.raw()));
                    self.args(view_.args(), i);
                }
                self.out("\n");
                let contents = if written.is_empty() || written.ends_with('\n') {
                    written
                } else {
                    format!("{written}\n")
                };
                let pad = " ".repeat(i);
                let lines: Vec<String> =
                    contents.split('\n').map(|l| format!("{pad}{l}")).collect();
                self.out(&lines.join("\n"));
                self.out(&fence);
                self.end_block();
            }
            BlockViewView::Directive { view_ } => {
                self.start_block(i);
                let content = arr(view_.content());
                let delim = ":".repeat(directive_run(&content));
                self.out(&delim);
                self.out(&ident_string(view_.name().raw()));
                self.args(view_.args(), i);
                self.out("\n");
                self.seq(&content, false, i);
                self.out(&" ".repeat(i));
                self.out(&delim);
                self.end_block();
            }
            BlockViewView::Command { view_ } => {
                self.start_block(i);
                self.out("{");
                self.out(&ident_string(view_.name().raw()));
                self.args(view_.args(), i);
                self.out("}");
                self.end_block();
            }
            BlockViewView::Dl { view_ } => {
                for item in view_.items().iter() {
                    self.start_block(i);
                    self.out(": ");
                    let term = arr(item.term());
                    if leading_space(&term) {
                        self.out("\\");
                    }
                    self.seq(&term, false, i);
                    self.end_block();
                    self.seq(&arr(item.desc()), false, i + 2);
                    self.end_block();
                }
                self.end_block();
            }
            BlockViewView::LinkRef { view_ } => {
                self.start_block(i);
                self.out("[");
                self.out(&s(
                    crate::parser::safe::doc_syntax::entries::get_verso_ref_name(view_.name()),
                ));
                self.out("]:");
                self.out(" ");
                self.out(&s(
                    crate::parser::safe::doc_syntax::entries::get_verso_link_ref_url(view_.url()),
                ));
                self.end_block();
            }
            BlockViewView::FootnoteRef { view_ } => {
                self.start_block(i);
                self.out("[^");
                self.out(&s(
                    crate::parser::safe::doc_syntax::entries::get_verso_ref_name(view_.name()),
                ));
                self.out("]:");
                self.out(" ");
                let content = arr(view_.content());
                if leading_space(&content) {
                    self.out("\\");
                }
                self.seq(&content, false, i);
                self.end_block();
            }
            BlockViewView::Metadata { view_ } => {
                self.start_block(i);
                match slean_init::core_data::init::meta::defs::syntax_get_substring_q(
                    stx, false, false,
                )
                .get()
                {
                    Some(source) => {
                        let (b, e) = (
                            super::types::pos_usize(source.start_pos()),
                            super::types::pos_usize(source.stop_pos()),
                        );
                        let text = if b >= e {
                            ""
                        } else {
                            source.str().as_str().get(b..e).unwrap_or("")
                        };
                        self.out(&reindented(i, text));
                    }
                    None => {
                        let raw =
                            crate::data::vocab::syntax::reprint(view_.contents().raw().clone());
                        let src = raw.get().map(|l| l.as_str().to_owned()).unwrap_or_default();
                        let contents = reindented(i, &src);
                        self.out("%%%\n");
                        if !contents.is_empty() {
                            self.out(&contents);
                            self.out("\n");
                        }
                        self.out(&format!("{}%%%", " ".repeat(i)));
                    }
                }
                self.end_block();
            }
        }
    }
}

/// `oneTrailingNewline s`.
pub fn one_trailing_newline(s: &str) -> String {
    if s.ends_with('\n') {
        format!("{}\n", s.trim_end_matches('\n'))
    } else {
        s.to_owned()
    }
}

/// `separatedToString stx alternate`.
pub fn separated_to_string(stx: &Syntax, alternate: bool) -> String {
    let mut p = Printer { out: String::new() };
    p.go(stx, None, false, alternate, 0);
    p.out
}

/// `versoSyntaxToString stx alternate`.
pub fn verso_syntax_to_string(stx: &Syntax, alternate: bool) -> String {
    one_trailing_newline(&separated_to_string(stx, alternate))
}

/// `versoBlocksToString blocks`: each block printed with its list-marker choice.
pub fn verso_blocks_to_string(blocks: &[Syntax]) -> Vec<String> {
    let mut prev: Option<MarkerChoice> = None;
    blocks
        .iter()
        .map(|b| {
            if blank_paragraph(b) {
                return String::new();
            }
            let choice = marker_for(prev, b);
            prev = choice;
            separated_to_string(b, choice.is_some_and(|c| c.alternate))
        })
        .collect()
}

/// `versoDocumentToString blocks`.
pub fn verso_document_to_string(blocks: &[Syntax]) -> String {
    one_trailing_newline(&verso_blocks_to_string(blocks).concat())
}

fn null_kind() -> lean_types::init::prelude::Name {
    use lean_types::init::prelude::NameApi;
    lean_types::init::prelude::Name::str(
        lean_types::init::prelude::Name::anonymous(),
        LString::new("null"),
    )
}

/// Port entries of the printer, with abi-gen's signatures.
pub mod entries {
    use super::*;
    use lean_types::{Boxed, BoxedApi};

    fn strs(v: Vec<String>) -> LArray<LString> {
        LArray::from_vec(v.iter().map(|s| LString::new(s)).collect())
    }

    fn opt_char(c: Option<char>) -> lean_types::Option<Boxed<u32>> {
        match c {
            Some(c) => lean_types::Option::some(Boxed::new(c as u32)),
            None => lean_types::Option::none(),
        }
    }

    fn next_of(next: &lean_types::Option<Syntax>) -> Option<Syntax> {
        next.get().cloned()
    }

    /// `versoSyntaxToString`.
    #[lean_obj::lean_export("Lean.Doc.Parser.versoSyntaxToString", boxed)]
    pub fn verso_syntax_to_string(stx: Syntax, alternate: bool) -> LString {
        LString::new(&super::verso_syntax_to_string(&stx, alternate))
    }
    /// `versoDocumentToString`.
    #[lean_obj::lean_export("Lean.Doc.Parser.versoDocumentToString", boxed)]
    pub fn verso_document_to_string(blocks: &Obj) -> LString {
        LString::new(&super::verso_document_to_string(&arr(blocks)))
    }
    /// `separatedToString`.
    #[lean_obj::lean_export(
        "_private.Lean.DocString.Formatter.0.Lean.Doc.Parser.separatedToString",
        boxed
    )]
    pub fn separated_to_string(stx: Syntax, alternate: bool) -> LString {
        LString::new(&super::separated_to_string(&stx, alternate))
    }
    /// `versoBlocksToString`.
    #[lean_obj::lean_export(
        "_private.Lean.DocString.Formatter.0.Lean.Doc.Parser.versoBlocksToString",
        boxed
    )]
    pub fn verso_blocks_to_string(
        blocks: &Obj,
    ) -> lean_types::init::data::vector::basic::Vector<LString> {
        Value::from_obj(strs(super::verso_blocks_to_string(&arr(blocks))).into_obj())
    }
    /// `oneTrailingNewline`.
    #[lean_obj::lean_export(
        "_private.Lean.DocString.Formatter.0.Lean.Doc.Parser.oneTrailingNewline"
    )]
    pub fn one_trailing_newline(s: LString) -> LString {
        LString::new(&super::one_trailing_newline(s.as_str()))
    }
    /// `emphRun`.
    #[lean_obj::lean_export("_private.Lean.DocString.Formatter.0.Lean.Doc.Parser.emphRun", boxed)]
    pub fn emph_run(ch: char, inls: &Obj) -> Nat {
        Nat::small(super::emph_run(ch, &arr(inls)))
    }
    /// `directiveRun`.
    #[lean_obj::lean_export(
        "_private.Lean.DocString.Formatter.0.Lean.Doc.Parser.directiveRun",
        boxed
    )]
    pub fn directive_run(blks: &Obj) -> Nat {
        Nat::small(super::directive_run(&arr(blks)))
    }
    /// `printsBlank`.
    #[lean_obj::lean_export(
        "_private.Lean.DocString.Formatter.0.Lean.Doc.Parser.printsBlank",
        boxed
    )]
    pub fn prints_blank(inl: TSyntax) -> bool {
        super::prints_blank(inl.raw())
    }
    /// `needsLineStart`.
    #[lean_obj::lean_export(
        "_private.Lean.DocString.Formatter.0.Lean.Doc.Parser.needsLineStart",
        boxed
    )]
    pub fn needs_line_start(stx: TSyntax) -> bool {
        super::needs_line_start(stx.raw())
    }
    /// `blankInline`.
    #[lean_obj::lean_export(
        "_private.Lean.DocString.Formatter.0.Lean.Doc.Parser.blankInline",
        boxed
    )]
    pub fn blank_inline(inl: TSyntax) -> bool {
        super::blank_inline(inl.raw())
    }
    /// `blankParagraph`.
    #[lean_obj::lean_export(
        "_private.Lean.DocString.Formatter.0.Lean.Doc.Parser.blankParagraph",
        boxed
    )]
    pub fn blank_paragraph(stx: Syntax) -> bool {
        super::blank_paragraph(&stx)
    }
    /// `isLinebreak`.
    #[lean_obj::lean_export(
        "_private.Lean.DocString.Formatter.0.Lean.Doc.Parser.isLinebreak",
        boxed
    )]
    pub fn is_linebreak(stx: Syntax) -> bool {
        super::is_linebreak(&stx)
    }
    /// `closerChar`.
    #[lean_obj::lean_export("_private.Lean.DocString.Formatter.0.Lean.Doc.Parser.closerChar")]
    pub fn closer_char(inl: TSyntax) -> lean_types::Option<Boxed<u32>> {
        opt_char(super::closer_char(inl.raw()))
    }
    /// `openerChar`.
    #[lean_obj::lean_export("_private.Lean.DocString.Formatter.0.Lean.Doc.Parser.openerChar")]
    pub fn opener_char(stx: Syntax) -> lean_types::Option<Boxed<u32>> {
        opt_char(super::opener_char(&stx))
    }
    /// `runsInto`.
    #[lean_obj::lean_export("_private.Lean.DocString.Formatter.0.Lean.Doc.Parser.runsInto", boxed)]
    pub fn runs_into(inl: TSyntax, next: lean_types::Option<Syntax>) -> bool {
        super::runs_into(inl.raw(), next_of(&next).as_ref())
    }
    /// `mergesInto`.
    #[lean_obj::lean_export(
        "_private.Lean.DocString.Formatter.0.Lean.Doc.Parser.mergesInto",
        boxed
    )]
    pub fn merges_into(inl: TSyntax, next: lean_types::Option<Syntax>) -> bool {
        super::merges_into(inl.raw(), next_of(&next).as_ref())
    }
    /// `leadingSpace`.
    #[lean_obj::lean_export(
        "_private.Lean.DocString.Formatter.0.Lean.Doc.Parser.leadingSpace",
        boxed
    )]
    pub fn leading_space(inls: &Obj) -> bool {
        super::leading_space(&arr(inls))
    }
}

/// Port entries of the rest of the printer (docstring track): the constant, the list markers and
/// the `VersoStringM` functions (`ReaderT Nat (StateM String)`: the indentation and the output so
/// far, the output returned with the unit result).
pub mod entries3 {
    use super::*;
    use lean_types::lean::doc_string::formatter::{
        ListKind as LListKind, MarkerChoice as LMarkerChoice,
    };

    /// A `VersoStringM` result: the unit and the output.
    fn done(p: Printer) -> Obj {
        lean_types::Prod::<Obj, LString>::new(Obj::boxed(0), LString::new(&p.out)).into_obj()
    }

    fn indent(i: &Nat) -> usize {
        i.to_small().unwrap_or(usize::MAX)
    }

    /// `zwsp`.
    #[lean_obj::lean_export(
        "_private.Lean.DocString.Formatter.0.Lean.Doc.Parser.zwsp",
        module = "Lean.DocString.Formatter"
    )]
    pub fn zwsp() -> LString {
        LString::new(ZWSP)
    }

    fn to_lean(k: ListKind) -> LListKind {
        match k {
            ListKind::Ordered => LListKind::Ordered,
            ListKind::Unordered => LListKind::Unordered,
        }
    }

    fn of_lean(k: LListKind) -> ListKind {
        match k {
            LListKind::Ordered => ListKind::Ordered,
            LListKind::Unordered => ListKind::Unordered,
        }
    }

    /// `listKind? stx`.
    #[lean_obj::lean_export("_private.Lean.DocString.Formatter.0.Lean.Doc.Parser.listKind?")]
    pub fn list_kind_q(stx: Syntax) -> lean_types::Option<lean_types::Boxed<LListKind>> {
        use lean_types::BoxedApi as _;
        match list_kind(&stx) {
            Some(k) => lean_types::Option::some(lean_types::Boxed::new(to_lean(k))),
            None => lean_types::Option::none(),
        }
    }

    /// `markerFor prev? stx`.
    #[lean_obj::lean_export("_private.Lean.DocString.Formatter.0.Lean.Doc.Parser.markerFor", boxed)]
    pub fn marker_for(
        prev_q: &lean_types::Option<LMarkerChoice>,
        stx: Syntax,
    ) -> lean_types::Option<LMarkerChoice> {
        let prev = prev_q.get().map(|c| MarkerChoice {
            kind: of_lean(c.kind()),
            alternate: c.alternate(),
        });
        match super::marker_for(prev, &stx) {
            Some(c) => lean_types::Option::some(LMarkerChoice::mk(to_lean(c.kind), c.alternate)),
            None => lean_types::Option::none(),
        }
    }

    /// `selfDelimiting? inls`.
    #[lean_obj::lean_export(
        "_private.Lean.DocString.Formatter.0.Lean.Doc.Parser.selfDelimiting?",
        boxed
    )]
    pub fn self_delimiting_q(inls: &Obj) -> lean_types::Option<TSyntax> {
        match self_delimiting(&arr(inls)) {
            Some(s) => lean_types::Option::some(TSyntax::from_obj(s.into_obj())),
            None => lean_types::Option::none(),
        }
    }

    /// `out s`.
    #[lean_obj::lean_export("_private.Lean.DocString.Formatter.0.Lean.Doc.Parser.out", boxed, red_arg(x0 borrowed, x2), red_arg_boxed)]
    pub fn out(s: &LString, _i: &Nat, st: LString) -> Obj {
        let mut p = Printer {
            out: st.as_str().to_owned(),
        };
        p.out(s.as_str());
        done(p)
    }

    /// `startBlock`.
    #[lean_obj::lean_export(
        "_private.Lean.DocString.Formatter.0.Lean.Doc.Parser.startBlock",
        boxed
    )]
    pub fn start_block(i: &Nat, st: LString) -> Obj {
        let mut p = Printer {
            out: st.as_str().to_owned(),
        };
        p.start_block(indent(i));
        done(p)
    }

    /// `endBlock`.
    #[lean_obj::lean_export(
        "_private.Lean.DocString.Formatter.0.Lean.Doc.Parser.endBlock",
        boxed,
        red_arg(x1)
    )]
    pub fn end_block(_i: &Nat, st: LString) -> Obj {
        let mut p = Printer {
            out: st.as_str().to_owned(),
        };
        p.end_block();
        done(p)
    }

    /// `linkTargetToString t`.
    #[lean_obj::lean_export("_private.Lean.DocString.Formatter.0.Lean.Doc.Parser.linkTargetToString", boxed, red_arg(x0 borrowed, x2), red_arg_boxed)]
    pub fn link_target_to_string(t: &LinkTargetView, _i: &Nat, st: LString) -> Obj {
        let mut p = Printer {
            out: st.as_str().to_owned(),
        };
        p.link_target(t);
        done(p)
    }

    /// `versoSyntaxToString' stx next? atLineStart alternate`.
    #[lean_obj::lean_export(
        "_private.Lean.DocString.Formatter.0.Lean.Doc.Parser.versoSyntaxToString'",
        boxed
    )]
    pub fn verso_syntax_to_string_prime(
        stx: Syntax,
        next_q: lean_types::Option<Syntax>,
        at_line_start: bool,
        alternate: bool,
        i: &Nat,
        st: LString,
    ) -> Obj {
        let mut p = Printer {
            out: st.as_str().to_owned(),
        };
        p.go(&stx, next_q.get(), at_line_start, alternate, indent(i));
        done(p)
    }
}

/// `document.formatter` (`@[builtin_formatter Lean.Doc.Parser.document]`): the document's
/// blocks rendered as Verso first (a list's marker depends on the blocks before it), then pushed
/// as text from the last block to the first while the traverser walks the arguments right to
/// left; the last block keeps a single trailing newline.
pub mod document_formatter {
    use super::*;
    use lean_obj::closure::Closure;
    use lean_types::init::data::format::basic::Format;
    use lean_types::lean::exception::Exception;
    use lean_types::monad::{FormatterFamily, FormatterM};

    type R<T> = core::result::Result<T, Exception>;

    /// `goLeft` in `FormatterM`.
    fn go_left(m: &mut FormatterM<'_>) {
        let t = m.with_state(|st| st.stx_trav().clone());
        m.state()
            .update(|st| st.with_stx_trav(crate::data::vocab::syntax::traverser_left(t.clone())));
    }

    /// `document.formatter`.
    #[lean_obj::builtin_formatter(
        "Lean.Doc.Parser.document",
        decl = "Lean.Doc.Parser.document.formatter",
        lean_src = "Lean/DocString/Formatter.lean:661"
    )]
    #[lean_obj::lean_export("Lean.Doc.Parser.document.formatter", boxed, types(ret = "()"))]
    pub fn document_formatter(m: &mut FormatterM<'_>) -> R<Obj> {
        let body = Closure::from_monadic_fn::<FormatterFamily>(0, |m, _| {
            let cur = m.with_state(|st| st.stx_trav().cur().clone());
            let blocks = arr(::lean_obj::retype_ref(
                &crate::parser::safe::doc_constants::get_verso_blocks(&TSyntax::from_obj(
                    cur.into_obj(),
                )),
            ));
            let rendered = verso_blocks_to_string(&blocks);
            let n = blocks.len();
            let push_all = Closure::from_monadic_fn::<FormatterFamily>(0, move |m, _| {
                for k in 0..n {
                    // `visitArgs` walks the arguments from the right, so the first block pushed
                    // is the document's last, which needs no separator after it.
                    let text = &rendered[n - 1 - k];
                    let text = if k == 0 {
                        one_trailing_newline(text)
                    } else {
                        text.clone()
                    };
                    crate::pp::entries::push(m, Format::text(LString::new(&text)))
                        .map_err(|e| e.into_obj())?;
                    go_left(m);
                }
                Ok(Obj::boxed(0))
            });
            let inner = Closure::from_monadic_fn_local::<FormatterFamily>(0, move |m, _| {
                crate::pp::entries::visit_args(m, push_all.clone().into_obj())
                    .map_err(|e| e.into_obj())
            });
            crate::pp::entries::visit_args(m, inner.into_obj()).map_err(|e| e.into_obj())
        });
        crate::pp::entries::concat(m, body.into_obj())
    }
}

/// This module's closed constants (spec 016 FR70): compiled Rust, each computed once, on first
/// use, and kept persistent.
pub mod lean_consts {
    use lean_obj::cst::boxed;
    lean_obj::lean_const! { #[lean_obj::lean_export("_private.Lean.DocString.Formatter.0.Lean.Doc.Parser.closerChar._closed_0._boxed_const_1", module = "Lean.DocString.Formatter")] pub c_l_private_lean_docstring_formatter_0_lean_doc_parser_closerchar_closed_0_boxed_const_1 "_private.Lean.DocString.Formatter.0.Lean.Doc.Parser.closerChar._closed_0._boxed_const_1" = {
        let x_1 = 95u32;
        boxed(x_1 as usize)
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("_private.Lean.DocString.Formatter.0.Lean.Doc.Parser.closerChar._closed_1._boxed_const_1", module = "Lean.DocString.Formatter")] pub c_l_private_lean_docstring_formatter_0_lean_doc_parser_closerchar_closed_1_boxed_const_1 "_private.Lean.DocString.Formatter.0.Lean.Doc.Parser.closerChar._closed_1._boxed_const_1" = {
        let x_1 = 42u32;
        boxed(x_1 as usize)
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("_private.Lean.DocString.Formatter.0.Lean.Doc.Parser.closerChar._closed_2._boxed_const_1", module = "Lean.DocString.Formatter")] pub c_l_private_lean_docstring_formatter_0_lean_doc_parser_closerchar_closed_2_boxed_const_1 "_private.Lean.DocString.Formatter.0.Lean.Doc.Parser.closerChar._closed_2._boxed_const_1" = {
        let x_1 = 96u32;
        boxed(x_1 as usize)
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("_private.Lean.DocString.Formatter.0.Lean.Doc.Parser.closerChar.targetCloser._closed_0._boxed_const_1", module = "Lean.DocString.Formatter")] pub c_l_private_lean_docstring_formatter_0_lean_doc_parser_closerchar_targetcloser_closed_0_boxed_const_1 "_private.Lean.DocString.Formatter.0.Lean.Doc.Parser.closerChar.targetCloser._closed_0._boxed_const_1" = {
        let x_1 = 41u32;
        boxed(x_1 as usize)
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("_private.Lean.DocString.Formatter.0.Lean.Doc.Parser.closerChar.targetCloser._closed_1._boxed_const_1", module = "Lean.DocString.Formatter")] pub c_l_private_lean_docstring_formatter_0_lean_doc_parser_closerchar_targetcloser_closed_1_boxed_const_1 "_private.Lean.DocString.Formatter.0.Lean.Doc.Parser.closerChar.targetCloser._closed_1._boxed_const_1" = {
        let x_1 = 93u32;
        boxed(x_1 as usize)
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("_private.Lean.DocString.Formatter.0.Lean.Doc.Parser.openerChar._closed_0._boxed_const_1", module = "Lean.DocString.Formatter")] pub c_l_private_lean_docstring_formatter_0_lean_doc_parser_openerchar_closed_0_boxed_const_1 "_private.Lean.DocString.Formatter.0.Lean.Doc.Parser.openerChar._closed_0._boxed_const_1" = {
        let x_1 = 36u32;
        boxed(x_1 as usize)
    } }
}

/// The compiled code of this module's derived instances that no derive writes (spec 002 FR17).
#[path = "doc_printer/derived.rs"]
pub mod derived;
