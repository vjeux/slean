//! Port of Lean v4.36.0's `src/Lean/Elab/DocString/Builtin/Parsing.lean` (Copyright Lean FRO,
//! LLC; Apache 2.0) on the safe API: the module's helpers, and its monad-generic functions in
//! their callers' monad, `DocM`.

use lean_obj::{LArray, LString, Nat};
use lean_types::init::prelude::{
    Name, NameApi, PosRaw, PosRawApi, SourceInfo, SourceInfoApi, SourceInfoView, Syntax, SyntaxApi,
    SyntaxView, TSyntax, TSyntaxApi,
};
use lean_types::lean::data::position::{FileMap, FileMapApi};
use lean_types::lean::doc_string::view::InlineViewView;

/// `parseQuotedStrLit.reposition text posOfStr str posInStr`: the position in the file of a
/// position in the string literal's contents.
#[lean_obj::lean_export(
    "_private.Lean.Elab.DocString.Builtin.Parsing.0.Lean.Doc.parseQuotedStrLit.reposition",
    boxed
)]
pub fn parse_quoted_str_lit_reposition(
    text: &FileMap,
    pos_of_str: PosRaw,
    str: &LString,
    pos_in_str: PosRaw,
) -> PosRaw {
    let n = parse_quoted_str_lit_pos_index(str, pos_in_str);
    parse_quoted_str_lit_nextn(text.source(), n, pos_of_str)
}

/// `parseQuotedStrLit.repositionSyntax text posOfStr str stx`: the syntax's positions moved from
/// the literal's contents into the file (as synthetic ones).
#[lean_obj::lean_export(
    "_private.Lean.Elab.DocString.Builtin.Parsing.0.Lean.Doc.parseQuotedStrLit.repositionSyntax",
    boxed
)]
pub fn parse_quoted_str_lit_reposition_syntax(
    text: &FileMap,
    pos_of_str: PosRaw,
    str: &LString,
    stx: Syntax,
) -> Syntax {
    match stx.view() {
        SyntaxView::Node { info, kind, args } => {
            let info =
                parse_quoted_str_lit_reposition_info(text, pos_of_str.clone(), str, info.clone());
            let args: Vec<Syntax> = args
                .iter()
                .map(|a| {
                    parse_quoted_str_lit_reposition_syntax(text, pos_of_str.clone(), str, a.clone())
                })
                .collect();
            Syntax::node(info, kind.clone(), LArray::from_vec(args))
        }
        SyntaxView::Ident {
            info,
            raw_val,
            val,
            preresolved,
        } => {
            let info = parse_quoted_str_lit_reposition_info(text, pos_of_str, str, info.clone());
            Syntax::ident(info, raw_val.clone(), val.clone(), preresolved.clone())
        }
        SyntaxView::Atom { info, val } => {
            let info = parse_quoted_str_lit_reposition_info(text, pos_of_str, str, info.clone());
            Syntax::atom(info, val.clone())
        }
        SyntaxView::Missing => Syntax::missing(),
        SyntaxView::_Phantom(..) => unreachable!(),
    }
}

/// `parseQuotedStrLit.repositionInfo text posOfStr str info`.
#[lean_obj::lean_export(
    "_private.Lean.Elab.DocString.Builtin.Parsing.0.Lean.Doc.parseQuotedStrLit.repositionInfo",
    boxed
)]
pub fn parse_quoted_str_lit_reposition_info(
    text: &FileMap,
    pos_of_str: PosRaw,
    str: &LString,
    info: SourceInfo,
) -> SourceInfo {
    match info.view() {
        SourceInfoView::Original { pos, end_pos, .. } => SourceInfo::synthetic(
            parse_quoted_str_lit_reposition(text, pos_of_str.clone(), str, pos.clone()),
            parse_quoted_str_lit_reposition(text, pos_of_str, str, end_pos.clone()),
            true,
        ),
        SourceInfoView::Synthetic {
            pos,
            end_pos,
            canonical,
        } => SourceInfo::synthetic(
            parse_quoted_str_lit_reposition(text, pos_of_str.clone(), str, pos.clone()),
            parse_quoted_str_lit_reposition(text, pos_of_str, str, end_pos.clone()),
            canonical,
        ),
        SourceInfoView::None => SourceInfo::none(),
        SourceInfoView::_Phantom(..) => unreachable!(),
    }
}

/// `parseQuotedStrLit.nextn str n p`: `n.fold (init := p) fun _ _ _ => p.next str`, whose step
/// ignores the accumulator: `p` itself for `n = 0`, else the position after `p`.
#[lean_obj::lean_export(
    "_private.Lean.Elab.DocString.Builtin.Parsing.0.Lean.Doc.parseQuotedStrLit.nextn",
    boxed
)]
pub fn parse_quoted_str_lit_nextn(str: &LString, n: Nat, p: PosRaw) -> PosRaw {
    if n == Nat::small(0) {
        p
    } else {
        PosRaw::mk(slean_rt_std::string::utf8_next(str, p.byte_idx()))
    }
}

/// `parseQuotedStrLit.posIndex str p`: the number of `prev` steps from `p` to the start.
#[lean_obj::lean_export(
    "_private.Lean.Elab.DocString.Builtin.Parsing.0.Lean.Doc.parseQuotedStrLit.posIndex",
    boxed
)]
pub fn parse_quoted_str_lit_pos_index(str: &LString, p: PosRaw) -> Nat {
    let mut p = p.byte_idx().clone();
    let mut n: usize = 0;
    while p > Nat::small(0) {
        p = slean_rt_std::string::utf8_prev(str, &p);
        n += 1;
    }
    Nat::small(n)
}

/// `argumentRange.isBlank x`: the inline element is text of whitespace only.
#[lean_obj::lean_export(
    "_private.Lean.Elab.DocString.Builtin.Parsing.0.Lean.Doc.argumentRange.isBlank",
    boxed
)]
pub fn argument_range_is_blank(x: TSyntax) -> bool {
    match crate::parser::safe::view::inline_view_of(x.raw())
        .as_ref()
        .map(|v| v.view())
    {
        Some(InlineViewView::Text { view_ }) => {
            use lean_types::lean::doc_string::view::TextViewApi;
            crate::parser::safe::doc_syntax::entries::get_verso_text(view_.content())
                .as_str()
                .chars()
                .all(|c| matches!(c, ' ' | '\t' | '\r' | '\n'))
        }
        _ => false,
    }
}

// ---------------------------------------------------------------------------------------------
// The module's monad-generic functions, in their callers' monad (`DocM`): `onlyCodes`, `onlyCode`
// with `argumentRange`, `strLitRange`, `parseFromContents`, `parseContent`, `parseQuotedStrLit`,
// `parseContent'` and the `parseVersoCode`/`parseStrLit` wrappers.

use crate::doc::elab::doc_string as ds;
use lean_obj::Obj;
use lean_types::lean::doc_string::view::RoleViewApi as _;
use lean_types::lean::exception::Exception;
use lean_types::lean::message::MessageData;
use lean_types::lean::parser::types::{
    InputContext, ParserModuleContext, ParserModuleContextApi, ParserState, ParserStateApi,
};
use lean_types::monad::DocM;
use lean_types::{BoxedApi as _, ListApi as _, Option as LOption, OptionApi};
use lean_types::{Prod, ProdApi};

type R<T> = core::result::Result<T, Exception>;

/// What the parsing functions use of their monad (`DocM` or `TermElabM`, their Rust callers').
pub trait ParseM {
    fn pm_env(&self) -> lean_types::lean::environment::LeanEnvironment;
    fn pm_options(&self) -> lean_types::lean::data::options::Options;
    fn pm_file_map(&self) -> FileMap;
    fn pm_file_name(&self) -> LString;
    fn pm_throw_error<T>(&mut self, msg: MessageData) -> R<T>;
    fn pm_throw_error_at<T>(&mut self, r: &Syntax, msg: MessageData) -> R<T>;
    fn pm_log_error(&mut self, msg: MessageData) -> R<()>;
}

impl ParseM for DocM<'_> {
    fn pm_env(&self) -> lean_types::lean::environment::LeanEnvironment {
        ds::get_env(self)
    }
    fn pm_options(&self) -> lean_types::lean::data::options::Options {
        ds::get_options(self)
    }
    fn pm_file_map(&self) -> FileMap {
        ds::get_file_map(self)
    }
    fn pm_file_name(&self) -> LString {
        ds::get_file_name(self)
    }
    fn pm_throw_error<T>(&mut self, msg: MessageData) -> R<T> {
        ds::throw_error(self, msg)
    }
    fn pm_throw_error_at<T>(&mut self, r: &Syntax, msg: MessageData) -> R<T> {
        ds::throw_error_at(self, r, msg)
    }
    fn pm_log_error(&mut self, msg: MessageData) -> R<()> {
        ds::log_error(self, msg)
    }
}

impl ParseM for lean_types::monad::TermM<'_> {
    fn pm_env(&self) -> lean_types::lean::environment::LeanEnvironment {
        use crate::core::rt::CoreOps as _;
        self.inner().inner().env()
    }
    fn pm_options(&self) -> lean_types::lean::data::options::Options {
        ds::term_get_options(self)
    }
    fn pm_file_map(&self) -> FileMap {
        use lean_types::lean::core_m::{ColdApi as _, ContextApi as _};
        self.inner().inner().ctx().to_cold().file_map().clone()
    }
    fn pm_file_name(&self) -> LString {
        use lean_types::lean::core_m::{ColdApi as _, ContextApi as _};
        self.inner().inner().ctx().to_cold().file_name().clone()
    }
    fn pm_throw_error<T>(&mut self, msg: MessageData) -> R<T> {
        crate::doc::log::throw_error(self, msg)
    }
    fn pm_throw_error_at<T>(&mut self, r: &Syntax, msg: MessageData) -> R<T> {
        crate::doc::doc_string::add::term_with_ref(self, r, |t| t.pm_throw_error(msg))
    }
    fn pm_log_error(&mut self, msg: MessageData) -> R<()> {
        crate::doc::log::log_error(self, msg)
    }
}

fn is_whitespace(c: char) -> bool {
    matches!(c, ' ' | '\t' | '\r' | '\n')
}

/// `m!"…"` (a literal with no interpolation): `stringToMessageData`.
fn msg(s: &str) -> MessageData {
    crate::data::vocab::message_format::string_to_message_data_port(LString::new(s))
}

/// A `String` coerced to `MessageData`: `.ofFormat (.text s)`.
fn str_msg(s: LString) -> MessageData {
    {
        use lean_types::init::data::format::basic::FormatApi as _;
        crate::data::vocab::message::message_of_format(
            lean_types::init::data::format::basic::Format::text(s),
        )
    }
}

/// `onlyCodes xs` at `DocM`: the role's code elements, whitespace text between them allowed.
pub fn only_codes(m: &mut DocM<'_>, xs: &LArray<TSyntax>) -> R<LArray<TSyntax>> {
    use lean_types::lean::doc_string::view::{CodeViewApi as _, TextViewApi as _};
    let mut codes: Vec<TSyntax> = Vec::new();
    for stx in xs.iter() {
        match crate::parser::safe::view::inline_view_of(stx.raw())
            .as_ref()
            .map(|v| v.view())
        {
            Some(InlineViewView::Code { view_ }) => codes.push(view_.content().clone()),
            Some(InlineViewView::Text { view_ }) => {
                let text =
                    crate::parser::safe::doc_syntax::entries::get_verso_text(view_.content());
                if !text.as_str().chars().all(is_whitespace) {
                    m.pm_throw_error_at::<()>(stx.raw(), msg("Expected code"))?;
                }
            }
            _ => m.pm_throw_error_at::<()>(stx.raw(), msg("Expected code"))?,
        }
    }
    Ok(LArray::from_vec(codes))
}

/// `argumentRange xs` at `DocM`: the syntax spanning the role's inline arguments with their
/// brackets, or the role itself when they cover no source text.
fn argument_range(m: &DocM<'_>, xs: &LArray<TSyntax>) -> Syntax {
    use lean_types::lean::doc_string::view::RoleView;
    let r = ds::get_ref(m);
    if let Some(v) = crate::parser::safe::view::role_view_of(&r) {
        if let Some(b) = v.brackets().get() {
            let mut args: Vec<Syntax> = vec![b.fst().clone()];
            args.extend(xs.iter().map(|x| x.raw().clone()));
            args.push(b.snd().clone());
            return slean_init::core_data::init::prelude::mk_null_node(LArray::from_vec(args));
        }
        let _: &RoleView = &v;
    }
    if xs.iter().all(|x| argument_range_is_blank(x.clone())) {
        return r;
    }
    slean_init::core_data::init::prelude::mk_null_node(LArray::from_vec(
        xs.iter().map(|x| x.raw().clone()).collect(),
    ))
}

/// `onlyCode xs` at `DocM`: the role's single code element.
pub fn only_code(m: &mut DocM<'_>, xs: &LArray<TSyntax>) -> R<TSyntax> {
    let codes = only_codes(m, xs)?;
    if codes.len() == 1 {
        return Ok(codes.get(0).cloned().expect("one code element"));
    }
    let range = argument_range(m, xs);
    m.pm_throw_error_at(&range, msg("Expected precisely 1 code argument"))
}

/// `Option.get!` (`Init.Data.Option.BasicAux`): the value, or a panic with `default`.
fn get_bang(o: LOption<PosRaw>) -> PosRaw {
    use lean_types::init::prelude::{Inhabited, InhabitedApi as _};
    match o.get() {
        Some(val) => val.clone(),
        None => lean_types::externs::init::prelude::panic_core(
            &Inhabited::mk(PosRaw::mk(Nat::small(0))),
            slean_init::system::init::util::mk_panic_message_with_decl(
                &LString::new("Init.Data.Option.BasicAux"),
                &LString::new("Option.get!"),
                Nat::small(22),
                Nat::small(14),
                &LString::new("value is none"),
            ),
        ),
    }
}

/// `strLitRange s`: the literal's canonical position and tail position (both `get!`).
fn str_lit_range(s: &Syntax) -> (PosRaw, PosRaw) {
    let pos = get_bang(slean_init::core_data::init::prelude::syntax_get_pos_q(
        s, true,
    ));
    let end_pos = get_bang(slean_init::core_data::init::prelude::syntax_get_tail_pos_q(
        s, true,
    ));
    (pos, end_pos)
}

/// `p.run ictx { env, options := ← getOptions } (getTokenTable env) s`.
fn run_parser<M: ParseM>(m: &M, p: &Obj, ictx: &InputContext, s: ParserState) -> ParserState {
    let env = m.pm_env();
    let pmctx = ParserModuleContext::mk(
        env.clone(),
        m.pm_options(),
        Name::anonymous(),
        lean_types::List::nil(),
    );
    let tokens = crate::parser::safe::entries2::get_token_table(env);
    crate::parser::safe::entries::parser_fn_run(p.clone(), ictx.clone(), pmctx, tokens, s)
}

/// The end of `parseFromContents`/`parseContent`: the parse's result, or its error thrown.
fn finish_parse<M: ParseM>(m: &mut M, ictx: &InputContext, s: ParserState) -> R<Syntax> {
    if !crate::parser::safe::entries::parser_state_all_errors(s.clone()).is_empty() {
        let e = crate::parser::safe::entries::parser_state_to_error_msg(ictx.clone(), s);
        m.pm_throw_error(str_msg(e))
    } else if crate::parser::safe::entries::input_context_at_end(ictx, s.pos()) {
        Ok(crate::parser::safe::entries::syntax_stack_back(
            s.stx_stack(),
        ))
    } else {
        let s =
            crate::parser::safe::entries::parser_state_mk_error(s, LString::new("end of input"));
        let e = crate::parser::safe::entries::parser_state_to_error_msg(ictx.clone(), s);
        m.pm_throw_error(str_msg(e))
    }
}

/// The end of `parseContent'`: the parse's result, its error logged (`true`) if it has one.
fn finish_parse_prime<M: ParseM>(
    m: &mut M,
    ictx: &InputContext,
    s: ParserState,
) -> R<Prod<Syntax, lean_types::Boxed<bool>>> {
    let err = if !crate::parser::safe::entries::parser_state_all_errors(s.clone()).is_empty() {
        let e = crate::parser::safe::entries::parser_state_to_error_msg(ictx.clone(), s.clone());
        m.pm_log_error(str_msg(e))?;
        true
    } else if !crate::parser::safe::entries::input_context_at_end(ictx, s.pos()) {
        let e = crate::parser::safe::entries::parser_state_mk_error(
            s.clone(),
            LString::new("end of input"),
        );
        let e = crate::parser::safe::entries::parser_state_to_error_msg(ictx.clone(), e);
        m.pm_log_error(str_msg(e))?;
        true
    } else {
        false
    };
    Ok(Prod::new(
        crate::parser::safe::entries::syntax_stack_back(s.stx_stack()),
        lean_types::Boxed::new(err),
    ))
}

/// `mkInputContext input fileName` with its defaults (line endings normalized, the whole input).
fn input_context<M: ParseM>(m: &M, input: &LString) -> InputContext {
    let end = PosRaw::mk(Nat::from_u64(input.as_str().len() as u64));
    crate::parser::safe::extension::ext_entries3::mk_input_context(
        input.clone(),
        m.pm_file_name(),
        true,
        end,
    )
}

/// `parseFromContents p contents`: the literal's decoded value parsed on its own (no source
/// position, as in a docstring from a macro).
fn parse_from_contents<M: ParseM>(m: &mut M, p: &Obj, contents: &LString) -> R<Syntax> {
    let ictx = input_context(m, contents);
    let s = crate::parser::safe::entries2::mk_parser_state(contents);
    let s = run_parser(m, p, &ictx, s);
    finish_parse(m, &ictx, s)
}

/// The file's input context up to `endPos` (clamped to the source's end), the parse starting at
/// `pos`.
fn file_input<M: ParseM>(m: &M, end_pos: PosRaw) -> (LString, InputContext) {
    use lean_types::lean::data::position::FileMapApi as _;
    let source = m.pm_file_map().source().clone();
    let raw_end = Nat::from_u64(source.as_str().len() as u64);
    let end_pos = if *end_pos.byte_idx() <= raw_end {
        end_pos
    } else {
        PosRaw::mk(raw_end)
    };
    let ictx = crate::parser::safe::extension::ext_entries3::mk_input_context(
        source.clone(),
        m.pm_file_name(),
        true,
        end_pos,
    );
    (source, ictx)
}

/// `parseContent p tok contents` at `DocM`: `contents` parsed in place in the file (or on its
/// own when `tok` has no position), errors thrown.
pub fn parse_content<M: ParseM>(m: &mut M, p: &Obj, tok: &Syntax, contents: &LString) -> R<Syntax> {
    if slean_init::core_data::init::prelude::syntax_get_pos_q(tok, true)
        .get()
        .is_none()
    {
        return parse_from_contents(m, p, contents);
    }
    let (pos, end_pos) = str_lit_range(tok);
    let (source, ictx) = file_input(m, end_pos);
    let s = crate::parser::safe::entries2::mk_parser_state(&source);
    let s = crate::parser::safe::entries::parser_state_set_pos(s, pos);
    let s = run_parser(m, p, &ictx, s);
    finish_parse(m, &ictx, s)
}

/// `parseQuotedStrLit p strLit` at `DocM`: the literal's decoded contents parsed, positions moved
/// back into the file.
pub fn parse_quoted_str_lit<M: ParseM>(m: &mut M, p: &Obj, str_lit: &TSyntax) -> R<Syntax> {
    use lean_types::lean::data::position::FileMapApi as _;
    let raw = str_lit.raw();
    if slean_init::core_data::init::prelude::syntax_get_pos_q(raw, true)
        .get()
        .is_none()
    {
        let s = slean_init::core_data::init::meta::defs::tsyntax_get_string(str_lit);
        return parse_from_contents(m, p, &s);
    }
    let text = m.pm_file_map();
    let src = text.source().clone();
    let (pos, _) = str_lit_range(raw);
    let mut pos = pos.byte_idx().clone();
    if slean_rt_std::string::utf8_get(&src, &pos) == 'r' as u32 {
        pos = slean_rt_std::string::utf8_next(&src, &pos);
        while slean_rt_std::string::utf8_get(&src, &pos) == '#' as u32 {
            pos = slean_rt_std::string::utf8_next(&src, &pos);
        }
    }
    let pos = if slean_rt_std::string::utf8_get(&src, &pos) == '"' as u32 {
        PosRaw::mk(slean_rt_std::string::utf8_next(&src, &pos))
    } else {
        return m.pm_throw_error_at(raw, msg("Not a quoted string literal"));
    };
    let str = slean_init::core_data::init::meta::defs::tsyntax_get_string(str_lit);
    let ictx = input_context(m, &str);
    let s = crate::parser::safe::entries2::mk_parser_state(&str);
    let s = run_parser(m, p, &ictx, s);
    if !crate::parser::safe::entries::parser_state_all_errors(s.clone()).is_empty() {
        let s = reposition_state(&text, &pos, &str, s);
        let e = crate::parser::safe::entries::parser_state_to_error_msg(ictx.clone(), s);
        m.pm_throw_error(str_msg(e))
    } else if crate::parser::safe::entries::input_context_at_end(&ictx, s.pos()) {
        let stx = crate::parser::safe::entries::syntax_stack_back(s.stx_stack());
        Ok(parse_quoted_str_lit_reposition_syntax(
            &text, pos, &str, stx,
        ))
    } else {
        let s =
            crate::parser::safe::entries::parser_state_mk_error(s, LString::new("end of input"));
        let e = crate::parser::safe::entries::parser_state_to_error_msg(ictx.clone(), s);
        m.pm_throw_error(str_msg(e))
    }
}

/// `parseQuotedStrLit`'s failed state moved into the file: its position, its recovered errors'
/// positions and its error's unexpected token.
fn reposition_state(text: &FileMap, pos: &PosRaw, str: &LString, s: ParserState) -> ParserState {
    use lean_types::lean::parser::types::{Error, ErrorApi};
    let new_pos = parse_quoted_str_lit_reposition(text, pos.clone(), str, s.pos().clone());
    let recovered = s.recovered_errors().clone();
    let recovered: Vec<_> = recovered
        .iter()
        .map(|e| {
            let p = parse_quoted_str_lit_reposition(text, pos.clone(), str, e.fst().clone());
            Prod::new(p, e.snd().clone())
        })
        .collect();
    let error_msg: LOption<Error> = match s.error_msg().get() {
        Some(val) => {
            let tk = parse_quoted_str_lit_reposition_syntax(
                text,
                pos.clone(),
                str,
                val.unexpected_tk().clone(),
            );
            LOption::some(val.clone().with_unexpected_tk(tk))
        }
        _ => LOption::none(),
    };
    s.with_pos(new_pos)
        .with_recovered_errors(LArray::from_vec(recovered))
        .with_error_msg(error_msg)
}

/// `parseContent' p tok contents` at `DocM`: as [`parse_content`], errors logged rather than
/// thrown (the flag says whether there was one).
pub fn parse_content_prime<M: ParseM>(
    m: &mut M,
    p: &Obj,
    tok: &Syntax,
    contents: &LString,
) -> R<Prod<Syntax, lean_types::Boxed<bool>>> {
    if slean_init::core_data::init::prelude::syntax_get_pos_q(tok, true)
        .get()
        .is_none()
    {
        let ictx = input_context(m, contents);
        let st = crate::parser::safe::entries2::mk_parser_state(contents);
        let st = run_parser(m, p, &ictx, st);
        return finish_parse_prime(m, &ictx, st);
    }
    let end_pos = get_bang(slean_init::core_data::init::prelude::syntax_get_tail_pos_q(
        tok, true,
    ));
    let (source, ictx) = file_input(m, end_pos);
    let start = get_bang(slean_init::core_data::init::prelude::syntax_get_pos_q(
        tok, true,
    ));
    let s = crate::parser::safe::entries2::mk_parser_state(&source);
    let s = crate::parser::safe::entries::parser_state_set_pos(s, start);
    let s = run_parser(m, p, &ictx, s);
    finish_parse_prime(m, &ictx, s)
}

/// `parseVersoCode p c` at `DocM`: an inline code element's contents parsed.
pub fn parse_verso_code(m: &mut DocM<'_>, p: &Obj, c: &TSyntax) -> R<Syntax> {
    let contents = crate::parser::safe::doc_syntax::entries::get_verso_code(c);
    parse_content(m, p, c.raw(), &contents)
}

/// `parseVersoCodeBlock p c` at `DocM`: a code block's contents parsed.
pub fn parse_verso_code_block(m: &mut DocM<'_>, p: &Obj, c: &TSyntax) -> R<Syntax> {
    let contents = crate::parser::safe::doc_syntax::entries::get_verso_code_block(c);
    parse_content(m, p, c.raw(), &contents)
}

/// `parseVersoCode' p c` at `DocM`: as [`parse_verso_code`], errors logged.
pub fn parse_verso_code_prime(
    m: &mut DocM<'_>,
    p: &Obj,
    c: &TSyntax,
) -> R<Prod<Syntax, lean_types::Boxed<bool>>> {
    let contents = crate::parser::safe::doc_syntax::entries::get_verso_code(c);
    parse_content_prime(m, p, c.raw(), &contents)
}

/// `parseStrLit p s` at `DocM`: a string literal argument's contents parsed.
pub fn parse_str_lit(m: &mut DocM<'_>, p: &Obj, s: &TSyntax) -> R<Syntax> {
    let contents = slean_init::core_data::init::meta::defs::tsyntax_get_string(s);
    parse_content(m, p, s.raw(), &contents)
}

/// `parseStrLit' p s` at `DocM`: as [`parse_str_lit`], errors logged.
pub fn parse_str_lit_prime(
    m: &mut DocM<'_>,
    p: &Obj,
    s: &TSyntax,
) -> R<Prod<Syntax, lean_types::Boxed<bool>>> {
    let contents = slean_init::core_data::init::meta::defs::tsyntax_get_string(s);
    parse_content_prime(m, p, s.raw(), &contents)
}

// ----- `parseQuotedStrLit` over its caller's instances (live from Builtin.Scopes' compiled code;
// from build, Dec 10) -----

lean_obj::import! {
    fn string_utf8_get(s: &lean_obj::Obj, p: &lean_obj::Obj) -> u32 = "lean_string_utf8_get";
    fn string_utf8_next(s: &lean_obj::Obj, p: &lean_obj::Obj) -> lean_obj::Obj = "lean_string_utf8_next";
}

/// `x >>= k` over a `Monad` instance, `k` a closure of its captures and the value.
fn bind_with(
    inst: &lean_obj::Obj,
    x: lean_obj::Obj,
    caps: Vec<lean_obj::Obj>,
    k: impl Fn(&[lean_obj::Obj], lean_obj::Obj) -> lean_obj::Obj + Send + Sync + 'static,
) -> lean_obj::Obj {
    use lean_obj::Value;
    use lean_types::prelude::*;
    let m = lean_types::init::prelude::Monad::<lean_obj::Obj>::cast_ref(inst);
    let k =
        lean_obj::closure::Closure::from_fn_with(caps, 1, move |c, mut args| k(c, args.remove(0)));
    lean_obj::closure::Closure::cast_ref(m.to_bind().bind()).apply4(
        lean_obj::Obj::boxed(0),
        lean_obj::Obj::boxed(0),
        x,
        k.into_obj(),
    )
}

/// `pure a` over a `Monad` instance.
fn pure_of(inst: &lean_obj::Obj, a: lean_obj::Obj) -> lean_obj::Obj {
    use lean_obj::Value;
    use lean_types::prelude::*;
    let m = lean_types::init::prelude::Monad::<lean_obj::Obj>::cast_ref(inst);
    lean_obj::closure::Closure::cast_ref(m.to_applicative().to_pure().pure())
        .apply2(lean_obj::Obj::boxed(0), a)
}

/// `throwError (.ofFormat (.text msg))` over the caller's instances.
fn throw_text(inst_monad: &lean_obj::Obj, inst_err: &lean_obj::Obj, msg: LString) -> lean_obj::Obj {
    use lean_types::prelude::*;
    let msg = crate::data::vocab::message::message_of_format(
        lean_types::init::data::format::basic::Format::text(msg),
    );
    crate::env::exception::throw_error(
        lean_obj::Value::from_obj(inst_monad.clone()),
        lean_obj::Value::from_obj(inst_err.clone()),
        msg,
    )
}

/// `parseQuotedStrLit p strLit`: the literal's contents parsed by `p` (the string itself when the
/// literal has no source position, `parseFromContents`), with the resulting positions moved back
/// into the file after the opening quote (and `r#…#` of a raw literal); parse errors repositioned
/// the same way and thrown.
#[allow(clippy::too_many_arguments)]
#[lean_obj::lean_export("Lean.Doc.parseQuotedStrLit", erased = [0], red_arg(x1, x2, x3, x4, x5, x6, x7, x8))]
pub fn parse_quoted_str_lit_generic(
    inst_monad: lean_types::init::prelude::Monad<lean_obj::Obj>,
    inst_fm: lean_types::lean::data::position::MonadFileMap<lean_obj::Obj>,
    inst_env: lean_types::lean::environment::MonadEnv<lean_obj::Obj>,
    inst_err: lean_types::lean::exception::MonadError<lean_obj::Obj>,
    inst_log: lean_types::lean::log::MonadLog<lean_obj::Obj>,
    inst_opts: lean_types::lean::data::options::MonadOptions<lean_obj::Obj>,
    p: lean_obj::Obj,
    str_lit: TSyntax,
) -> lean_obj::Obj {
    use lean_obj::{Obj, Value};
    use lean_types::lean::environment::MonadEnvApi as _;
    let raw = Syntax::from_obj(str_lit.clone().into_obj());
    if slean_init::core_data::init::prelude::syntax_get_pos_q(&raw, true)
        .get()
        .is_none()
    {
        let contents = slean_init::core_data::init::meta::defs::tsyntax_get_string(&str_lit);
        return parse_from_contents_generic(
            inst_monad, inst_env, inst_err, inst_log, inst_opts, p, contents,
        );
    }
    let m = inst_monad.clone().into_obj();
    let get_file_map = inst_fm.as_obj().clone();
    let get_env = inst_env.get_env().clone();
    let caps = vec![
        m.clone(),
        inst_fm.into_obj(),
        get_env,
        inst_err.into_obj(),
        inst_log.into_obj(),
        inst_opts.into_obj(),
        p,
        str_lit.into_obj(),
    ];
    bind_with(&m, get_file_map, caps, |c, text| {
        let mut caps = c.to_vec();
        caps.push(text);
        bind_with(&c[0], c[2].clone(), caps, |c, env| {
            // `strLitRange strLit`: `pure ⟨pos, endPos⟩`, both `get!`.
            let (pos, end_pos) = str_lit_range(Syntax::cast_ref(&c[7]));
            let range = pure_of(
                &c[0],
                Obj::new_ctor(0, [pos.into_obj(), end_pos.into_obj()], 0).finish(),
            );
            let mut caps = c.to_vec();
            caps.push(env);
            bind_with(&c[0], range, caps, |c, range| {
                let text = FileMap::cast_ref(&c[8]);
                let source = text.source().clone().into_obj();
                let mut pos = range.ctor().expect("a Syntax.Range").field(0).clone();
                // `if pos.get text.source == 'r' then pos := pos.next …; while pos.get … == '#' …`.
                if string_utf8_get(&source, &pos) == 'r' as u32 {
                    pos = string_utf8_next(&source, &pos);
                    while string_utf8_get(&source, &pos) == '#' as u32 {
                        pos = string_utf8_next(&source, &pos);
                    }
                }
                if string_utf8_get(&source, &pos) != '"' as u32 {
                    let raw = Syntax::from_obj(c[7].clone());
                    let msg = crate::data::vocab::message_format::string_to_message_data_port(
                        LString::new("Not a quoted string literal"),
                    );
                    return crate::env::exception::throw_error_at(
                        Value::from_obj(c[0].clone()),
                        Value::from_obj(c[3].clone()),
                        raw,
                        msg,
                    );
                }
                let pos = string_utf8_next(&source, &pos);
                use lean_types::lean::log::MonadLogApi as _;
                let get_file_name = lean_types::lean::log::MonadLog::<Obj>::cast_ref(&c[4])
                    .get_file_name()
                    .clone();
                let mut caps = c.to_vec();
                caps.push(pos);
                bind_with(&c[0], get_file_name, caps, |c, file_name| {
                    use lean_types::lean::data::options::MonadOptionsApi as _;
                    let get_opts =
                        lean_types::lean::data::options::MonadOptions::<Obj>::cast_ref(&c[5])
                            .get_options()
                            .clone();
                    let mut caps = c.to_vec();
                    caps.push(file_name);
                    bind_with(&c[0], get_opts, caps, |c, opts| {
                        parse_quoted_str_lit_run(c, opts)
                    })
                })
            })
        })
    })
}

/// `parseQuotedStrLit`'s parse of the literal's contents, its captures the instances, `p`, the
/// literal, the file map, the environment, the contents' position in the file and the file name.
fn parse_quoted_str_lit_run(c: &[lean_obj::Obj], opts: lean_obj::Obj) -> lean_obj::Obj {
    use lean_obj::{Obj, Value};
    let (m, err, p) = (&c[0], &c[3], c[6].clone());
    let text = FileMap::cast_ref(&c[8]);
    let env = lean_types::lean::environment::LeanEnvironment::from_obj(c[9].clone());
    let pos_of_str = PosRaw::from_obj(c[10].clone());
    let file_name = LString::from_obj(c[11].clone());
    let str = slean_init::core_data::init::meta::defs::tsyntax_get_string(TSyntax::cast_ref(&c[7]));
    let end = PosRaw::mk(Nat::from_u64(str.as_str().len() as u64));
    let ictx = crate::parser::safe::extension::ext_entries3::mk_input_context(
        str.clone(),
        file_name,
        true,
        end,
    );
    let s = crate::parser::safe::entries2::mk_parser_state(&str);
    let pmctx = lean_types::lean::parser::types::ParserModuleContext::from_obj(
        Obj::new_ctor(
            0,
            [env.clone().into_obj(), opts, Obj::boxed(0), Obj::boxed(0)],
            0,
        )
        .finish(),
    );
    let tokens = crate::parser::safe::entries2::get_token_table(env);
    let s = crate::parser::safe::entries::parser_fn_run(p, ictx.clone(), pmctx, tokens, s);
    if !crate::parser::safe::entries::parser_state_all_errors(s.clone()).is_empty() {
        // `{ s with pos, recoveredErrors, errorMsg }` repositioned into the file.
        let fields = s.as_obj().ctor().expect("a ParserState");
        let stx_stack = fields.field(0).clone();
        let lhs_prec = fields.field(1).clone();
        let new_pos = parse_quoted_str_lit_reposition(
            text,
            pos_of_str.clone(),
            &str,
            PosRaw::from_obj(fields.field(2).clone()),
        );
        let cache = fields.field(3).clone();
        let error_msg = match fields.field(4).ctor() {
            None => Obj::boxed(0),
            Some(e) => {
                let e = e.field(0).ctor().expect("a Parser.Error");
                let tk = parse_quoted_str_lit_reposition_syntax(
                    text,
                    pos_of_str.clone(),
                    &str,
                    Syntax::from_obj(e.field(0).clone()),
                );
                let e = Obj::new_ctor(
                    0,
                    [tk.into_obj(), e.field(1).clone(), e.field(2).clone()],
                    0,
                )
                .finish();
                Obj::new_ctor(1, [e], 0).finish()
            }
        };
        let recovered: Vec<Obj> = LArray::<Obj>::cast_ref(fields.field(5))
            .iter()
            .map(|r| {
                let r = r.ctor().expect("a Prod");
                let ep = parse_quoted_str_lit_reposition(
                    text,
                    pos_of_str.clone(),
                    &str,
                    PosRaw::from_obj(r.field(0).clone()),
                );
                Obj::new_ctor(0, [ep.into_obj(), r.field(1).clone()], 0).finish()
            })
            .collect();
        let s = lean_types::lean::parser::types::ParserState::from_obj(
            Obj::new_ctor(
                0,
                [
                    stx_stack,
                    lhs_prec,
                    new_pos.into_obj(),
                    cache,
                    error_msg,
                    LArray::from_vec(recovered).into_obj(),
                ],
                0,
            )
            .finish(),
        );
        return throw_text(
            m,
            err,
            crate::parser::safe::entries::parser_state_to_error_msg(ictx, s),
        );
    }
    let s_pos = PosRaw::from_obj(s.as_obj().ctor().expect("a ParserState").field(2).clone());
    if crate::parser::safe::entries::input_context_at_end(&ictx, &s_pos) {
        let stack = lean_types::lean::parser::types::SyntaxStack::from_obj(
            s.as_obj().ctor().expect("a ParserState").field(0).clone(),
        );
        let back = crate::parser::safe::entries::syntax_stack_back(&stack);
        let stx = parse_quoted_str_lit_reposition_syntax(text, pos_of_str, &str, back);
        return pure_of(m, stx.into_obj());
    }
    let s = crate::parser::safe::entries::parser_state_mk_error(s, LString::new("end of input"));
    throw_text(
        m,
        err,
        crate::parser::safe::entries::parser_state_to_error_msg(ictx, s),
    )
}

/// `parseFromContents p contents` (private) over the caller's instances: `contents` parsed by `p`
/// on its own (the literal had no source position), in an input context named by the file name;
/// the parse's errors, or input left over, thrown.
#[allow(clippy::too_many_arguments)]
fn parse_from_contents_generic(
    inst_monad: lean_types::init::prelude::Monad<lean_obj::Obj>,
    inst_env: lean_types::lean::environment::MonadEnv<lean_obj::Obj>,
    inst_err: lean_types::lean::exception::MonadError<lean_obj::Obj>,
    inst_log: lean_types::lean::log::MonadLog<lean_obj::Obj>,
    inst_opts: lean_types::lean::data::options::MonadOptions<lean_obj::Obj>,
    p: lean_obj::Obj,
    contents: LString,
) -> lean_obj::Obj {
    use lean_obj::{Obj, Value};
    use lean_types::lean::environment::MonadEnvApi as _;
    let m = inst_monad.into_obj();
    let get_env = inst_env.get_env().clone();
    let caps = vec![
        m.clone(),
        inst_err.into_obj(),
        inst_log.into_obj(),
        inst_opts.into_obj(),
        p,
        contents.into_obj(),
    ];
    bind_with(&m, get_env, caps, |c, env| {
        use lean_types::lean::log::MonadLogApi as _;
        let get_file_name = lean_types::lean::log::MonadLog::<Obj>::cast_ref(&c[2])
            .get_file_name()
            .clone();
        let mut caps = c.to_vec();
        caps.push(env);
        bind_with(&c[0], get_file_name, caps, |c, file_name| {
            use lean_types::lean::data::options::MonadOptionsApi as _;
            let get_opts = lean_types::lean::data::options::MonadOptions::<Obj>::cast_ref(&c[3])
                .get_options()
                .clone();
            let mut caps = c.to_vec();
            caps.push(file_name);
            bind_with(&c[0], get_opts, caps, |c, opts| {
                let contents = LString::cast_ref(&c[5]);
                let env = lean_types::lean::environment::LeanEnvironment::from_obj(c[6].clone());
                let file_name = LString::from_obj(c[7].clone());
                let end = PosRaw::mk(Nat::from_u64(contents.as_str().len() as u64));
                let ictx = crate::parser::safe::extension::ext_entries3::mk_input_context(
                    contents.clone(),
                    file_name,
                    true,
                    end,
                );
                let s = crate::parser::safe::entries2::mk_parser_state(contents);
                let pmctx = lean_types::lean::parser::types::ParserModuleContext::from_obj(
                    Obj::new_ctor(
                        0,
                        [env.clone().into_obj(), opts, Obj::boxed(0), Obj::boxed(0)],
                        0,
                    )
                    .finish(),
                );
                let tokens = crate::parser::safe::entries2::get_token_table(env);
                let s = crate::parser::safe::entries::parser_fn_run(
                    c[4].clone(),
                    ictx.clone(),
                    pmctx,
                    tokens,
                    s,
                );
                if !crate::parser::safe::entries::parser_state_all_errors(s.clone()).is_empty() {
                    let e = crate::parser::safe::entries::parser_state_to_error_msg(ictx, s);
                    throw_text(&c[0], &c[1], e)
                } else if crate::parser::safe::entries::input_context_at_end(&ictx, s.pos()) {
                    pure_of(
                        &c[0],
                        crate::parser::safe::entries::syntax_stack_back(s.stx_stack()).into_obj(),
                    )
                } else {
                    let s = crate::parser::safe::entries::parser_state_mk_error(
                        s,
                        LString::new("end of input"),
                    );
                    let e = crate::parser::safe::entries::parser_state_to_error_msg(ictx, s);
                    throw_text(&c[0], &c[1], e)
                }
            })
        })
    })
}
