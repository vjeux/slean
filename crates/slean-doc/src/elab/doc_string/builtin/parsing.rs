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
pub fn parse_quoted_str_lit_nextn(str: &LString, n: Nat, p: PosRaw) -> PosRaw {
    if n == Nat::small(0) {
        p
    } else {
        PosRaw::mk(slean_rt_std::string::utf8_next(str, p.byte_idx()))
    }
}

/// `parseQuotedStrLit.posIndex str p`: the number of `prev` steps from `p` to the start.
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
pub fn argument_range_is_blank(x: TSyntax) -> bool {
    match slean_parser::safe::view::inline_view_of(x.raw())
        .as_ref()
        .map(|v| v.view())
    {
        Some(InlineViewView::Text { view_ }) => {
            use lean_types::lean::doc_string::view::TextViewApi;
            slean_parser::safe::doc_syntax::entries::get_verso_text(view_.content())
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

use crate::elab::doc_string as ds;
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
        use slean_core::rt::CoreOps as _;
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
        lean_calls::lean::doc_string::add::add_term_throw_error(self, msg)
            .map(|_| unreachable!("throwError returned"))
    }
    fn pm_throw_error_at<T>(&mut self, r: &Syntax, msg: MessageData) -> R<T> {
        crate::doc_string::add::term_with_ref(self, r, |t| t.pm_throw_error(msg))
    }
    fn pm_log_error(&mut self, msg: MessageData) -> R<()> {
        lean_calls::lean::doc_string::add::add_log_error(self, msg).map(drop)
    }
}

fn is_whitespace(c: char) -> bool {
    matches!(c, ' ' | '\t' | '\r' | '\n')
}

/// `m!"…"` (a literal with no interpolation): `stringToMessageData`.
fn msg(s: &str) -> MessageData {
    lean_calls::lean::message::string_to_message_data(LString::new(s))
}

/// A `String` coerced to `MessageData`: `.ofFormat (.text s)`.
fn str_msg(s: LString) -> MessageData {
    {
        use lean_types::init::data::format::basic::FormatApi as _;
        lean_calls::lean::message::of_format(lean_types::init::data::format::basic::Format::text(s))
    }
}

/// `onlyCodes xs` at `DocM`: the role's code elements, whitespace text between them allowed.
pub fn only_codes(m: &mut DocM<'_>, xs: &LArray<TSyntax>) -> R<LArray<TSyntax>> {
    use lean_types::lean::doc_string::view::{CodeViewApi as _, TextViewApi as _};
    let mut codes: Vec<TSyntax> = Vec::new();
    for stx in xs.iter() {
        match slean_parser::safe::view::inline_view_of(stx.raw())
            .as_ref()
            .map(|v| v.view())
        {
            Some(InlineViewView::Code { view_ }) => codes.push(view_.content().clone()),
            Some(InlineViewView::Text { view_ }) => {
                let text = slean_parser::safe::doc_syntax::entries::get_verso_text(view_.content());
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
    if let Some(v) = slean_parser::safe::view::role_view_of(&r) {
        if let Some(b) = v.brackets().get() {
            let mut args: Vec<Syntax> = vec![b.fst().clone()];
            args.extend(xs.iter().map(|x| x.raw().clone()));
            args.push(b.snd().clone());
            return lean_calls::init::prelude::mk_null_node(LArray::from_vec(args));
        }
        let _: &RoleView = &v;
    }
    if xs.iter().all(|x| argument_range_is_blank(x.clone())) {
        return r;
    }
    lean_calls::init::prelude::mk_null_node(LArray::from_vec(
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
        None => lean_calls::init::prelude::panic_core(
            &Inhabited::mk(PosRaw::mk(Nat::small(0))),
            lean_calls::init::util::mk_panic_message_with_decl(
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
    let pos = get_bang(lean_calls::init::prelude::syntax_get_pos_q(s, true));
    let end_pos = get_bang(lean_calls::init::prelude::syntax_get_tail_pos_q(s, true));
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
    let tokens = lean_calls::lean::parser::extension::get_token_table(env);
    lean_calls::lean::parser::types::run(p.clone(), ictx.clone(), pmctx, tokens, s)
}

/// The end of `parseFromContents`/`parseContent`: the parse's result, or its error thrown.
fn finish_parse<M: ParseM>(m: &mut M, ictx: &InputContext, s: ParserState) -> R<Syntax> {
    if !lean_calls::lean::parser::types::all_errors(s.clone()).is_empty() {
        let e = lean_calls::lean::parser::types::to_error_msg(ictx.clone(), s);
        m.pm_throw_error(str_msg(e))
    } else if lean_calls::lean::parser::types::at_end(ictx, s.pos()) {
        Ok(lean_calls::lean::parser::types::back(s.stx_stack()))
    } else {
        let s = lean_calls::lean::parser::types::mk_error(s, LString::new("end of input"));
        let e = lean_calls::lean::parser::types::to_error_msg(ictx.clone(), s);
        m.pm_throw_error(str_msg(e))
    }
}

/// The end of `parseContent'`: the parse's result, its error logged (`true`) if it has one.
fn finish_parse_prime<M: ParseM>(
    m: &mut M,
    ictx: &InputContext,
    s: ParserState,
) -> R<Prod<Syntax, lean_types::Boxed<bool>>> {
    let err = if !lean_calls::lean::parser::types::all_errors(s.clone()).is_empty() {
        let e = lean_calls::lean::parser::types::to_error_msg(ictx.clone(), s.clone());
        m.pm_log_error(str_msg(e))?;
        true
    } else if !lean_calls::lean::parser::types::at_end(ictx, s.pos()) {
        let e = lean_calls::lean::parser::types::mk_error(s.clone(), LString::new("end of input"));
        let e = lean_calls::lean::parser::types::to_error_msg(ictx.clone(), e);
        m.pm_log_error(str_msg(e))?;
        true
    } else {
        false
    };
    Ok(Prod::new(
        lean_calls::lean::parser::types::back(s.stx_stack()),
        lean_types::Boxed::new(err),
    ))
}

/// `mkInputContext input fileName` with its defaults (line endings normalized, the whole input).
fn input_context<M: ParseM>(m: &M, input: &LString) -> InputContext {
    let end = PosRaw::mk(Nat::from_u64(input.as_str().len() as u64));
    lean_calls::lean::parser::extension::mk_input_context(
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
    let s = lean_calls::lean::parser::extension::mk_parser_state(contents);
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
    let ictx = lean_calls::lean::parser::extension::mk_input_context(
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
    if lean_calls::init::prelude::syntax_get_pos_q(tok, true)
        .get()
        .is_none()
    {
        return parse_from_contents(m, p, contents);
    }
    let (pos, end_pos) = str_lit_range(tok);
    let (source, ictx) = file_input(m, end_pos);
    let s = lean_calls::lean::parser::extension::mk_parser_state(&source);
    let s = lean_calls::lean::parser::types::set_pos(s, pos);
    let s = run_parser(m, p, &ictx, s);
    finish_parse(m, &ictx, s)
}

/// `parseQuotedStrLit p strLit` at `DocM`: the literal's decoded contents parsed, positions moved
/// back into the file.
pub fn parse_quoted_str_lit<M: ParseM>(m: &mut M, p: &Obj, str_lit: &TSyntax) -> R<Syntax> {
    use lean_types::lean::data::position::FileMapApi as _;
    let raw = str_lit.raw();
    if lean_calls::init::prelude::syntax_get_pos_q(raw, true)
        .get()
        .is_none()
    {
        let s = lean_calls::init::meta::defs::get_string(str_lit);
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
    let str = lean_calls::init::meta::defs::get_string(str_lit);
    let ictx = input_context(m, &str);
    let s = lean_calls::lean::parser::extension::mk_parser_state(&str);
    let s = run_parser(m, p, &ictx, s);
    if !lean_calls::lean::parser::types::all_errors(s.clone()).is_empty() {
        let s = reposition_state(&text, &pos, &str, s);
        let e = lean_calls::lean::parser::types::to_error_msg(ictx.clone(), s);
        m.pm_throw_error(str_msg(e))
    } else if lean_calls::lean::parser::types::at_end(&ictx, s.pos()) {
        let stx = lean_calls::lean::parser::types::back(s.stx_stack());
        Ok(parse_quoted_str_lit_reposition_syntax(
            &text, pos, &str, stx,
        ))
    } else {
        let s = lean_calls::lean::parser::types::mk_error(s, LString::new("end of input"));
        let e = lean_calls::lean::parser::types::to_error_msg(ictx.clone(), s);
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
    if lean_calls::init::prelude::syntax_get_pos_q(tok, true)
        .get()
        .is_none()
    {
        let ictx = input_context(m, contents);
        let st = lean_calls::lean::parser::extension::mk_parser_state(contents);
        let st = run_parser(m, p, &ictx, st);
        return finish_parse_prime(m, &ictx, st);
    }
    let end_pos = get_bang(lean_calls::init::prelude::syntax_get_tail_pos_q(tok, true));
    let (source, ictx) = file_input(m, end_pos);
    let start = get_bang(lean_calls::init::prelude::syntax_get_pos_q(tok, true));
    let s = lean_calls::lean::parser::extension::mk_parser_state(&source);
    let s = lean_calls::lean::parser::types::set_pos(s, start);
    let s = run_parser(m, p, &ictx, s);
    finish_parse_prime(m, &ictx, s)
}

/// `parseVersoCode p c` at `DocM`: an inline code element's contents parsed.
pub fn parse_verso_code(m: &mut DocM<'_>, p: &Obj, c: &TSyntax) -> R<Syntax> {
    let contents = slean_parser::safe::doc_syntax::entries::get_verso_code(c);
    parse_content(m, p, c.raw(), &contents)
}

/// `parseVersoCodeBlock p c` at `DocM`: a code block's contents parsed.
pub fn parse_verso_code_block(m: &mut DocM<'_>, p: &Obj, c: &TSyntax) -> R<Syntax> {
    let contents = slean_parser::safe::doc_syntax::entries::get_verso_code_block(c);
    parse_content(m, p, c.raw(), &contents)
}

/// `parseVersoCode' p c` at `DocM`: as [`parse_verso_code`], errors logged.
pub fn parse_verso_code_prime(
    m: &mut DocM<'_>,
    p: &Obj,
    c: &TSyntax,
) -> R<Prod<Syntax, lean_types::Boxed<bool>>> {
    let contents = slean_parser::safe::doc_syntax::entries::get_verso_code(c);
    parse_content_prime(m, p, c.raw(), &contents)
}

/// `parseStrLit p s` at `DocM`: a string literal argument's contents parsed.
pub fn parse_str_lit(m: &mut DocM<'_>, p: &Obj, s: &TSyntax) -> R<Syntax> {
    let contents = lean_calls::init::meta::defs::get_string(s);
    parse_content(m, p, s.raw(), &contents)
}

/// `parseStrLit' p s` at `DocM`: as [`parse_str_lit`], errors logged.
pub fn parse_str_lit_prime(
    m: &mut DocM<'_>,
    p: &Obj,
    s: &TSyntax,
) -> R<Prod<Syntax, lean_types::Boxed<bool>>> {
    let contents = lean_calls::init::meta::defs::get_string(s);
    parse_content_prime(m, p, s.raw(), &contents)
}
