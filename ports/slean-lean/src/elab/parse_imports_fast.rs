//! Port of Lean v4.35.0's `src/Lean/Elab/ParseImportsFast.lean` (Copyright Microsoft Corporation,
//! Apache 2.0): the fast header parser behind `parseImports'` (Lake's), a hand-written parser over
//! the input's bytes in safe Rust over lean-types (SAFETY.md tier 3).
//!
//! A parser is `String → State → State`. Positions are `String.Pos.Raw` byte offsets, read and
//! advanced as Lean's runtime does (slean-rt-std): at or past the end `get` reads `'A'` and `next`
//! adds one, so positions past the end arise exactly where Lean's do. Parsers a caller passes in
//! are Lean closures, applied as such; the module's own compositions (`main`, `moduleIdent`,
//! `keyword`) run their parts in Rust. The derived `ToJson` instances and the `Inhabited`
//! defaults stay compiled.

use lean_obj::closure::{Closure, decode_est_out};
use lean_obj::{LArray, LString, LeanLazy, Nat, Obj, Value};
use lean_types::Option as LOption;
use lean_types::init::prelude::{Name, PosRaw};
use lean_types::init::system::file_path::FilePath;
use lean_types::init::system::io_error::Error as IoError;
use lean_types::lean::elab::parse_imports_fast::{
    PrintImportResult, PrintImportResultApi, PrintImportsResult, PrintImportsResultApi, State,
    StateApi,
};
use lean_types::lean::setup::{Import, ModuleHeader, ModuleHeaderApi};
use lean_types::prelude::*;
use slean_base::chars::{is_letter_like, is_sub_script_alnum, is_whitespace};
use slean_base::lean_text::Text;
use slean_rt::string as rstr;

// ----- Positions (`String.Pos.Raw`) -----

/// `p.atEnd s` (`lean_string_utf8_at_end`): a position too big for a scalar is at the end.
fn at_end(s: &LString, p: &Nat) -> bool {
    match p.to_small() {
        Some(i) => i >= s.as_bytes().len(),
        None => true,
    }
}

/// `p.get s` (`lean_string_utf8_get`), and `p.get' s h`, which agrees with it before the end.
fn get(s: &LString, p: &Nat) -> char {
    char::from_u32(rstr::utf8_get(s, p)).unwrap_or('A')
}

/// `p.next s` (`lean_string_utf8_next`), and `p.next' s h`, which agrees with it before the end.
fn next(s: &LString, p: &Nat) -> Nat {
    rstr::utf8_next(s, p)
}

/// `s.pos`'s byte index.
pub fn pos_of(s: &State) -> &Nat {
    s.pos().byte_idx()
}

/// `{ s with pos := p }`.
fn with_pos(s: State, p: Nat) -> State {
    s.with_pos(PosRaw::mk(p))
}

/// `s.error? matches some ..`
fn has_error(s: &State) -> bool {
    s.error_q().get().is_some()
}

/// `some msg`, a constant error message.
pub fn some_msg(msg: &str) -> LOption<LString> {
    LOption::some(LString::new(msg))
}

static UNEXPECTED_EOI: LeanLazy<LOption<LString>> =
    LeanLazy::new(|| some_msg("unexpected end of input"));
static UNTERMINATED_COMMENT: LeanLazy<LOption<LString>> =
    LeanLazy::new(|| some_msg("unterminated comment"));
static TABS: LeanLazy<LOption<LString>> =
    LeanLazy::new(|| some_msg("tabs are not allowed; please configure your editor to expand them"));
static UNTERMINATED_ESCAPE: LeanLazy<LOption<LString>> =
    LeanLazy::new(|| some_msg("unterminated identifier escape"));
static EXPECTED_IDENT: LeanLazy<LOption<LString>> =
    LeanLazy::new(|| some_msg("expected identifier"));
static BAD_MODIFIER: LeanLazy<LOption<LString>> =
    LeanLazy::new(|| some_msg("cannot use 'public', 'meta', or 'all' without 'module'"));
static IMPORT_EXPECTED: LeanLazy<LOption<LString>> =
    LeanLazy::new(|| some_msg("`import` expected"));

static MODULE: LeanLazy<LString> = LeanLazy::new(|| LString::new("module"));
static PRELUDE: LeanLazy<LString> = LeanLazy::new(|| LString::new("prelude"));
static PUBLIC: LeanLazy<LString> = LeanLazy::new(|| LString::new("public"));
static META: LeanLazy<LString> = LeanLazy::new(|| LString::new("meta"));
static IMPORT: LeanLazy<LString> = LeanLazy::new(|| LString::new("import"));
static ALL: LeanLazy<LString> = LeanLazy::new(|| LString::new("all"));
static INIT: LeanLazy<Name> = LeanLazy::new(|| Name::str(Name::anonymous(), LString::new("Init")));

// ----- Closures a caller passes in -----

/// `p input s` for a Lean parser closure.
fn apply_parser(p: &Obj, input: &LString, s: State) -> State {
    State::from_obj(Closure::cast_ref(p).apply2(input.clone().into_obj(), s.into_obj()))
}

/// `p c` for a Lean `Char → Bool` closure.
fn apply_pred(p: &Obj, c: char) -> bool {
    Closure::cast_ref(p).apply1(Obj::boxed(c as usize)).unbox() == Some(1)
}

// ----- State -----

/// `skip : Parser := fun _ s => s`
#[lean_obj::lean_export("Lean.ParseImports.skip", boxed)]
pub fn skip(_input: &LString, s: &State) -> State {
    s.clone()
}

/// `State.setPos s pos := { s with pos := pos }`
#[lean_obj::lean_export("Lean.ParseImports.State.setPos")]
pub fn set_pos(s: State, pos: PosRaw) -> State {
    s.with_pos(pos)
}

/// `State.mkError s msg := { s with error? := some msg }`
#[lean_obj::lean_export("Lean.ParseImports.State.mkError")]
pub fn mk_error(s: State, msg: LString) -> State {
    s.with_error_q(LOption::some(msg))
}

/// `State.mkEOIError s := s.mkError "unexpected end of input"`
#[lean_obj::lean_export("Lean.ParseImports.State.mkEOIError")]
pub fn mk_eoi_error(s: State) -> State {
    s.with_error_q(UNEXPECTED_EOI.get().clone())
}

/// `State.clearError s := { s with error? := none, badModifier := false }`
#[lean_obj::lean_export("Lean.ParseImports.State.clearError")]
pub fn clear_error(s: State) -> State {
    s.with_error_q(LOption::none()).with_bad_modifier(false)
}

/// `State.next s input pos := { s with pos := pos.next input }`
#[lean_obj::lean_export("Lean.ParseImports.State.next", boxed)]
pub fn state_next(s: State, input: &LString, pos: &PosRaw) -> State {
    let p = next(input, pos.byte_idx());
    with_pos(s, p)
}

/// `State.next' s input pos h := { s with pos := pos.next' input h }`
#[lean_obj::lean_export("Lean.ParseImports.State.next'", erased = [3], boxed)]
pub fn state_next_prime(s: State, input: &LString, pos: &PosRaw) -> State {
    state_next(s, input, pos)
}

/// `finishCommentBlock.eoi s := s.mkError "unterminated comment"`
#[lean_obj::lean_export(
    "_private.Lean.Elab.ParseImportsFast.0.Lean.ParseImports.finishCommentBlock.eoi"
)]
pub fn finish_comment_block_eoi(s: State) -> State {
    s.with_error_q(UNTERMINATED_COMMENT.get().clone())
}

// The loops below run on native byte positions, `sp` standing for the state's `pos`, which the
// state takes once, where Lean's returns (spec 031 FR85 step 2.1: a new `State` and `Nat` per
// character made the headers' parsing a twentieth of a Lake no-op build). A state's position too big
// for a scalar is at the end, so such a state takes the loops' first exit.

fn text(input: &LString) -> Text<'_> {
    Text::new(input.as_str())
}

/// The state's position, if a scalar holds it.
fn small_pos(s: &State) -> Option<usize> {
    pos_of(s).to_small()
}

/// `{ s with pos := sp }`, the state itself when its position is `sp` already.
fn at_pos(s: State, from: usize, sp: usize) -> State {
    if sp == from {
        s
    } else {
        with_pos(s, Nat::small(sp))
    }
}

/// `finishCommentBlock nesting`: past the `-/` closing a block comment, nested ones included, or
/// "unterminated comment" at the end of the input.
#[lean_obj::lean_export("Lean.ParseImports.finishCommentBlock", boxed)]
pub fn finish_comment_block(nesting: Nat, input: &LString, s: State) -> State {
    let Some(from) = small_pos(&s) else {
        return finish_comment_block_eoi(s);
    };
    // A nesting too big for a scalar never gets back to one.
    let nesting = nesting.to_small().unwrap_or(usize::MAX / 2);
    match text(input).comment_end(from, nesting) {
        Ok(sp) => with_pos(s, Nat::small(sp)),
        Err(w) => finish_comment_block_eoi(at_pos(s, from, w.at)),
    }
}

/// `takeUntil p`, with the predicate in Rust.
pub fn take_until_with(input: &LString, s: State, p: impl Fn(char) -> bool) -> State {
    let Some(from) = small_pos(&s) else {
        return s;
    };
    let sp = text(input).until(from, p);
    at_pos(s, from, sp)
}

/// `takeUntil p`: up to the first character satisfying `p`, or the end.
#[lean_obj::lean_export("Lean.ParseImports.takeUntil", boxed)]
pub fn take_until(p: Obj, input: &LString, s: State) -> State {
    take_until_with(input, s, |c| apply_pred(&p, c))
}

/// `takeWhile p := takeUntil (fun c => !p c)`
#[lean_obj::lean_export("Lean.ParseImports.takeWhile", boxed)]
pub fn take_while(p: Obj, input: &LString, s: State) -> State {
    take_until_with(input, s, |c| !apply_pred(&p, c))
}

/// `andthen p q`: `q` after `p` unless `p` failed.
#[lean_obj::lean_export("Lean.ParseImports.andthen")]
pub fn andthen(p: Obj, q: Obj, input: LString, s: State) -> State {
    let s = apply_parser(&p, &input, s);
    if has_error(&s) {
        s
    } else {
        apply_parser(&q, &input, s)
    }
}

/// `whitespace`: spaces, newlines, `--` line comments and `/- -/` block comments (but not doc
/// comments, which are tokens); a tab is an error. A comment's parser failing (an unterminated
/// block comment, or an error the state already had) ends it, as `andthen` does.
#[lean_obj::lean_export("Lean.ParseImports.whitespace", boxed)]
pub fn whitespace(input: &LString, s: State) -> State {
    let Some(from) = small_pos(&s) else {
        return s;
    };
    let text = text(input);
    let had_error = has_error(&s);
    let mut sp = from;
    while !text.at_end(sp) {
        match text.get(sp) {
            '\t' => return at_pos(s, from, sp).with_error_q(TABS.get().clone()),
            c if is_whitespace(c) => {
                sp += 1;
                continue;
            }
            '-' if text.get(sp + 1) == '-' => sp = text.until(sp + 2, |c| c == '\n'),
            // ("/--" and "/-!" are tokens)
            '/' if text.get(sp + 1) == '-' && !matches!(text.get(sp + 2), '-' | '!') => {
                match text.comment_end(text.next(sp + 2), 1) {
                    Ok(end) => sp = end,
                    Err(w) => return finish_comment_block_eoi(at_pos(s, from, w.at)),
                }
            }
            _ => break,
        }
        if had_error {
            break;
        }
    }
    at_pos(s, from, sp)
}

/// `keywordCore.go k failure success input s i j`, with the continuations in Rust: `success`
/// after the whitespace following `k`, if the input at `j` continues with `k` from `i`, else
/// `failure` on `s`. There is no check that the keyword ends there, as in Lean.
fn keyword_core_go_with(
    k: &LString,
    input: &LString,
    s: State,
    i: Nat,
    j: Nat,
    failure: impl FnOnce(&LString, State) -> State,
    success: impl FnOnce(&LString, State) -> State,
) -> State {
    // An ASCII keyword (every keyword of the header) at a scalar position: the input continues
    // with the rest of `k` when its bytes do (a character of the input that is not ASCII never
    // equals one of `k`'s, nor does a byte inside one).
    if let (Some(i0), Some(j0)) = (i.to_small(), j.to_small())
        && k.as_str().is_ascii()
    {
        let rest = k.as_bytes().get(i0..).unwrap_or(&[]);
        // (nothing is left of `k`: a success wherever `j` is)
        let goes_on = input
            .as_bytes()
            .get(j0..)
            .is_some_and(|b| b.starts_with(rest));
        return if rest.is_empty() || goes_on {
            success(
                input,
                whitespace(input, with_pos(s, Nat::small(j0 + rest.len()))),
            )
        } else {
            failure(input, s)
        };
    }
    let (mut i, mut j) = (i, j);
    loop {
        if at_end(k, &i) {
            return success(input, whitespace(input, with_pos(s, j)));
        }
        if at_end(input, &j) || get(k, &i) != get(input, &j) {
            return failure(input, s);
        }
        i = next(k, &i);
        j = next(input, &j);
    }
}

/// `keywordCore k failure success`, with the continuations in Rust.
fn keyword_core_with(
    k: &LString,
    input: &LString,
    s: State,
    failure: impl FnOnce(&LString, State) -> State,
    success: impl FnOnce(&LString, State) -> State,
) -> State {
    let j = pos_of(&s).clone();
    keyword_core_go_with(k, input, s, Nat::small(0), j, failure, success)
}

/// `keywordCore.go k failure success input s i j` (private in Lean).
#[lean_obj::lean_export(
    "_private.Lean.Elab.ParseImportsFast.0.Lean.ParseImports.keywordCore.go",
    boxed
)]
pub fn keyword_core_go(
    k: &LString,
    failure: Obj,
    success: Obj,
    input: LString,
    s: State,
    i: PosRaw,
    j: PosRaw,
) -> State {
    keyword_core_go_with(
        k,
        &input,
        s,
        i.byte_idx().clone(),
        j.byte_idx().clone(),
        |input, s| apply_parser(&failure, input, s),
        |input, s| apply_parser(&success, input, s),
    )
}

/// `keywordCore k failure success`
#[lean_obj::lean_export("Lean.ParseImports.keywordCore", boxed)]
pub fn keyword_core(k: &LString, failure: Obj, success: Obj, input: LString, s: State) -> State {
    keyword_core_with(
        k,
        &input,
        s,
        |input, s| apply_parser(&failure, input, s),
        |input, s| apply_parser(&success, input, s),
    )
}

/// `keyword k := keywordCore k (fun _ s => s.mkError s!"`{k}` expected") skip`
#[lean_obj::lean_export("Lean.ParseImports.keyword")]
pub fn keyword(k: LString, input: LString, s: State) -> State {
    keyword_core_with(
        &k,
        &input,
        s,
        |_, s| {
            let msg = LString::new("`").append(k.as_str()).append("` expected");
            mk_error(s, msg)
        },
        |_, s| s,
    )
}

/// `isIdCont input s`: a `.` followed by the start of another component.
#[lean_obj::lean_export("Lean.ParseImports.isIdCont", boxed)]
pub fn is_id_cont(input: &LString, s: &State) -> bool {
    small_pos(s).is_some_and(|i| text(input).name_goes_on(i))
}

/// `State.pushImport i s := { s with imports := s.imports.push i }`
#[lean_obj::lean_export("Lean.ParseImports.State.pushImport")]
pub fn push_import(i: Import, s: State) -> State {
    let imports = s.imports().clone();
    // The state's reference goes first, so that an exclusive array is pushed in place.
    let s = s.with_imports(LArray::new());
    s.with_imports(imports.push(i))
}

/// `isIdRestCold c`
#[lean_obj::lean_export("Lean.ParseImports.isIdRestCold", boxed)]
pub fn is_id_rest_cold(c: char) -> bool {
    c == '_' || c == '\'' || c == '!' || c == '?' || is_letter_like(c) || is_sub_script_alnum(c)
}

/// `isIdRestFast c`
#[lean_obj::lean_export("Lean.ParseImports.isIdRestFast", boxed)]
pub fn is_id_rest_fast(c: char) -> bool {
    c.is_ascii_alphanumeric() || (c != '.' && c != '\n' && c != ' ' && is_id_rest_cold(c))
}

/// `moduleIdent`'s `finalize module`: the import with the pending modifiers, then whitespace, and
/// the modifiers reset.
fn module_ident_finalize(module: Name, input: &LString, s: State) -> State {
    let imp = Import::mk(module, s.import_all(), s.is_exported(), s.is_meta());
    let s = whitespace(input, push_import(imp, s));
    let is_module = s.is_module();
    s.with_is_meta(false)
        .with_import_all(false)
        .with_is_exported(!is_module)
}

/// `moduleIdent.parse module s`, with `finalize` in Rust: the components of a dotted module name,
/// escaped (`«...»`) or not, appended to `module`.
fn module_ident_parse_with(
    input: &LString,
    module: Name,
    s: State,
    finalize: impl FnOnce(Name, &LString, State) -> State,
) -> State {
    // (a position too big for a scalar is at the end)
    let Some(from) = small_pos(&s) else {
        return mk_eoi_error(s);
    };
    let text = text(input);
    let (mut module, mut i) = (module, from);
    loop {
        if text.at_end(i) {
            return mk_eoi_error(at_pos(s, from, i));
        }
        match text.name_part(i) {
            None => return at_pos(s, from, i).with_error_q(EXPECTED_IDENT.get().clone()),
            Some(Err(_)) => {
                let s = with_pos(s, Nat::small(input.as_str().len()));
                return s.with_error_q(UNTERMINATED_ESCAPE.get().clone());
            }
            Some(Ok(part)) => {
                let (start, stop) = (Nat::small(part.start), Nat::small(part.stop));
                module = Name::str(module, rstr::utf8_extract(input, &start, &stop));
                if !text.name_goes_on(part.end) {
                    return finalize(module, input, at_pos(s, from, part.end));
                }
                i = part.end + 1;
            }
        }
    }
}

/// `moduleIdent.parse finalize module s` (private in Lean; `finalize` is a closure parameter of
/// its compiled form).
#[lean_obj::lean_export(
    "_private.Lean.Elab.ParseImportsFast.0.Lean.ParseImports.moduleIdent.parse"
)]
pub fn module_ident_parse(input: LString, finalize: Obj, module: Name, s: State) -> State {
    module_ident_parse_with(&input, module, s, |module, input, s| {
        State::from_obj(Closure::from_obj(finalize).into_apply3(
            module.into_obj(),
            input.clone().into_obj(),
            s.into_obj(),
        ))
    })
}

/// `moduleIdent`: a module name, pushed as an import with the pending modifiers.
#[lean_obj::lean_export("Lean.ParseImports.moduleIdent")]
pub fn module_ident(input: LString, s: State) -> State {
    module_ident_parse_with(&input, Name::anonymous(), s, module_ident_finalize)
}

/// `atomic p`: `p`, back at the starting position if it fails.
#[lean_obj::lean_export("Lean.ParseImports.atomic")]
pub fn atomic(p: Obj, input: LString, s: State) -> State {
    let pos = s.pos().clone();
    let s = apply_parser(&p, &input, s);
    if has_error(&s) { s.with_pos(pos) } else { s }
}

/// `manyImports p`, with `p` in Rust: `p` until it fails; a failure that consumed nothing is
/// cleared, and a modifier outside the module system is an error at the import's start.
fn many_imports_with(input: &LString, s: State, p: impl Fn(&LString, State) -> State) -> State {
    let mut s = s;
    loop {
        let pos = s.pos().clone();
        let s1 = p(input, s);
        if has_error(&s1) {
            return if pos_of(&s1) == pos.byte_idx() {
                clear_error(s1)
            } else {
                s1
            };
        } else if s1.bad_modifier() {
            return s1
                .with_pos(pos)
                .with_bad_modifier(false)
                .with_error_q(BAD_MODIFIER.get().clone());
        }
        s = s1;
    }
}

/// `manyImports p`
#[lean_obj::lean_export("Lean.ParseImports.manyImports")]
pub fn many_imports(p: Obj, input: LString, s: State) -> State {
    many_imports_with(&input, s, |input, s| apply_parser(&p, input, s))
}

/// `setIsModule isModule : Parser := fun _ s => { s with isModule, isExported := !isModule }`
#[lean_obj::lean_export("Lean.ParseImports.setIsModule", boxed, red_arg(x0, x2), red_arg_boxed)]
pub fn set_is_module(is_module: bool, _input: &LString, s: State) -> State {
    s.with_is_module(is_module).with_is_exported(!is_module)
}

/// `setMeta`: `isMeta`, or a bad modifier outside the module system.
#[lean_obj::lean_export("Lean.ParseImports.setMeta", boxed, red_arg(x1))]
pub fn set_meta(_input: &LString, s: State) -> State {
    if s.is_module() {
        s.with_is_meta(true)
    } else {
        s.with_bad_modifier(true)
    }
}

/// `setExported`: `isExported`, or a bad modifier outside the module system.
#[lean_obj::lean_export("Lean.ParseImports.setExported", boxed, red_arg(x1))]
pub fn set_exported(_input: &LString, s: State) -> State {
    if s.is_module() {
        s.with_is_exported(true)
    } else {
        s.with_bad_modifier(true)
    }
}

/// `setImportAll`: `importAll`, or a bad modifier outside the module system.
#[lean_obj::lean_export("Lean.ParseImports.setImportAll", boxed, red_arg(x1))]
pub fn set_import_all(_input: &LString, s: State) -> State {
    if s.is_module() {
        s.with_import_all(true)
    } else {
        s.with_bad_modifier(true)
    }
}

/// One import of `main`'s `manyImports`: `atomic (keywordCore "public" skip setExported >>
/// keywordCore "meta" skip setMeta >> keyword "import") >> keywordCore "all" skip setImportAll >>
/// moduleIdent`.
fn import_command(input: &LString, s: State) -> State {
    let pos = s.pos().clone();
    let s = keyword_core_with(PUBLIC.get(), input, s, |_, s| s, set_exported);
    let s = if has_error(&s) {
        s
    } else {
        keyword_core_with(META.get(), input, s, |_, s| s, set_meta)
    };
    let s = if has_error(&s) {
        s
    } else {
        keyword_core_with(
            IMPORT.get(),
            input,
            s,
            |_, s| s.with_error_q(IMPORT_EXPECTED.get().clone()),
            |_, s| s,
        )
    };
    if has_error(&s) {
        return s.with_pos(pos);
    }
    let s = keyword_core_with(ALL.get(), input, s, |_, s| s, set_import_all);
    if has_error(&s) {
        return s;
    }
    module_ident_parse_with(input, Name::anonymous(), s, module_ident_finalize)
}

/// `main`: `module`, then `prelude` (or the implicit `Init` imports), then the imports.
#[lean_obj::lean_export("Lean.ParseImports.main")]
pub fn main(input: LString, s: State) -> State {
    let input = &input;
    let s = keyword_core_with(
        MODULE.get(),
        input,
        s,
        |input, s| set_is_module(false, input, s),
        |input, s| set_is_module(true, input, s),
    );
    if has_error(&s) {
        return s;
    }
    let s = keyword_core_with(
        PRELUDE.get(),
        input,
        s,
        |_, s| {
            let init = Import::mk(INIT.get().clone(), false, true, false);
            let init_meta = Import::mk(INIT.get().clone(), false, true, true);
            push_import(init_meta, push_import(init, s))
        },
        |_, s| s,
    );
    if has_error(&s) {
        return s;
    }
    many_imports_with(input, s, import_command)
}

/// The state `{}` of `parseImports'`.
pub fn empty_state() -> State {
    State::mk(
        LArray::new(),
        PosRaw::mk(Nat::small(0)),
        false,
        LOption::none(),
        false,
        false,
        false,
        false,
    )
}

/// `parseImports' input fileName`: the header, or a user error `fileName:line:column: err`.
#[lean_obj::lean_export("Lean.parseImports'", io, boxed)]
pub fn parse_imports_prime(input: LString, file_name: LString) -> Result<ModuleHeader, IoError> {
    let s = main(input.clone(), whitespace(&input, empty_state()));
    let Some(err) = s.error_q().get() else {
        return Ok(ModuleHeader::mk(s.imports().clone(), s.is_module()));
    };
    let pos = crate::data::data::position::to_position(
        crate::data::data::position::string_to_file_map(input),
        s.pos(),
    );
    let msg = format!(
        "{}:{}:{}: {}",
        file_name.as_str(),
        pos.line(),
        pos.column(),
        err.as_str()
    );
    Err(IoError::user_error(LString::new(&msg)))
}

/// `IO.println s` at `IO`: `s` and a newline through the standard output's `putStr`.
pub(crate) fn println(s: LString) -> Result<Obj, IoError> {
    let stdout = lean_types::externs::init::system::io::get_stdout();
    let r = Closure::cast_ref(stdout.put_str()).apply2(s.push('\n').into_obj(), Obj::boxed(0));
    decode_est_out(r).map_err(IoError::from_obj)
}

/// `printImportsJson fileNames`: each file's header, or its error, as one line of JSON.
#[lean_obj::lean_export("Lean.printImportsJson", io, boxed, types(ret = "()"))]
pub fn print_imports_json(file_names: LArray<LString>) -> Result<Obj, IoError> {
    let mut rs = Vec::with_capacity(file_names.len());
    for file_name in file_names.iter() {
        let r = slean_init::system::init::system::io::read_file(&FilePath::mk(file_name.clone()))
            .and_then(|input| parse_imports_prime(input, file_name.clone()));
        rs.push(match r {
            Ok(res) => PrintImportResult::mk(LOption::some(res), LArray::new()),
            Err(e) => PrintImportResult::mk(
                LOption::none(),
                LArray::new().push(slean_init::system::init::system::io_error::to_string(e)),
            ),
        });
    }
    let j = ::lean_types::lean::elab::parse_imports_fast::lean_inst_to_json_print_imports_result_to_json::<crate::data::derive_rt::Rt>(PrintImportsResult::mk(
        LArray::from_vec(rs),
    ));
    println(crate::data::data::json::compress(j))
}

/// `skip._redArg`: `skip` without its unused input (its state as the compiled `_redArg` passes it).
#[lean_obj::lean_export("Lean.ParseImports.skip._redArg", boxed)]
pub fn skip_red_arg(s: &lean_obj::Obj) -> lean_obj::Obj {
    s.clone()
}

/// `State.next'._redArg` (its arguments as the compiled `_redArg` passes them).
#[lean_obj::lean_export("Lean.ParseImports.State.next'._redArg", boxed)]
pub fn state_next_prime_red_arg(
    s: lean_obj::Obj,
    input: &lean_obj::Obj,
    pos: &lean_obj::Obj,
) -> lean_obj::Obj {
    state_next_prime(
        State::from_obj(s),
        &LString::from_obj(input.clone()),
        &PosRaw::from_obj(pos.clone()),
    )
    .into_obj()
}

/// `instAndThenParser`'s `andThen p q := andthen p (q ())` (its `_lam_0`): `q ()` after `p`
/// unless `p` failed.
#[lean_obj::lean_export("Lean.ParseImports.instAndThenParser._lam_0")]
pub fn inst_and_then_parser_lam_0(p: Obj, q: Obj, input: Obj, s: Obj) -> Obj {
    let input = LString::from_obj(input);
    let s = apply_parser(&p, &input, State::from_obj(s));
    if has_error(&s) {
        return s.into_obj();
    }
    lean_obj::closure::Closure::from_obj(q).into_apply3(
        Obj::boxed(0),
        input.into_obj(),
        s.into_obj(),
    )
}

/// This module's closed constants (spec 016): compiled Rust, each computed once, on first
/// use, and kept persistent.
pub mod lean_consts {
    use lean_obj::cst::obj;
    lean_obj::import! {
        pap fn p_l_lean_parseimports_instandthenparser_lam_0_0() -> lean_obj::closure::Closure = "l_Lean_ParseImports_instAndThenParser___lam__0" / 4;
        pap fn p_l_lean_parseimports_skip_boxed_0() -> lean_obj::closure::Closure = "l_Lean_ParseImports_skip___boxed" / 2;
    }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.ParseImports.instAndThenParser", module = "Lean.Elab.ParseImportsFast")] pub c_l_lean_parseimports_instandthenparser "Lean.ParseImports.instAndThenParser" = { obj(p_l_lean_parseimports_instandthenparser_lam_0_0()) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.ParseImports.instInhabitedParser", module = "Lean.Elab.ParseImportsFast")] pub c_l_lean_parseimports_instinhabitedparser "Lean.ParseImports.instInhabitedParser" = { obj(p_l_lean_parseimports_skip_boxed_0()) } }
}

/// The compiled code of this module's derived instances that no derive writes (spec 002 FR17).
#[path = "parse_imports_fast/derived.rs"]
pub mod derived;
