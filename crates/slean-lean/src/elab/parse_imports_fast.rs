//! Port of Lean v4.36.0's `src/Lean/Elab/ParseImportsFast.lean` (Copyright Microsoft Corporation,
//! Apache 2.0): the fast header parser behind `parseImports'` (Lake's), a hand-written parser over
//! the input's bytes in safe Rust over lean-types (SAFETY.md tier 3).
//!
//! A parser is `String → State → State`. Positions are `String.Pos.Raw` byte offsets, read and
//! advanced as Lean's runtime does (slean-rt-std): at or past the end `get` reads `'A'` and `next`
//! adds one, so positions past the end arise exactly where Lean's do. Parsers a caller passes in
//! are Lean closures, applied as such; the module's own compositions (`main`, `moduleIdent`,
//! `keyword`) run their parts in Rust. The derived `ToJson` instances and the `Inhabited`
//! defaults stay compiled.

use lean_calls::init::meta::defs::{is_id_first as lean_is_id_first, is_letter_like};
use lean_obj::closure::{Closure, decode_est_out};
use lean_obj::{LArray, LString, LeanLazy, Nat, Obj, Value};
use lean_types::Option as LOption;
use lean_types::init::prelude::{Name, PosRaw};
use lean_types::init::system::file_path::FilePath;
use lean_types::init::system::io_error::Error as IoError;
use lean_types::lean::elab::parse_imports_fast::{PrintImportResult, PrintImportsResult, State};
use lean_types::lean::setup::{Import, ModuleHeader};
use lean_types::prelude::*;
use slean_rt_std::string as rstr;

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
fn pos_of(s: &State) -> &Nat {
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
fn some_msg(msg: &str) -> LOption<LString> {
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
// character made the headers' parsing a twentieth of a Lake no-op build). `get_at`/`next_at` are
// `get`/`next` at a position a scalar holds; a state's position too big for one is at the end, so
// such a state takes the loops' first exit.

/// `get` at byte `i` of `s` (`st`, its text): the character starting there, read from the bytes
/// (Lean's runtime reads the same at a character's first byte; elsewhere, at the end and past it,
/// its own reading).
fn get_at(s: &LString, st: &str, i: usize) -> char {
    match st.as_bytes().get(i) {
        Some(&b) if b < 0x80 => b as char,
        Some(_) if st.is_char_boundary(i) => st[i..].chars().next().unwrap_or('A'),
        _ => get(s, &Nat::small(i)),
    }
}

/// `next` at byte `i`: the next character's byte (one past `i` at or past the end), as `get_at`.
fn next_at(s: &LString, st: &str, i: usize) -> usize {
    match st.as_bytes().get(i) {
        Some(&b) if b < 0x80 => i + 1,
        Some(_) if st.is_char_boundary(i) => i + st[i..].chars().next().map_or(1, char::len_utf8),
        _ => next(s, &Nat::small(i)).to_small().unwrap_or(usize::MAX),
    }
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

/// `finishCommentBlock nesting` from `sp`: the position past the `-/` closing the comment, or
/// the position `finishCommentBlock.eoi` takes the state at.
fn finish_comment_block_at(nesting: usize, input: &LString, mut sp: usize) -> Result<usize, usize> {
    let st = input.as_str();
    let len = st.len();
    let mut nesting = nesting;
    loop {
        if sp >= len {
            return Err(sp);
        }
        let curr = get_at(input, st, sp);
        let i = next_at(input, st, sp);
        if curr == '-' {
            if i >= len {
                return Err(sp);
            }
            if get_at(input, st, i) == '/' {
                // "-/" end of comment
                if nesting == 1 {
                    return Ok(next_at(input, st, i));
                }
                // (`Nat` subtraction stops at zero)
                nesting = nesting.saturating_sub(1);
                sp = next_at(input, st, i);
            } else {
                sp = i;
            }
        } else if curr == '/' {
            if i >= len {
                return Err(sp);
            }
            if get_at(input, st, i) == '-' {
                nesting += 1;
                sp = next_at(input, st, i);
            } else {
                sp = i;
            }
        } else {
            sp = i;
        }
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
    let nesting = nesting.to_small().unwrap_or(usize::MAX);
    match finish_comment_block_at(nesting, input, from) {
        Ok(sp) => with_pos(s, Nat::small(sp)),
        Err(sp) => finish_comment_block_eoi(at_pos(s, from, sp)),
    }
}

/// `takeUntil p` from `sp`: the position of the first character satisfying `p`, or of the end.
fn take_until_at(input: &LString, mut sp: usize, p: impl Fn(char) -> bool) -> usize {
    let st = input.as_str();
    let len = st.len();
    while sp < len && !p(get_at(input, st, sp)) {
        sp = next_at(input, st, sp);
    }
    sp
}

/// `takeUntil p`, with the predicate in Rust.
fn take_until_with(input: &LString, s: State, p: impl Fn(char) -> bool) -> State {
    let Some(from) = small_pos(&s) else {
        return s;
    };
    let sp = take_until_at(input, from, p);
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
    let st = input.as_str();
    let len = st.len();
    let had_error = has_error(&s);
    let mut sp = from;
    loop {
        if sp >= len {
            return at_pos(s, from, sp);
        }
        let curr = get_at(input, st, sp);
        if curr == '\t' {
            return at_pos(s, from, sp).with_error_q(TABS.get().clone());
        } else if curr == ' ' || curr == '\r' || curr == '\n' {
            // `curr.isWhitespace`, the tab excepted above
            sp = next_at(input, st, sp);
        } else if curr == '-' {
            let i = next_at(input, st, sp);
            if get_at(input, st, i) != '-' {
                return at_pos(s, from, sp);
            }
            sp = take_until_at(input, next_at(input, st, i), |c| c == '\n');
            if had_error {
                return at_pos(s, from, sp);
            }
        } else if curr == '/' {
            let i = next_at(input, st, sp);
            if get_at(input, st, i) != '-' {
                return at_pos(s, from, sp);
            }
            let i = next_at(input, st, i);
            let curr = get_at(input, st, i);
            if curr == '-' || curr == '!' {
                // "/--" and "/-!" doc comment are actual tokens
                return at_pos(s, from, sp);
            }
            match finish_comment_block_at(1, input, next_at(input, st, i)) {
                Ok(p) => sp = p,
                Err(p) => return finish_comment_block_eoi(at_pos(s, from, p)),
            }
            if had_error {
                return at_pos(s, from, sp);
            }
        } else {
            return at_pos(s, from, sp);
        }
    }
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
        return if input
            .as_bytes()
            .get(j0..)
            .is_some_and(|b| b.starts_with(rest))
        {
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

/// `isIdBeginEscape c`
fn is_id_begin_escape(c: char) -> bool {
    c == '«'
}

/// `isIdEndEscape c`
fn is_id_end_escape(c: char) -> bool {
    c == '»'
}

/// `isIdFirst c`
fn is_id_first(c: char) -> bool {
    lean_is_id_first(c as u32)
}

/// `isIdCont input s`: a `.` followed by the start of another component.
#[lean_obj::lean_export("Lean.ParseImports.isIdCont", boxed)]
pub fn is_id_cont(input: &LString, s: &State) -> bool {
    if let Some(i) = small_pos(s) {
        let st = input.as_str();
        if get_at(input, st, i) != '.' {
            return false;
        }
        let i = next_at(input, st, i);
        if i >= st.len() {
            return false;
        }
        let curr = get_at(input, st, i);
        return is_id_first(curr) || is_id_begin_escape(curr);
    }
    let i = pos_of(s);
    if get(input, i) != '.' {
        return false;
    }
    let i = next(input, i);
    if at_end(input, &i) {
        return false;
    }
    let curr = get(input, &i);
    is_id_first(curr) || is_id_begin_escape(curr)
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
    c == '_'
        || c == '\''
        || c == '!'
        || c == '?'
        || is_letter_like(c as u32)
        || lean_calls::init::meta::defs::is_sub_script_alnum(c as u32)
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
    let (mut module, mut s) = (module, s);
    loop {
        // At a scalar position, the same steps on native positions (`get_at`, `next_at`,
        // `take_until_at`), the state taking its position once a component is read.
        if let Some(i) = small_pos(&s) {
            let st = input.as_str();
            if i >= st.len() {
                return mk_eoi_error(s);
            }
            let curr = get_at(input, st, i);
            let s1 = if is_id_begin_escape(curr) {
                let start_part = next_at(input, st, i);
                let stop_part = take_until_at(input, start_part, is_id_end_escape);
                if stop_part >= st.len() {
                    return with_pos(s, Nat::small(stop_part))
                        .with_error_q(UNTERMINATED_ESCAPE.get().clone());
                }
                let part =
                    rstr::utf8_extract(input, &Nat::small(start_part), &Nat::small(stop_part));
                module = Name::str(module, part);
                with_pos(s, Nat::small(next_at(input, st, stop_part)))
            } else if is_id_first(curr) {
                let stop_part =
                    take_until_at(input, next_at(input, st, i), |c| !is_id_rest_fast(c));
                let part = rstr::utf8_extract(input, &Nat::small(i), &Nat::small(stop_part));
                module = Name::str(module, part);
                with_pos(s, Nat::small(stop_part))
            } else {
                return s.with_error_q(EXPECTED_IDENT.get().clone());
            };
            if !is_id_cont(input, &s1) {
                return finalize(module, input, s1);
            }
            let p = next_at(input, st, small_pos(&s1).unwrap_or(usize::MAX));
            s = with_pos(s1, Nat::from_u64(p as u64));
            continue;
        }
        let i = pos_of(&s).clone();
        if at_end(input, &i) {
            return mk_eoi_error(s);
        }
        let curr = get(input, &i);
        let s1 = if is_id_begin_escape(curr) {
            let start_part = next(input, &i);
            let s1 = take_until_with(input, with_pos(s, start_part.clone()), is_id_end_escape);
            if at_end(input, pos_of(&s1)) {
                return s1.with_error_q(UNTERMINATED_ESCAPE.get().clone());
            }
            let stop_part = pos_of(&s1).clone();
            let s1 = with_pos(s1, next(input, &stop_part));
            let part = rstr::utf8_extract(input, &start_part, &stop_part);
            module = Name::str(module, part);
            s1
        } else if is_id_first(curr) {
            let start_part = i.clone();
            let s1 = take_until_with(input, with_pos(s, next(input, &i)), |c| !is_id_rest_fast(c));
            let part = rstr::utf8_extract(input, &start_part, pos_of(&s1));
            module = Name::str(module, part);
            s1
        } else {
            return s.with_error_q(EXPECTED_IDENT.get().clone());
        };
        if !is_id_cont(input, &s1) {
            return finalize(module, input, s1);
        }
        let p = next(input, pos_of(&s1));
        s = with_pos(s1, p);
    }
}

/// `moduleIdent.parse finalize module s` (private in Lean; `finalize` is a closure parameter of
/// its compiled form).
#[lean_obj::lean_export(
    "_private.Lean.Elab.ParseImportsFast.0.Lean.ParseImports.moduleIdent.parse"
)]
pub fn module_ident_parse(input: LString, finalize: Obj, module: Name, s: State) -> State {
    module_ident_parse_with(&input, module, s, |module, input, s| {
        State::from_obj(Closure::cast_ref(&finalize).apply3(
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
fn empty_state() -> State {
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
    lean_obj::closure::Closure::cast_ref(&q).apply3(Obj::boxed(0), input.into_obj(), s.into_obj())
}

#[cfg(test)]
mod tests {
    use super::*;

    fn st(pos: usize, err: bool) -> State {
        let s = empty_state().with_pos(PosRaw::mk(Nat::small(pos)));
        if err {
            s.with_error_q(some_msg("earlier"))
        } else {
            s
        }
    }

    fn view(s: &State) -> (Option<usize>, Option<String>) {
        (
            pos_of(s).to_small(),
            s.error_q().get().map(|e| e.as_str().to_string()),
        )
    }

    fn ws(input: &str, pos: usize, err: bool) -> (Option<usize>, Option<String>) {
        view(&whitespace(&LString::new(input), st(pos, err)))
    }

    fn fcb(input: &str, nesting: usize, pos: usize) -> (Option<usize>, Option<String>) {
        view(&finish_comment_block(
            Nat::small(nesting),
            &LString::new(input),
            st(pos, false),
        ))
    }

    /// spec 031 FR85 step 2.1: the header's whitespace and block comments are read on native
    /// positions and end where Lean's `whitespace` and `finishCommentBlock` end: past spaces,
    /// line and nested block comments, before doc comments and other tokens, with Lean's errors
    /// (a tab, an unterminated comment at the position Lean leaves) and an earlier error ending
    /// the whitespace after its first comment.
    #[test]
    fn header_whitespace_reads_as_leans() {
        let unterminated = Some("unterminated comment".to_string());
        assert_eq!(ws("  \r\nimport A", 0, false), (Some(4), None));
        assert_eq!(ws("-- é\nimport", 0, false), (Some(6), None));
        assert_eq!(ws("--", 0, false), (Some(2), None));
        assert_eq!(ws("-x", 0, false), (Some(0), None));
        assert_eq!(ws("/x", 0, false), (Some(0), None));
        assert_eq!(ws("/- a /- b -/ ü -/ x", 0, false), (Some(19), None));
        assert_eq!(ws("/-- doc -/", 0, false), (Some(0), None));
        assert_eq!(ws(" /-! doc -/", 0, false), (Some(1), None));
        assert_eq!(ws("/- x", 0, false), (Some(4), unterminated.clone()));
        assert_eq!(ws("/- x -", 0, false), (Some(5), unterminated.clone()));
        assert_eq!(ws("/- x /", 0, false), (Some(5), unterminated.clone()));
        assert_eq!(
            ws(" \t", 0, false),
            (
                Some(1),
                Some("tabs are not allowed; please configure your editor to expand them".into())
            )
        );
        assert_eq!(
            ws("-- a\n-- b\nx", 0, true),
            (Some(4), Some("earlier".into()))
        );
        assert_eq!(
            ws("/- a -/ /- b -/x", 0, true),
            (Some(7), Some("earlier".into()))
        );
        assert_eq!(ws("x", 5, false), (Some(5), None));
        assert_eq!(fcb("a -/ b", 1, 0), (Some(4), None));
        assert_eq!(fcb("/- -/ -/ b", 1, 0), (Some(8), None));
        assert_eq!(fcb("-/ -/ x", 0, 0), (Some(7), unterminated.clone()));
        assert_eq!(fcb("-/ -/ x", 2, 0), (Some(5), None));
        assert_eq!(fcb("é", 1, 0), (Some(2), unterminated));
        let input = LString::new("ab\ncd");
        assert_eq!(
            view(&take_until_with(&input, st(0, false), |c| c == '\n')),
            (Some(2), None)
        );
        assert_eq!(
            view(&take_until_with(&input, st(3, false), |c| c == 'z')),
            (Some(5), None)
        );
    }

    /// A header's imports as `parseImports'` reads them: each import's module name, then its
    /// `importAll`, `isExported` and `isMeta` flags; or the error.
    fn header(input: &str) -> String {
        match parse_imports_prime(LString::new(input), LString::new("f")) {
            Ok(h) => {
                let mut w = String::from(if h.is_module() { "module" } else { "-" });
                for imp in h.imports().iter() {
                    let name = slean_init::core_data::init::data::to_string::name::name_to_string(
                        imp.module().clone(),
                        false,
                    );
                    w.push_str(&format!(
                        " {}:{}{}{}",
                        name.as_str(),
                        imp.import_all() as u8,
                        imp.is_exported() as u8,
                        imp.is_meta() as u8
                    ));
                }
                w
            }
            Err(e) => slean_init::system::init::system::io_error::to_string(e)
                .as_str()
                .to_string(),
        }
    }

    /// spec 031 FR85 step 2.1: the header's keywords and module names read on native positions
    /// as `parseImports'` reads them: modifiers in and out of the module system, dotted and
    /// escaped names (`«…»`, subscripts, letters beyond ASCII), a keyword prefix that is no
    /// keyword (Lean checks no keyword boundary), and the errors (an unterminated escape, a
    /// missing name, a modifier outside the module system, the end of the input).
    #[test]
    fn header_imports_read_as_leans() {
        let cases = [
            ("import A.B\nimport C", "- Init:010 Init:011 A.B:010 C:010"),
            ("prelude\nimport A", "- A:010"),
            (
                "module\npublic meta import all A.«b c».C₁\nimport α.β",
                "module Init:010 Init:011 A.b c.C₁:111 α.β:000",
            ),
            ("importA", "- Init:010 Init:011 A:010"),
            ("import A.\n", "- Init:010 Init:011 A:010"),
            ("import «A", "f:1:9: unterminated identifier escape"),
            ("import 1", "f:1:7: expected identifier"),
            ("import", "f:1:6: unexpected end of input"),
            (
                "public import A",
                "f:1:0: cannot use 'public', 'meta', or 'all' without 'module'",
            ),
            ("theorem t : True := trivial", "- Init:010 Init:011"),
            (
                "module\nmeta import A\nall import B",
                "module Init:010 Init:011 A:001",
            ),
            (
                "module\nimport all A\npublic import B.«»",
                "module Init:010 Init:011 A:100 B.:010",
            ),
        ];
        for (input, expected) in cases {
            assert_eq!(header(input), expected, "{input:?}");
        }
    }
}

/// This module's closed constants (spec 016 FR70): compiled Rust, each computed once, on first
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
