//! Port of Lean v4.37.0's `src/Lean/Parser/StrInterpolation.lean` (Copyright Microsoft
//! Corporation, Apache 2.0) on lean-obj's safe API: interpolated string literals.

#![forbid(unsafe_code)]

use super::basic::{self as b, CharPred};
use super::imports as imp;
use super::types::*;
use lean_obj::closure::Closure;
use lean_obj::{LString, Value};
use lean_types::List;
use lean_types::init::prelude::{Name, PosRaw};
use lean_types::lean::parser::types::*;
use lean_types::prelude::*;

/// `isQuotableCharForStrInterpolant c`.
pub fn is_quotable_char_for_str_interpolant(c: u32) -> bool {
    c == b'{' as u32 || b::is_quotable_char_default(c)
}

fn interpolated_str_kind() -> Name {
    slean_init::lean_globals::init::prelude::INTERPOLATED_STR_KIND
        .get()
        .clone()
}

fn interpolated_str_lit_kind() -> Name {
    slean_init::lean_globals::init::prelude::INTERPOLATED_STR_LIT_KIND
        .get()
        .clone()
}

/// `interpolatedStrFn.parse startPos c s`, with the stack size at the literal's start.
fn parse(
    p: &Closure,
    stack_size: usize,
    mut start_pos: PosRaw,
    c: &ParserContext,
    mut s: ParserState,
) -> ParserState {
    let ic = input_of(c);
    loop {
        let i = state_pos(&s);
        if input_at_end(ic, i) {
            let s = mk_error(s, "unterminated string literal");
            return mk_node(s, interpolated_str_kind(), stack_size);
        }
        let curr = input_get(ic, i);
        s = set_pos(s, input_next(ic, i));
        if curr == b'"' as u32 {
            let s = b::mk_node_token(&interpolated_str_lit_kind(), &start_pos, true, c, s);
            return mk_node(s, interpolated_str_kind(), stack_size);
        } else if curr == b'\\' as u32 {
            // `andthenFn (quotedCharCoreFn isQuotableCharForStrInterpolant true) (parse startPos)`
            s = b::quoted_char_core_fn(
                CharPred::Rust(is_quotable_char_for_str_interpolant),
                true,
                c,
                s,
            );
            if has_error(&s) {
                return s;
            }
        } else if curr == b'{' as u32 {
            let s1 = b::mk_node_token(&interpolated_str_lit_kind(), &start_pos, true, c, s);
            let s1 = run(p, c, s1);
            if has_error(&s1) {
                return s1;
            }
            let i = state_pos(&s1);
            let curr = input_get(ic, i);
            if curr == b'}' as u32 {
                start_pos = s1.pos().clone();
                s = set_pos(s1, input_next(ic, i));
            } else {
                let s1 = mk_error(s1, "'}'");
                return mk_node(s1, interpolated_str_kind(), stack_size);
            }
        }
    }
}

/// `interpolatedStrFn p c s`.
pub fn interpolated_str_fn(p: &Closure, c: &ParserContext, s: ParserState) -> ParserState {
    let stack_size = state_stack_size(&s);
    let ic = input_of(c);
    let (at, start_pos) = (state_pos(&s), s.pos().clone());
    if input_at_end(ic, at) {
        mk_eoi_error(s, List::nil())
    } else if input_get(ic, at) != b'"' as u32 {
        mk_error(s, "interpolated string")
    } else {
        let s = next(s, ic, at);
        parse(p, stack_size, start_pos, c, s)
    }
}

/// `interpolatedStrNoAntiquot p`: `{ fn := interpolatedStrFn (withoutPosition p).fn, info :=
/// mkAtomicInfo "interpolatedStr" }`.
pub fn interpolated_str_no_antiquot(p: Parser) -> Parser {
    let f = b::pfn(&b::without_position(p));
    b::mk_parser(
        b::mk_atomic_info("interpolatedStr"),
        imp::interpolated_str_fn_pap(f.into_obj()),
    )
}

/// `interpolatedStr p`.
pub fn interpolated_str(p: Parser) -> Parser {
    b::with_antiquot(
        &b::mk_antiquot(
            &LString::new("interpolatedStr"),
            &interpolated_str_kind(),
            true,
            false,
        ),
        &interpolated_str_no_antiquot(p),
    )
}
