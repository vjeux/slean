//! Unit tests of the safe parser port's pure helpers, on slean-rt's own runtime.

use lean_obj::{LArray, Nat, Value};
use lean_types::lean::parser::types::{SyntaxStack, SyntaxStackApi};
use slean_lean::parser::safe::{entries, entries2};
use slean_rt as _;

// Lean's `Init` is not linked into the tests, and the runtime's panic path needs this symbol.
#[unsafe(no_mangle)]
extern "C" fn lean_io_eprintln(_s: *mut std::ffi::c_void) -> *mut std::ffi::c_void {
    1 as *mut std::ffi::c_void // lean_box(0)
}

/// spec 024 FR4: the safe port's `SyntaxStack.toSubarray` clamps `drop` to the stack's size as
/// `Array.toSubarray` does.
#[test]
fn to_subarray_clamps_its_start() {
    let st = SyntaxStack::mk(LArray::new(), Nat::small(3));
    let sub = entries::syntax_stack_to_subarray(st);
    let c = sub.as_obj().ctor().expect("a Subarray");
    assert_eq!(c.field(1).unbox(), Some(0));
    assert_eq!(c.field(2).unbox(), Some(0));
}

/// spec 024 FR1: `{` is quotable in interpolated strings, as are the default escapes.
#[test]
fn interpolant_quotable_chars() {
    for c in ['{', '\\', '"', '\'', 'r', 'n', 't'] {
        assert!(entries2::is_quotable_char_for_str_interpolant(c), "{c}");
    }
    assert!(!entries2::is_quotable_char_for_str_interpolant('}'));
}

/// A parser context whose fields `adaptCacheableContextFn` never reads are placeholders.
fn placeholder_context() -> lean_types::lean::parser::types::ParserContext {
    use lean_obj::{LString, Obj};
    use lean_types::init::prelude::PosRawApi;
    use lean_types::lean::parser::types::{
        CacheableParserContext, CacheableParserContextApi, InputContext, InputContextApi,
        ParserContext, ParserContextApi, ParserContextCore, ParserContextCoreApi,
        ParserModuleContext, ParserModuleContextApi,
    };
    use lean_types::{List, ListApi, Option as LOption, OptionApi};
    let input = InputContext::mk(
        LString::new(""),
        LString::new("<test>"),
        Value::from_obj(Obj::boxed(0)),
        lean_types::init::prelude::PosRaw::mk(Nat::small(0)),
    );
    let module = ParserModuleContext::mk(
        Value::from_obj(Obj::boxed(0)),
        Value::from_obj(Obj::boxed(0)),
        lean_types::init::prelude::Name::from_obj(Obj::boxed(0)),
        List::nil(),
    );
    let cacheable = CacheableParserContext::mk(
        Nat::small(0),
        Nat::small(0),
        false,
        LOption::none(),
        LArray::new(),
    );
    ParserContext::mk(ParserContextCore::mk(
        input,
        module,
        cacheable,
        Value::from_obj(Obj::boxed(0)),
    ))
}

/// spec 024 FR12: `adaptCacheableContextFn f p c s` (and `adaptUncacheableContextFn`) release
/// `f` before `p` runs, as compiled Lean's `lean_apply_1` consumes it. `withPosition`'s `f`
/// captures the parser state; alive during `p`, it shared the state, so that each push and
/// parser-cache insert of `p` copied the whole syntax stack and cache: a list of n structure
/// instances parsed in O(n²) (Refs.lean's 152k entries: hours). Here `f` captures an object and
/// `p` records how many references that object has while it runs: `probe` and `p`'s own.
#[test]
fn adapt_context_fns_release_their_function_before_the_parser() {
    use lean_obj::closure::Closure;
    use lean_types::lean::parser::types::ParserState;
    use std::cell::Cell;
    use std::rc::Rc;
    for uncacheable in [false, true] {
        let captured = LArray::<Nat>::from_vec(vec![Nat::small(1)]).into_obj();
        let probe = captured.clone();
        let f = Closure::from_fn_local(1, move |args| {
            let _keep = &captured;
            args.into_iter().next().expect("the context")
        });
        let seen = Rc::new(Cell::new(-1));
        let (seen_in_p, probe_in_p) = (seen.clone(), probe.clone());
        let p = Closure::from_fn_local(2, move |args| {
            seen_in_p.set(probe_in_p.rc());
            args.into_iter().nth(1).expect("the state")
        });
        let s = {
            use lean_types::init::prelude::PosRawApi;
            use lean_types::lean::parser::types::ParserStateApi;
            use lean_types::{Option as LOption, OptionApi};
            ParserState::mk(
                SyntaxStack::mk(LArray::new(), Nat::small(0)),
                Nat::small(0),
                lean_types::init::prelude::PosRaw::mk(Nat::small(0)),
                slean_lean::parser::safe::types::init_cache_for_input(&lean_obj::LString::new("")),
                LOption::none(),
                LArray::new(),
            )
        };
        let _ = if uncacheable {
            entries::adapt_uncacheable_context_fn(
                f.into_obj(),
                p.into_obj(),
                placeholder_context(),
                s,
            )
        } else {
            entries::adapt_cacheable_context_fn(
                f.into_obj(),
                p.into_obj(),
                placeholder_context(),
                s,
            )
        };
        assert_eq!(seen.get(), 2, "uncacheable: {uncacheable}");
    }
}
