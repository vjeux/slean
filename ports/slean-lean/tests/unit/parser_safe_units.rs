//! Unit tests of the safe parser port's pure helpers, on slean-rt's own runtime.

use lean_obj::{LArray, Nat, Value};
use lean_types::lean::parser::types::{SyntaxStack, SyntaxStackApi};
use slean_lean::parser::safe::{entries, entries2};
use slean_rt as _;

/// spec 023 FR62: the safe port's `SyntaxStack.toSubarray` clamps `drop` to the stack's size as
/// `Array.toSubarray` does.
#[test]
fn to_subarray_clamps_its_start() {
    let st = SyntaxStack::mk(LArray::new(), Nat::small(3));
    let sub = entries::syntax_stack_to_subarray(st);
    let c = sub.as_obj().ctor().expect("a Subarray");
    assert_eq!(c.field(1).unbox(), Some(0));
    assert_eq!(c.field(2).unbox(), Some(0));
}

/// spec 023 FR59: `{` is quotable in interpolated strings, as are the default escapes.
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

/// spec 023 FR67: `adaptCacheableContextFn f p c s` (and `adaptUncacheableContextFn`) release
/// `f` before `p` runs, as compiled Lean's `lean_apply_1` consumes it. `withPosition`'s `f`
/// captures the parser state; alive during `p`, it shared the state, so that each push and
/// parser-cache insert of `p` copied the whole syntax stack and cache: a list of n structure
/// instances parsed in O(n²) (Refs.lean's 152k entries: hours). Here `f` captures an object and
/// `p` records how many references that object has while it runs: `probe` and `p`'s own.
#[test]
fn adapt_context_fns_release_their_function_before_the_parser() {
    use lean_obj::closure::Closure;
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
        let s = empty_state();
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

/// A parser state at the start of an empty input.
fn empty_state() -> lean_types::lean::parser::types::ParserState {
    use lean_types::init::prelude::PosRawApi;
    use lean_types::lean::parser::types::{ParserState, ParserStateApi};
    use lean_types::{Option as LOption, OptionApi};
    ParserState::mk(
        SyntaxStack::mk(LArray::new(), Nat::small(0)),
        Nat::small(0),
        lean_types::init::prelude::PosRaw::mk(Nat::small(0)),
        slean_lean::parser::safe::types::init_cache_for_input(&lean_obj::LString::new("")),
        LOption::none(),
        LArray::new(),
    )
}

/// spec 023 FR91: `andthenFn` and `nodeFn` hand their context on as compiled Lean does: the last
/// parser to run holds the caller's only reference to it (`andthenFn`'s first parser a second one,
/// the copy its second parser gets), and each parser runs once, in order.
#[test]
fn combinators_hand_on_their_closures_and_context() {
    use lean_obj::closure::Closure;
    use std::cell::RefCell;
    use std::rc::Rc;
    let seen = Rc::new(RefCell::new(Vec::new()));
    let probe = |tag: &'static str| {
        let seen = seen.clone();
        Closure::from_fn_local(2, move |args| {
            seen.borrow_mut().push((tag, args[0].rc()));
            args.into_iter().nth(1).expect("the state")
        })
    };
    let (p, q, n) = (probe("p"), probe("q"), probe("n"));
    let _ = entries::andthen_fn(
        p.into_obj(),
        q.into_obj(),
        placeholder_context(),
        empty_state(),
    );
    let kind = <lean_types::init::prelude::Name as lean_types::init::prelude::NameApi>::anonymous();
    let _ = entries::node_fn(kind, n.into_obj(), placeholder_context(), empty_state());
    assert_eq!(*seen.borrow(), vec![("p", 2), ("q", 1), ("n", 1)]);
}

/// spec 023 FR90: `collect` (a parser's kinds) applies each collector its info composes once: a
/// collector that composed parts share is applied once, where applying the composition directly
/// applies it at each of its uses; a parser's tokens are collected in full (`tokens_of`), repeats
/// and order included.
#[test]
fn a_shared_collector_is_applied_once_per_collect() {
    use lean_obj::{LString, Obj};
    use lean_types::lean::parser::types::{ParserInfo, ParserInfoApi};
    use lean_types::{List, ListApi};
    use slean_lean::parser::safe::imports::{andthen_info_lam_0_pap, andthen_info_lam_1_pap};
    use std::sync::atomic::{AtomicUsize, Ordering};
    static APPLIED: AtomicUsize = AtomicUsize::new(0);
    // `fun tks => "x" :: tks`, counting its applications.
    let leaf = lean_obj::closure::Closure::from_fn_with(Vec::new(), 1, |_, mut args| {
        APPLIED.fetch_add(1, Ordering::SeqCst);
        let tks = List::<LString>::from_obj(args.pop().expect("the tokens"));
        List::cons(LString::new("x"), tks).into_obj()
    });
    let tokens = |o: Obj| {
        List::<LString>::from_obj(o)
            .iter()
            .map(|s| s.as_str().to_string())
            .collect::<Vec<_>>()
    };
    let nil = || List::<LString>::nil().into_obj();
    // `andthenInfo`'s collectKinds over the leaf twice, then over that and the leaf again: the leaf
    // is reached three times.
    let pair = andthen_info_lam_1_pap(leaf.clone().into_obj(), leaf.clone().into_obj());
    let root = andthen_info_lam_1_pap(pair.into_obj(), leaf.clone().into_obj());
    assert_eq!(tokens(root.apply1(nil())), vec!["x", "x", "x"]);
    assert_eq!(APPLIED.swap(0, Ordering::SeqCst), 3);
    let once = slean_lean::parser::safe::lams::collect(root.as_obj(), nil());
    assert_eq!(APPLIED.swap(0, Ordering::SeqCst), 1);
    assert_eq!(tokens(once), vec!["x"]);
    // The same over collectTokens: every token, as Lean's walk collects them.
    let pair = andthen_info_lam_0_pap(leaf.clone().into_obj(), leaf.clone().into_obj());
    let root = andthen_info_lam_0_pap(pair.into_obj(), leaf.into_obj());
    let info = ParserInfo::mk(
        root.into_obj(),
        Obj::boxed(0),
        Value::from_obj(Obj::boxed(0)),
    );
    let all = slean_lean::parser::safe::lams::tokens_of(&info);
    assert_eq!(tokens(all.into_obj()), vec!["x", "x", "x"]);
    assert_eq!(APPLIED.load(Ordering::SeqCst), 3);
}
