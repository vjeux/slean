//! Formatters and parenthesizers that run without Lean's closure application.
//!
//! A formatter is a Lean closure (`Formatter := FormatterM Unit`), and running one through
//! `Closure::call` builds the application's argument array, takes a reference on each context
//! argument, goes through `lean_apply_m` and the closure's trampoline, and allocates and decodes an
//! `EST.Out` for the result. The formatters generated from Lean's parser modules (slean-grammar's
//! `gen_pp`) that capture nothing are persistent closures over a plain Rust function (their
//! `PP_C*` statics, compiled Lean's closed terms): those register here, by object address (a
//! persistent object is never freed, so its address names one closure for the life of the
//! process), and [`crate::pp::formatter::run`] and [`crate::pp::parenthesizer::run`] call the function
//! directly with their own handle. The result is the same: the function is the closure's body.

use lean_obj::Obj;
use lean_types::lean::exception::Exception;
use lean_types::monad::{FormatterM, ParenthesizerM};
use slean_base::hash::table::FxHashMap;
use slean_base::sync::{OnceLock, RwLock};

/// The body of a persistent formatter closure.
pub type DirectFormatter = fn(&mut FormatterM<'_>) -> Result<(), Exception>;

/// The body of a persistent parenthesizer closure.
pub type DirectParenthesizer = fn(&mut ParenthesizerM<'_>) -> Result<(), Exception>;

fn formatters() -> &'static RwLock<FxHashMap<usize, DirectFormatter>> {
    static M: OnceLock<RwLock<FxHashMap<usize, DirectFormatter>>> = OnceLock::new();
    M.get_or_init(Default::default)
}

fn parenthesizers() -> &'static RwLock<FxHashMap<usize, DirectParenthesizer>> {
    static M: OnceLock<RwLock<FxHashMap<usize, DirectParenthesizer>>> = OnceLock::new();
    M.get_or_init(Default::default)
}

/// The address naming the closure `c` in the registries.
fn key(c: &Obj) -> usize {
    lean_obj::ffi::as_raw(c) as usize
}

/// Registers `f` as the body of the closure `c`, which must be persistent (never freed) by the
/// time anything runs it: a `LeanLazy` static's value. No other object can ever take its address.
pub fn register_formatter(c: &Obj, f: DirectFormatter) {
    formatters()
        .write()
        .expect("direct formatters")
        .insert(key(c), f);
}

/// Registers `f` as the body of the persistent parenthesizer closure `c`.
pub fn register_parenthesizer(c: &Obj, f: DirectParenthesizer) {
    parenthesizers()
        .write()
        .expect("direct parenthesizers")
        .insert(key(c), f);
}

/// The body of the formatter closure `c`, if it is a registered persistent one (found once in the
/// shared registry, then in this thread's own copy, without a lock).
pub fn formatter(c: &Obj) -> Option<DirectFormatter> {
    thread_local! {
        static SEEN: std::cell::RefCell<FxHashMap<usize, DirectFormatter>> =
            std::cell::RefCell::new(FxHashMap::default());
    }
    let k = key(c);
    if let Some(f) = SEEN.with(|s| s.borrow().get(&k).copied()) {
        return Some(f);
    }
    let f = formatters()
        .read()
        .expect("direct formatters")
        .get(&k)
        .copied()?;
    SEEN.with(|s| s.borrow_mut().insert(k, f));
    Some(f)
}

/// The body of the parenthesizer closure `c`, if it is a registered persistent one.
pub fn parenthesizer(c: &Obj) -> Option<DirectParenthesizer> {
    thread_local! {
        static SEEN: std::cell::RefCell<FxHashMap<usize, DirectParenthesizer>> =
            std::cell::RefCell::new(FxHashMap::default());
    }
    let k = key(c);
    if let Some(f) = SEEN.with(|s| s.borrow().get(&k).copied()) {
        return Some(f);
    }
    let f = parenthesizers()
        .read()
        .expect("direct parenthesizers")
        .get(&k)
        .copied()?;
    SEEN.with(|s| s.borrow_mut().insert(k, f));
    Some(f)
}
