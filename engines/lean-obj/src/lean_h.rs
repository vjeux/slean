//! Entry points of the runtime that ported code calls by themselves.

use crate::Obj;

crate::import! {
    /// `lean_panic_fn_borrowed` (`panicCore`'s extern: the default borrowed, the message owned): prints the message, and
    /// returns the default.
    pub fn panic_fn_borrowed(default: &Obj, msg: crate::LString) -> Obj = "lean_panic_fn_borrowed";
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::Value as _;
    // The runtime's string entries.
    use slean_rt_full as _;

    /// `panicCore` (`lean_panic_fn_borrowed`) returns the default, which stays the caller's.
    #[test]
    fn panic_returns_the_borrowed_default() {
        let d = crate::LString::new("default").into_obj();
        let r = panic_fn_borrowed(&d, crate::LString::new("lean_h test panic (expected)"));
        assert_eq!(crate::LString::cast_ref(&r).as_str(), "default");
        assert_eq!(crate::LString::cast_ref(&d).as_str(), "default");
    }
}
