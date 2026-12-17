//! The startup of `Init` and `Std` in Rust (elaborator core; spec 002 FR29): the registrations their
//! `builtin_*` attributes make (`@[builtin_init]`, `@[builtin_doc]`, `@[builtin_macro]`, ... on Init
//! and Std declarations: run by Lean's generated initializers today), then `initialize_Init` and
//! `initialize_Std` themselves, once every module they initialize is Rust. Registrations follow
//! spec 002 DEC-11 (Rust attributes on the ported functions), one initFn per function (FR24).
