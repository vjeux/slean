//! spec 023 FR68: what the generated modules of formatters and parenthesizers are written with (`cargo xtask grammar-gen --emit-pp`), each one invocation, one line an item.

/// The module's functions, laid out one line each by the generator.
macro_rules! pp_fns {
    ($($i:item)*) => {
        $($i)*
    };
}

/// The hoisted closures: `F`ormatters and `P`arenthesizers, each a function of the handle and the
/// persistent static `PP_C*` built from it (`fclo_static`/`pclo_static`).
macro_rules! pp_closures {
    ($($k:ident $s:ident $f:ident |$m:ident| $body:block;)*) => {
        $($crate::pp::generated::pp_closures!(@one $k $s $f $m $body);)*
    };
    (@one F $s:ident $f:ident $m:ident $body:block) => {
        fn $f($m: &mut FormatterM<'_>) -> Result<(), Exception> $body
        static $s: lean_obj::LeanLazyWith<$crate::pp::direct::DirectFormatter, Obj> =
            lean_obj::LeanLazyWith::new($crate::pp::direct::fclo_static, $f);
    };
    (@one P $s:ident $f:ident $m:ident $body:block) => {
        fn $f($m: &mut ParenthesizerM<'_>) -> Result<(), Exception> $body
        static $s: lean_obj::LeanLazyWith<$crate::pp::direct::DirectParenthesizer, Obj> =
            lean_obj::LeanLazyWith::new($crate::pp::direct::pclo_static, $f);
    };
}

/// The name literals, each a persistent static `PP_N*` built once by `name`.
macro_rules! pp_names {
    ($($s:ident = $v:expr;)*) => {
        $(static $s: lean_obj::LeanLazyWith<&'static [&'static str], Name> =
            lean_obj::LeanLazyWith::new($crate::core::rt::names::name, $v);)*
    };
}

/// The string literals, each a persistent static `PP_S*` built once.
macro_rules! pp_strs {
    ($($s:ident = $v:expr;)*) => {
        $(static $s: lean_obj::LeanLazyWith<&'static str, LString> =
            lean_obj::LeanLazyWith::new(LString::new, $v);)*
    };
}

pub(crate) use {pp_closures, pp_fns, pp_names, pp_strs};
