//! Port of `Lean.Compiler.NameMangling` (`src/Lean/Compiler/NameMangling.lean`): the C symbols of
//! Lean declarations (`Name.mangle`), the module initializer and package symbol names, and the
//! inverse (`Name.demangle`), on Lean's objects. The rules are `slean_base::symbol`'s.

use lean_obj::LString;
use lean_types::init::prelude::{Name, NameApi, NameView};
use lean_types::lean::setup::IRPhases;
use lean_types::{Option as LOption, OptionApi};
use slean_base::symbol::{self, Phases, Symbol};

/// `String.Internal.mangle`: letters and digits stay, `_` doubles, every other character becomes
/// `_x`, `_u` or `_U` and its code point in 2, 4 or 8 lowercase hexadecimal digits.
#[lean_obj::lean_export("String.Internal.mangle", boxed)]
pub fn string_internal_mangle(s: &LString) -> LString {
    let mut out = String::with_capacity(s.as_str().len());
    symbol::text(s.as_str(), &mut out);
    LString::new(&out)
}

/// Writes the symbol of `n`: its parts, from the first on.
fn write_symbol(n: &Name, symbol: &mut Symbol<'_>) {
    match n.view() {
        NameView::Anonymous => {}
        NameView::Str { pre, str } => {
            write_symbol(pre, symbol);
            symbol.text(str.as_str());
        }
        NameView::Num { pre, i } => {
            lean_types::names::numbers_show(n);
            write_symbol(pre, symbol);
            match i.to_small() {
                Some(i) => symbol.number(i as u64),
                None => symbol.digits(&i.to_string()),
            }
        }
        NameView::_Phantom(..) => unreachable!(),
    }
}

/// `Lean.Name.mangle` on Rust strings: `pre` followed by the mangled name (in a string sized
/// for the usual symbol, not grown from the prefix's).
pub fn name_mangle_str(n: &Name, pre: &str) -> String {
    let mut out = String::with_capacity(pre.len() + 96);
    out.push_str(pre);
    write_symbol(n, &mut Symbol::new(&mut out));
    out
}

/// `Lean.Name.mangle`.
#[lean_obj::lean_export("Lean.Name.mangle")]
pub fn name_mangle(n: Name, pre: LString) -> LString {
    let mut out = String::new();
    write_symbol(&n, &mut Symbol::new(&mut out));
    pre.append(&out)
}

/// `Lean.mkMangledBoxedName`: the mangled name of `mkBoxedName nm` from the mangled name of `nm`.
#[lean_obj::lean_export("Lean.mkMangledBoxedName", symbol = "lean_mk_mangled_boxed_name")]
pub fn mk_mangled_boxed_name(s: LString) -> LString {
    LString::new(&symbol::boxed(s.as_str()))
}

fn package(pkg_q: &LOption<LString>) -> Option<&str> {
    pkg_q.get().map(LString::as_str)
}

/// `Lean.mkModuleInitializationStem`.
#[lean_obj::lean_export("Lean.mkModuleInitializationStem", boxed)]
pub fn mk_module_initialization_stem(module_name: Name, pkg_q: &LOption<LString>) -> LString {
    LString::new(&name_mangle_str(
        &module_name,
        &symbol::stem_prefix(package(pkg_q)),
    ))
}

/// `Lean.mkModuleInitializationPrefix`.
#[lean_obj::lean_export("Lean.mkModuleInitializationPrefix", boxed, repr(x0 = u8))]
pub fn mk_module_initialization_prefix(phases: IRPhases) -> LString {
    LString::new(symbol::phase_prefix(of_lean(phases)))
}

fn of_lean(phases: IRPhases) -> Phases {
    match phases {
        IRPhases::Comptime => Phases::Comptime,
        IRPhases::Runtime => Phases::Runtime,
        IRPhases::All => Phases::All,
    }
}

/// `Lean.mkModuleInitializationFunctionName`.
#[lean_obj::lean_export("Lean.mkModuleInitializationFunctionName", boxed, repr(x2 = u8))]
pub fn mk_module_initialization_function_name(
    module_name: Name,
    pkg_q: &LOption<LString>,
    phases: IRPhases,
) -> LString {
    let prefix = symbol::initializer_prefix(package(pkg_q), of_lean(phases));
    LString::new(&name_mangle_str(&module_name, &prefix))
}

/// `Lean.mkPackageSymbolPrefix`.
#[lean_obj::lean_export("Lean.mkPackageSymbolPrefix", boxed)]
pub fn mk_package_symbol_prefix(pkg_q: &LOption<LString>) -> LString {
    LString::new(&symbol::package_prefix(package(pkg_q)))
}

/// `Lean.Name.demangle` on a Rust string.
pub fn demangle_str(s: &str) -> Name {
    symbol::read(s, Name::anonymous(), lean_types::names::with)
}

/// `Lean.Name.demangle`: the name `s = Name.mangle n ""` was produced from.
#[lean_obj::lean_export("Lean.Name.demangle", boxed)]
pub fn name_demangle(s: &LString) -> Name {
    demangle_str(s.as_str())
}

/// `Lean.Name.demangle?` on a Rust string.
pub fn demangle_q_str(s: &str) -> Option<Name> {
    symbol::read_exactly(s, Name::anonymous(), lean_types::names::with)
}

/// `Lean.Name.demangle?`: the demangled name, if `s` is the result of `Name.mangle _ ""`.
#[lean_obj::lean_export("Lean.Name.demangle?", boxed)]
pub fn name_demangle_q(s: &LString) -> LOption<Name> {
    LOption::from_option(demangle_q_str(s.as_str()))
}

/// This module's closed constants (spec 016): compiled Rust, each computed once, on first
/// use, and kept persistent.
pub mod lean_consts {
    use lean_obj::cst::boxed;
    lean_obj::lean_const! { #[lean_obj::lean_export("_private.Lean.Compiler.NameMangling.0.Lean.Name.demangleAux.match_1.splitter._redArg._boxed_const_1", module = "Lean.Compiler.NameMangling")] pub c_l_private_lean_compiler_namemangling_0_lean_name_demangleaux_match_1_splitter_redarg_boxed_const_1 "_private.Lean.Compiler.NameMangling.0.Lean.Name.demangleAux.match_1.splitter._redArg._boxed_const_1" = {
        let x_1 = 85u32;
        boxed(x_1 as usize)
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("_private.Lean.Compiler.NameMangling.0.Lean.Name.demangleAux.match_4.splitter._redArg._boxed_const_1", module = "Lean.Compiler.NameMangling")] pub c_l_private_lean_compiler_namemangling_0_lean_name_demangleaux_match_4_splitter_redarg_boxed_const_1 "_private.Lean.Compiler.NameMangling.0.Lean.Name.demangleAux.match_4.splitter._redArg._boxed_const_1" = {
        let x_1 = 117u32;
        boxed(x_1 as usize)
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("_private.Lean.Compiler.NameMangling.0.Lean.Name.demangleAux.match_6.splitter._redArg._boxed_const_1", module = "Lean.Compiler.NameMangling")] pub c_l_private_lean_compiler_namemangling_0_lean_name_demangleaux_match_6_splitter_redarg_boxed_const_1 "_private.Lean.Compiler.NameMangling.0.Lean.Name.demangleAux.match_6.splitter._redArg._boxed_const_1" = {
        let x_1 = 120u32;
        boxed(x_1 as usize)
    } }
}
