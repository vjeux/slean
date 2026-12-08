//! What the parser ports need on top of the generated views (`lean_abi`): container operations
//! not in its runtime yet, a view of `Substring.PosRaw` (its name collides with `String.Pos.PosRaw` in
//! the generator), positions as `usize`, and running `ParserFn` closures.

use lean_abi::init::prelude::{Name, PosRaw, SourceInfo, SubstringRaw, Syntax};
use lean_abi::lean::parser::types::{
    CacheableParserContext, InputContext, ParserContext, ParserContextCore, ParserModuleContext,
    ParserState,
};
use lean_abi::{Array, Closure, Handle, List, Nat, Str};
use slean_rt::lean::*;

pub type O = *mut lean_object;

/// A new reference to the borrowed object `o`, typed.
#[inline(always)]
pub unsafe fn borrowed<T: Handle>(o: O) -> T {
    unsafe {
        lean_inc(o);
        T::from_raw(o)
    }
}

/// The borrowed object `*slot` as `&T`.
#[inline(always)]
pub unsafe fn view<T: Handle>(slot: &O) -> &T {
    unsafe { &*(slot as *const O as *const T) }
}

/// A `Nat` from a `usize`.
#[inline(always)]
pub fn nat(n: usize) -> Nat {
    unsafe { Nat::from_raw(lean_usize_to_nat(n)) }
}

/// A position from a byte index.
#[inline(always)]
pub fn pos(n: usize) -> PosRaw {
    PosRaw::mk(nat(n))
}

pub trait NatExt {
    /// The value, saturating at `usize::MAX` (sizes and positions always fit).
    fn val(&self) -> usize;
    fn nat_eq(&self, other: &Self) -> bool;
    fn nat_le(&self, other: &Self) -> bool;
}

impl NatExt for Nat {
    #[inline(always)]
    fn val(&self) -> usize {
        self.small().unwrap_or(usize::MAX)
    }
    #[inline(always)]
    fn nat_eq(&self, other: &Nat) -> bool {
        unsafe { lean_nat_dec_eq(self.as_raw(), other.as_raw()) != 0 }
    }
    #[inline(always)]
    fn nat_le(&self, other: &Nat) -> bool {
        unsafe { lean_nat_dec_le(self.as_raw(), other.as_raw()) != 0 }
    }
}

impl NatExt for PosRaw {
    #[inline(always)]
    fn val(&self) -> usize {
        self.byte_idx().val()
    }
    #[inline(always)]
    fn nat_eq(&self, other: &PosRaw) -> bool {
        self.byte_idx().nat_eq(other.byte_idx())
    }
    #[inline(always)]
    fn nat_le(&self, other: &PosRaw) -> bool {
        self.byte_idx().nat_le(other.byte_idx())
    }
}

pub trait NameExt {
    /// `Name.mkStr p s`.
    fn mk_str(self, s: &str) -> Name;
    /// The name of dotted components, e.g. `Name::of(&["Lean", "Parser"])`.
    fn of(parts: &[&str]) -> Name;
    fn name_eq(&self, other: &Name) -> bool;
}

impl NameExt for Name {
    fn mk_str(self, s: &str) -> Name {
        Name::str(self, Str::new(s))
    }
    fn of(parts: &[&str]) -> Name {
        parts.iter().fold(Name::anonymous(), |n, p| n.mk_str(p))
    }
    #[inline(always)]
    fn name_eq(&self, other: &Name) -> bool {
        unsafe { lean_name_eq(self.as_raw(), other.as_raw()) != 0 }
    }
}

pub trait ArrayExt<T> {
    /// `as[i]` (in bounds).
    fn at(&self, i: usize) -> &T;
    fn ptr_eq(&self, other: &Self) -> bool;
}

impl<T: Handle> ArrayExt<T> for Array<T> {
    #[inline(always)]
    fn at(&self, i: usize) -> &T {
        unsafe { view(&*lean_array_cptr(self.as_raw()).add(i)) }
    }
    #[inline(always)]
    fn ptr_eq(&self, other: &Self) -> bool {
        self.as_raw() == other.as_raw()
    }
}

pub trait OptionExt {
    fn is_none(&self) -> bool;
}

impl<T: Handle> OptionExt for lean_abi::Option<T> {
    #[inline(always)]
    fn is_none(&self) -> bool {
        lean_is_scalar(self.as_raw())
    }
}

// ---------------------------------------------------------------------------------------------
// Syntax helpers

/// `Syntax.ident info rawVal val []`.
pub fn mk_ident(info: SourceInfo, raw_val: SubstringRaw, val: Name) -> Syntax {
    Syntax::ident(info, raw_val, val, List::nil())
}

/// `s.toString` of a `Substring.Raw`.
pub fn substring_to_str(s: &SubstringRaw) -> Str {
    unsafe {
        Str::from_raw(lean_string_utf8_extract(
            s.str().as_raw(),
            s.start_pos().as_raw(),
            s.stop_pos().as_raw(),
        ))
    }
}

// ---------------------------------------------------------------------------------------------
// Parser functions and contexts

/// A `ParserFn` closure of the C function `f(fixed..., c, s)` (everything owned).
pub fn parser_fn(f: *const (), fixed: Vec<O>) -> Closure {
    closure(f, fixed.len() as u32 + 2, fixed)
}

/// A closure of the C function `f` with arity `arity` and the given (owned) fixed arguments.
pub fn closure(f: *const (), arity: u32, fixed: Vec<O>) -> Closure {
    unsafe {
        let c = lean_alloc_closure(f as *mut core::ffi::c_void, arity, fixed.len() as u32);
        for (i, x) in fixed.into_iter().enumerate() {
            lean_closure_set(c, i as u32, x);
        }
        Closure::from_raw(c)
    }
}

pub trait ParserFnExt {
    /// Runs the parser function (the closure takes `c` and `s` owned).
    fn run(&self, c: &ParserContext, s: ParserState) -> ParserState;
}

impl ParserFnExt for Closure {
    #[inline]
    fn run(&self, c: &ParserContext, s: ParserState) -> ParserState {
        unsafe {
            ParserState::from_raw(lean_apply_2(
                self.clone().into_raw(),
                c.clone().into_raw(),
                s.into_raw(),
            ))
        }
    }
}

/// Field access through `ParserContext` (a single-field structure over `ParserContextCore`).
pub trait ParserContextExt {
    fn input(&self) -> &InputContext;
    fn module(&self) -> &ParserModuleContext;
    fn cacheable(&self) -> &CacheableParserContext;
    fn prec(&self) -> &Nat;
    fn with_input(self, ic: InputContext) -> ParserContext;
    fn with_cacheable(self, cc: CacheableParserContext) -> ParserContext;
}

impl ParserContextExt for ParserContext {
    #[inline(always)]
    fn input(&self) -> &InputContext {
        self.to_parser_context_core().to_input_context()
    }
    #[inline(always)]
    fn module(&self) -> &ParserModuleContext {
        self.to_parser_context_core().to_parser_module_context()
    }
    #[inline(always)]
    fn cacheable(&self) -> &CacheableParserContext {
        self.to_parser_context_core().to_cacheable_parser_context()
    }
    #[inline(always)]
    fn prec(&self) -> &Nat {
        self.cacheable().prec()
    }
    fn with_input(self, ic: InputContext) -> ParserContext {
        ParserContext::mk(self.0.with_to_input_context(ic))
    }
    fn with_cacheable(self, cc: CacheableParserContext) -> ParserContext {
        ParserContext::mk(self.0.with_to_cacheable_parser_context(cc))
    }
}

/// `ParserContextCore` used where Lean takes a `ParserContext` (the same object).
pub fn core_of(c: &ParserContext) -> &ParserContextCore {
    c.to_parser_context_core()
}

/// An exclusive version of the owned constructor cell `o` (`o` itself when exclusive, else a
/// shallow copy with new references to its fields).
pub unsafe fn own_cell(o: O) -> O {
    unsafe {
        if lean_is_exclusive(o) {
            return o;
        }
        let n = lean_ctor_num_objs(o) as u32;
        let ssz =
            lean_object_byte_size(o) - core::mem::size_of::<lean_ctor_object>() - 8 * n as usize;
        let r = lean_alloc_ctor(lean_ptr_tag(o) as u32, n, ssz as u32);
        for i in 0..n {
            let v = lean_ctor_get(o, i);
            lean_inc(v);
            lean_ctor_set(r, i, v);
        }
        if ssz > 0 {
            core::ptr::copy_nonoverlapping(
                lean_ctor_obj_cptr(o).add(n as usize) as *const u8,
                lean_ctor_obj_cptr(r).add(n as usize) as *mut u8,
                ssz,
            );
        }
        lean_dec_ref(o);
        r
    }
}

/// The fields `info rawVal val` of `Syntax.ident`, borrowed.
pub fn ident_view(stx: &Syntax) -> core::option::Option<(&SourceInfo, &SubstringRaw, &Name)> {
    match stx.view() {
        lean_abi::init::prelude::SyntaxView::Ident {
            info, raw_val, val, ..
        } => Some((info, raw_val, val)),
        _ => None,
    }
}
