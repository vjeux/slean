//! Helpers shared by the ports: Lean names and the calling conventions of compiled code.

use slean_rt::lean::*;

unsafe extern "C" {
    // `Init` (stays Lean): `Name.str` with its cached hash; both arguments owned.
    fn l_Lean_Name_str___override(p: *mut lean_object, s: *mut lean_object) -> *mut lean_object;
}

/// The hierarchical name with the given components (`Lean.Grind.Ring` is
/// `["Lean", "Grind", "Ring"]`), built with Lean's own `Name.str`, so it hashes and compares like
/// the compiled modules' closed names. Persistent: built once by a module initializer, where the
/// compiled module has a static object.
pub unsafe fn persistent_name(parts: &[&'static str]) -> *mut lean_object {
    unsafe { Names::new().name(parts) }
}

/// Persistent names built the way a compiled module's closed names are: each component string
/// is one object shared by every name of the module that uses it, while each name has its own
/// `Name.str` cells. (Results that contain these names then have the sharing of the compiled
/// module's results.)
#[derive(Default)]
pub struct Names {
    strings: Vec<(&'static str, *mut lean_object)>,
}

impl Names {
    pub fn new() -> Names {
        Names::default()
    }

    unsafe fn string(&mut self, s: &'static str) -> *mut lean_object {
        if let Some(&(_, o)) = self.strings.iter().find(|(t, _)| *t == s) {
            return o;
        }
        unsafe {
            let o = lean_mk_string_from_bytes(s.as_ptr().cast(), s.len());
            lean_mark_persistent(o);
            self.strings.push((s, o));
            o
        }
    }

    /// The name with these components (persistent).
    pub unsafe fn name(&mut self, parts: &[&'static str]) -> *mut lean_object {
        unsafe {
            let mut n = lean_box(0);
            for p in parts {
                n = l_Lean_Name_str___override(n, self.string(p));
            }
            lean_mark_persistent(n);
            n
        }
    }
}

unsafe extern "C" {
    // `Init.Control.Id`: the fields of `Id`'s `Monad` instance.
    fn l_Id_instMonad___lam__0(
        a: *mut lean_object,
        b: *mut lean_object,
        c: *mut lean_object,
        d: *mut lean_object,
    ) -> *mut lean_object;
    fn l_Id_instMonad___lam__1___boxed(
        a: *mut lean_object,
        b: *mut lean_object,
        c: *mut lean_object,
        d: *mut lean_object,
    ) -> *mut lean_object;
    fn l_Id_instMonad___lam__2___boxed(
        a: *mut lean_object,
        b: *mut lean_object,
    ) -> *mut lean_object;
    fn l_Id_instMonad___lam__3(
        a: *mut lean_object,
        b: *mut lean_object,
        c: *mut lean_object,
        d: *mut lean_object,
    ) -> *mut lean_object;
    fn l_Id_instMonad___lam__4___boxed(
        a: *mut lean_object,
        b: *mut lean_object,
        c: *mut lean_object,
        d: *mut lean_object,
    ) -> *mut lean_object;
    fn l_Id_instMonad___lam__5___boxed(
        a: *mut lean_object,
        b: *mut lean_object,
        c: *mut lean_object,
        d: *mut lean_object,
    ) -> *mut lean_object;
    fn l_Id_instMonad___lam__6(
        a: *mut lean_object,
        b: *mut lean_object,
        c: *mut lean_object,
        d: *mut lean_object,
    ) -> *mut lean_object;
}

use slean_leanobj::statics::{StaticClosure, StaticCtor, SyncPtr};
use std::ffi::c_void;

static ID_MAP: StaticClosure = StaticClosure::new(l_Id_instMonad___lam__0 as *const c_void, 4);
static ID_MAP_CONST: StaticClosure =
    StaticClosure::new(l_Id_instMonad___lam__1___boxed as *const c_void, 4);
static ID_PURE: StaticClosure =
    StaticClosure::new(l_Id_instMonad___lam__2___boxed as *const c_void, 2);
static ID_SEQ: StaticClosure = StaticClosure::new(l_Id_instMonad___lam__3 as *const c_void, 4);
static ID_SEQ_LEFT: StaticClosure =
    StaticClosure::new(l_Id_instMonad___lam__4___boxed as *const c_void, 4);
static ID_SEQ_RIGHT: StaticClosure =
    StaticClosure::new(l_Id_instMonad___lam__5___boxed as *const c_void, 4);
static ID_BIND: StaticClosure = StaticClosure::new(l_Id_instMonad___lam__6 as *const c_void, 4);
static ID_FUNCTOR: StaticCtor<2, 0> =
    StaticCtor::new(0, [SyncPtr::of(&ID_MAP), SyncPtr::of(&ID_MAP_CONST)], []);
static ID_APPLICATIVE: StaticCtor<5, 0> = StaticCtor::new(
    0,
    [
        SyncPtr::of(&ID_FUNCTOR),
        SyncPtr::of(&ID_PURE),
        SyncPtr::of(&ID_SEQ),
        SyncPtr::of(&ID_SEQ_LEFT),
        SyncPtr::of(&ID_SEQ_RIGHT),
    ],
    [],
);

/// `Id`'s `Monad` instance, as compiled modules build it statically (for `Id.run do`, `for … in`
/// over pure collections and `instInhabitedOfMonad`).
pub static ID_MONAD: StaticCtor<2, 0> =
    StaticCtor::new(0, [SyncPtr::of(&ID_APPLICATIVE), SyncPtr::of(&ID_BIND)], []);
