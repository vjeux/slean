//! Helpers shared by the ports: the calling conventions of compiled code.

use slean_rt::lean::*;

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
