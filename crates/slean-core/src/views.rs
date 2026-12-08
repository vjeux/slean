//! The core types, as `lean_abi` generates them, and what the runtime adds to them: the
//! `update*!` functions (the same objects back when nothing changed, as Lean's `ptrEq`
//! implementations), and small conversions.

pub use lean_abi::init::meta_types::NameGenerator;
pub use lean_abi::init::prelude::{Name, Syntax};
pub use lean_abi::lean::core_m::{
    Cold as CoreContextCold, Context as CoreContext, State as CoreState,
};
pub use lean_abi::lean::data::options::Options;
pub use lean_abi::lean::data::persistent_array::PersistentArray;
pub use lean_abi::lean::environment::LeanEnvironment as Environment;
pub use lean_abi::lean::expr::{BinderInfo, Expr, ExprView, FVarId, MVarId};
pub use lean_abi::lean::level::{Level, LevelView};
pub use lean_abi::lean::message::{MessageDataContext, TraceData, TraceResult};
pub use lean_abi::lean::util::trace::{TraceElem, TraceState};
pub use lean_abi::{Array, Boxed, Handle, List, Nat, Obj, Prod, Str};

use slean_rt::lean::*;

pub type O = *mut lean_object;

/// The handle owning `o`.
///
/// # Safety
/// `o` is a live object of type `T` whose reference the caller gives up.
pub unsafe fn own<T: Handle>(o: O) -> T {
    unsafe { T::from_raw(o) }
}

/// The handle in the slot `o`, borrowed.
///
/// # Safety
/// The slot holds a live object of type `T` for the returned lifetime.
pub unsafe fn borrow<T: Handle>(o: &O) -> &T {
    unsafe { &*(o as *const O as *const T) }
}

/// A new reference to the object behind `x`, as a `T` (a cast between handle types).
pub fn cast<T: Handle>(x: &impl Handle) -> T {
    unsafe {
        lean_inc(x.as_raw());
        T::from_raw(x.as_raw())
    }
}

/// Whether `a` and `b` are the same object.
pub fn ptr_eq(a: &impl Handle, b: &impl Handle) -> bool {
    a.as_raw() == b.as_raw()
}

pub fn nat(n: usize) -> Nat {
    Nat::from_u64(n as u64)
}

/// A small `Nat`'s value.
pub fn nat_value(n: &Nat) -> usize {
    n.small().expect("small Nat")
}

pub fn string(s: &str) -> Str {
    Str::new(s)
}

unsafe extern "C" {
    fn l_Lean_Expr_hasMVar(e: O) -> u8;
    fn l_Lean_Expr_hasExprMVar(e: O) -> u8;
    fn l_Lean_Expr_getAppFn(e: O) -> O;
    fn l_Lean_Expr_hash(e: O) -> u64;
    fn lean_expr_eqv(a: O, b: O) -> u8;
    fn l_Lean_Expr_updateForallE_x21(e: O, d: O, b: O) -> O;
    fn l_Lean_Expr_updateLambdaE_x21(e: O, d: O, b: O) -> O;
    fn l_Lean_Expr_updateLetE_x21(e: O, t: O, v: O, b: O) -> O;
    fn l_Lean_Level_hasMVar(l: O) -> u8;
    fn l_Lean_mkLevelSucc(l: O) -> O;
    fn l_Lean_mkLevelMax_x27(a: O, b: O) -> O;
    fn l_Lean_mkLevelIMax_x27(a: O, b: O) -> O;
    fn l_Lean_PersistentArray_push___redArg(a: O, v: O) -> O;
    fn l_Lean_PersistentArray_append___redArg(a: O, b: O) -> O;
    fn l_Lean_PersistentArray_toArray___redArg(a: O) -> O;
    fn l_Lean_PersistentArray_empty___redArg() -> O;
}

/// What the runtime adds to `Expr`.
pub trait ExprExt {
    fn has_mvar(&self) -> bool;
    fn has_expr_mvar(&self) -> bool;
    /// `e.getAppFn`.
    fn get_app_fn(&self) -> Expr;
    /// The cached structural hash (`Hashable Expr`).
    fn hash_(&self) -> u64;
    /// Structural equality (`BEq Expr`).
    fn eqv(&self, other: &Expr) -> bool;
    fn is_forall(&self) -> bool;
    fn update_app(&self, f: Expr, a: Expr) -> Expr;
    fn update_const(&self, levels: List<Level>) -> Expr;
    fn update_sort(&self, l: Level) -> Expr;
    fn update_mdata(&self, b: Expr) -> Expr;
    fn update_proj(&self, b: Expr) -> Expr;
    fn update_forall(&self, d: Expr, b: Expr) -> Expr;
    fn update_lambda(&self, d: Expr, b: Expr) -> Expr;
    fn update_let(&self, t: Expr, v: Expr, b: Expr) -> Expr;
}

impl ExprExt for Expr {
    fn has_mvar(&self) -> bool {
        unsafe { l_Lean_Expr_hasMVar(self.as_raw()) != 0 }
    }
    fn has_expr_mvar(&self) -> bool {
        unsafe { l_Lean_Expr_hasExprMVar(self.as_raw()) != 0 }
    }
    fn get_app_fn(&self) -> Expr {
        unsafe { own(l_Lean_Expr_getAppFn(self.as_raw())) }
    }
    fn hash_(&self) -> u64 {
        unsafe { l_Lean_Expr_hash(self.as_raw()) }
    }
    fn eqv(&self, other: &Expr) -> bool {
        unsafe { lean_expr_eqv(self.as_raw(), other.as_raw()) != 0 }
    }
    fn is_forall(&self) -> bool {
        matches!(self.view(), ExprView::ForallE { .. })
    }
    fn update_app(&self, f: Expr, a: Expr) -> Expr {
        match self.view() {
            ExprView::App { r#fn, arg } if ptr_eq(r#fn, &f) && ptr_eq(arg, &a) => self.clone(),
            _ => Expr::app(f, a),
        }
    }
    fn update_const(&self, levels: List<Level>) -> Expr {
        match self.view() {
            ExprView::Const { decl_name, us } => {
                if list_ptr_eq(us, &levels) {
                    self.clone()
                } else {
                    Expr::r#const(decl_name.clone(), levels)
                }
            }
            _ => panic!("constant expected"),
        }
    }
    fn update_sort(&self, l: Level) -> Expr {
        match self.view() {
            ExprView::Sort { u } if ptr_eq(u, &l) => self.clone(),
            _ => Expr::sort(l),
        }
    }
    fn update_mdata(&self, b: Expr) -> Expr {
        match self.view() {
            ExprView::Mdata { data_0, expr } => {
                if ptr_eq(expr, &b) {
                    self.clone()
                } else {
                    Expr::mdata(data_0.clone(), b)
                }
            }
            _ => panic!("mdata expected"),
        }
    }
    fn update_proj(&self, b: Expr) -> Expr {
        match self.view() {
            ExprView::Proj {
                type_name,
                idx,
                r#struct,
            } => {
                if ptr_eq(r#struct, &b) {
                    self.clone()
                } else {
                    Expr::proj(type_name.clone(), idx.clone(), b)
                }
            }
            _ => panic!("proj expected"),
        }
    }
    fn update_forall(&self, d: Expr, b: Expr) -> Expr {
        unsafe {
            own(l_Lean_Expr_updateForallE_x21(
                self.clone().into_raw(),
                d.into_raw(),
                b.into_raw(),
            ))
        }
    }
    fn update_lambda(&self, d: Expr, b: Expr) -> Expr {
        unsafe {
            own(l_Lean_Expr_updateLambdaE_x21(
                self.clone().into_raw(),
                d.into_raw(),
                b.into_raw(),
            ))
        }
    }
    fn update_let(&self, t: Expr, v: Expr, b: Expr) -> Expr {
        unsafe {
            own(l_Lean_Expr_updateLetE_x21(
                self.clone().into_raw(),
                t.into_raw(),
                v.into_raw(),
                b.into_raw(),
            ))
        }
    }
}

/// Whether two lists hold the same objects, element by element (`ptrEqList`).
pub fn list_ptr_eq<T: Handle>(a: &List<T>, b: &List<T>) -> bool {
    let (mut a, mut b) = (a.as_raw(), b.as_raw());
    loop {
        if a == b {
            return true;
        }
        if lean_is_scalar(a) || lean_is_scalar(b) {
            return false;
        }
        unsafe {
            if lean_ctor_get(a, 0) != lean_ctor_get(b, 0) {
                return false;
            }
            a = lean_ctor_get(a, 1);
            b = lean_ctor_get(b, 1);
        }
    }
}

/// What the runtime adds to `Level`.
pub trait LevelExt {
    fn has_mvar(&self) -> bool;
    fn update_succ(&self, v: Level) -> Level;
    fn update_max(&self, a: Level, b: Level) -> Level;
    fn update_imax(&self, a: Level, b: Level) -> Level;
}

impl LevelExt for Level {
    fn has_mvar(&self) -> bool {
        unsafe { l_Lean_Level_hasMVar(self.as_raw()) != 0 }
    }
    /// `u.updateSucc! v`.
    fn update_succ(&self, v: Level) -> Level {
        match self.view() {
            LevelView::Succ { a0 } if ptr_eq(a0, &v) => self.clone(),
            _ => unsafe { own(l_Lean_mkLevelSucc(v.into_raw())) },
        }
    }
    /// `u.updateMax! a b` (`mkLevelMax'` when either changed).
    fn update_max(&self, a: Level, b: Level) -> Level {
        match self.view() {
            LevelView::Max { a0, a1 } if ptr_eq(a0, &a) && ptr_eq(a1, &b) => self.clone(),
            _ => unsafe { own(l_Lean_mkLevelMax_x27(a.into_raw(), b.into_raw())) },
        }
    }
    /// `u.updateIMax! a b` (`mkLevelIMax'` when either changed).
    fn update_imax(&self, a: Level, b: Level) -> Level {
        match self.view() {
            LevelView::Imax { a0, a1 } if ptr_eq(a0, &a) && ptr_eq(a1, &b) => self.clone(),
            _ => unsafe { own(l_Lean_mkLevelIMax_x27(a.into_raw(), b.into_raw())) },
        }
    }
}

/// `PersistentArray` operations (compiled code's).
pub trait PersistentArrayExt<T> {
    fn push_(self, v: T) -> Self;
    fn append_(self, other: &Self) -> Self;
    fn to_array_(&self) -> Array<T>;
    fn empty_() -> Self;
}

impl<T: Handle> PersistentArrayExt<T> for PersistentArray<T> {
    fn push_(self, v: T) -> Self {
        unsafe {
            own(l_Lean_PersistentArray_push___redArg(
                self.into_raw(),
                v.into_raw(),
            ))
        }
    }
    fn append_(self, other: &Self) -> Self {
        unsafe {
            own(l_Lean_PersistentArray_append___redArg(
                self.into_raw(),
                other.as_raw(),
            ))
        }
    }
    fn to_array_(&self) -> Array<T> {
        unsafe { own(l_Lean_PersistentArray_toArray___redArg(self.as_raw())) }
    }
    fn empty_() -> Self {
        unsafe { own(l_Lean_PersistentArray_empty___redArg()) }
    }
}
