//! spec 016 (stage 3c): the derived instances of a parametric type. Lean's deriving
//! handlers ask an instance of the class for each type parameter (`instBEqLOption [BEq α] :
//! BEq (LOption α)`), so compiled code calls the method with those instances first
//! (`beq inst a b`). The derive (lean-export-abi's `derived`) runs lean-derive's generic impl at
//! `Via<N>` (`LOption<Via<0>>`) inside [`with_insts`]: `Via<N>`'s impls call the instance of type
//! parameter `N` the innermost derived call put in scope. An instance closure that calls back into
//! derived code puts its own in scope, and takes it out when it returns.

use crate::derive::{
    BEq, DecEq, FromJson, Hashable, Inhabited, JsonRt, LeanOrd, Repr, ReprRt, ToJson,
};
use crate::init::data::format::basic::Format;
use crate::init::prelude::{Except, ExceptView};
use crate::lean::data::json::basic::Json;
use crate::{Boxed, BoxedApi};
use lean_obj::closure::Closure;
use lean_obj::{LString, Nat, Obj, Value};
use std::cell::RefCell;

pub mod kinds {
    /// The kind of [`super::Via`].
    pub struct Via<const N: usize>;
}

impl<const N: usize> lean_obj::Kind for kinds::Via<N> {
    type View<'a> = &'a Obj;
    fn view(o: &Obj) -> &Obj {
        o
    }
    fn matches(_: &Obj) -> bool {
        true
    }
}

/// A value of type parameter `N` of a parametric type's derived instance, compared, hashed,
/// printed or converted by that parameter's instance in scope.
pub type Via<const N: usize> = lean_obj::Lean<kinds::Via<N>>;

thread_local! {
    /// The type parameters' instances of the derived calls in progress, innermost last.
    static INSTS: RefCell<Vec<Vec<Obj>>> = const { RefCell::new(Vec::new()) };
}

slean_base::noted! {
    /// The derived calls in progress, noted before an evaluation (`slean_base::scoped`).
    pub fn note { instances: stack(INSTS) }
}

/// Takes a call's instances out of scope when it returns (or unwinds).
struct Frame;

impl Drop for Frame {
    fn drop(&mut self) {
        INSTS.with(|s| {
            s.borrow_mut().pop();
        });
    }
}

/// Runs `f` with `insts`, the instances of a derived instance's type parameters (in order), in
/// scope for its `Via<N>` values.
pub fn with_insts<T>(insts: Vec<Obj>, f: impl FnOnce() -> T) -> T {
    INSTS.with(|s| s.borrow_mut().push(insts));
    let _frame = Frame;
    f()
}

/// The instance of type parameter `n` in scope (taken before calling it: the call may put its
/// own in scope).
fn inst(n: usize) -> Obj {
    INSTS
        .with(|s| s.borrow().last().and_then(|f| f.get(n).cloned()))
        .expect("a derived instance's type parameter has its instance in scope")
}

/// The one method of a one-field class's instance of type parameter `n` (the instance is it).
fn method(n: usize) -> Closure {
    <Closure as Value>::from_obj(inst(n))
}

fn boolean(o: Obj) -> bool {
    o.unbox() == Some(1)
}

impl<const N: usize> BEq for Via<N> {
    fn beq(&self, other: &Self) -> bool {
        boolean(method(N).apply2(self.as_obj().clone(), other.as_obj().clone()))
    }
}

/// `Decidable (a = b)` is a `Bool` at run time.
impl<const N: usize> DecEq for Via<N> {
    fn dec_eq(&self, other: &Self) -> bool {
        boolean(method(N).apply2(self.as_obj().clone(), other.as_obj().clone()))
    }
}

/// A `UInt64` result is boxed in an object.
impl<const N: usize> Hashable for Via<N> {
    fn hash(&self) -> u64 {
        let h = method(N).apply1(self.as_obj().clone());
        <Boxed<u64> as Value>::cast_ref(&h).get()
    }
}

/// `Ordering` is its index, boxed.
impl<const N: usize> LeanOrd for Via<N> {
    fn ord(&self, other: &Self) -> core::cmp::Ordering {
        match method(N)
            .apply2(self.as_obj().clone(), other.as_obj().clone())
            .unbox()
        {
            Some(0) => core::cmp::Ordering::Less,
            Some(1) => core::cmp::Ordering::Equal,
            _ => core::cmp::Ordering::Greater,
        }
    }
}

/// `reprPrec x prec`.
impl<const N: usize> Repr for Via<N> {
    fn repr_prec<R: ReprRt>(&self, prec: u64) -> Format {
        <Format as Value>::from_obj(
            method(N).apply2(self.as_obj().clone(), Nat::from_u64(prec).into_obj()),
        )
    }
}

impl<const N: usize> ToJson for Via<N> {
    fn to_json<R: JsonRt>(&self) -> Json {
        <Json as Value>::from_obj(method(N).apply1(self.as_obj().clone()))
    }
}

/// `fromJson? j : Except String α`.
impl<const N: usize> FromJson for Via<N> {
    fn from_json<R: JsonRt>(j: &Json) -> Result<Self, LString> {
        let r =
            <Except<LString, Via<N>> as Value>::from_obj(method(N).apply1(j.clone().into_obj()));
        match r.view() {
            ExceptView::Error { a0 } => Err(a0.clone()),
            ExceptView::Ok { a0 } => Ok(a0.clone()),
        }
    }
}

/// A one-field class's instance is its field: `Inhabited α`'s is the default value itself.
impl<const N: usize> Inhabited for Via<N> {
    fn default_value() -> Self {
        Self::from_obj(inst(N))
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// spec 016: a `Via` value uses the instance of its type parameter in the innermost
    /// scope, and the scope ends with the call.
    #[test]
    fn a_via_value_uses_the_innermost_instance_in_scope() {
        let zero = Via::<0>::from_obj(Obj::boxed(0));
        let one = Via::<1>::from_obj(Obj::boxed(1));
        let (z, o) = with_insts(vec![Obj::boxed(7), Obj::boxed(8)], || {
            let inner = with_insts(vec![Obj::boxed(9)], || Via::<0>::default_value());
            (
                Via::<0>::default_value(),
                (Via::<1>::default_value(), inner),
            )
        });
        assert_eq!(z.as_obj().unbox(), Some(7));
        assert_eq!(o.0.as_obj().unbox(), Some(8));
        assert_eq!(o.1.as_obj().unbox(), Some(9));
        assert!(INSTS.with(|s| s.borrow().is_empty()));
        let _ = (zero, one);
    }
}
