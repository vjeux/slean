//! spec 016 FR62: the declarative macros lean-abi-gen's derived functions expand from (`derived/`
//! in each crate the derived instances go to), exported for every crate.

/// A regular eliminator (`T.ctorElim`, `T.<ctor>.elim`): a `case` on the major premise `x` whose
/// alternatives return the continuation `k` (`k`), apply it to object fields of the matched
/// constructor (`(0, 1)`), or cannot happen (`unreachable`). It expands to the function
/// lean-abi-gen's IR translation writes for it: the same signature (each object parameter
/// generic, `owned` or `borrowed`) and the same `match` on the tag.
#[macro_export]
macro_rules! lean_elim {
    (
        $(#[$m:meta])*
        pub fn $f:ident<$($g:ident),*>($($p:ident: $pt:ty),*);
        case $x:ident $xh:ident, k $k:ident $kh:ident;
        $($tag:pat => $arm:tt),* $(,)?
    ) => {
        $(#[$m])*
        pub fn $f<$($g: lean_obj::Value),*>($($p: $pt),*) -> lean_obj::Obj {
            let $x = $crate::lean_elim!(@hold $xh $x);
            let $k = $crate::lean_elim!(@hold $kh $k);
            match $x.unbox().unwrap_or_else(|| usize::from($x.tag().expect("an object"))) {
                $($tag => $crate::lean_elim!(@arm $x $k $kh $arm),)*
            }
        }
    };
    (@hold owned $v:ident) => {
        lean_obj::Value::into_obj($v)
    };
    (@hold borrowed $v:ident) => {
        lean_obj::Value::as_obj($v)
    };
    (@arm $x:ident $k:ident owned k) => {
        $k
    };
    (@arm $x:ident $k:ident borrowed k) => {
        $k.clone()
    };
    (@arm $x:ident $k:ident $kh:ident unreachable) => {
        unreachable!("a constructor the case lists")
    };
    (@arm $x:ident $k:ident $kh:ident ($($i:literal),*)) => {
        <lean_obj::closure::Closure as lean_obj::Value>::cast_ref($crate::lean_elim!(@ref $kh $k))
            .apply(vec![$($x.ctor().expect("a constructor").field($i).clone()),*])
    };
    (@ref owned $k:ident) => {
        &$k
    };
    (@ref borrowed $k:ident) => {
        $k
    };
}

#[cfg(test)]
mod tests {
    use lean_obj::closure::Closure;
    use lean_obj::{Nat, Obj, Value};

    crate::lean_elim! {
        /// `T.ctorElim`: a test eliminator.
        pub fn t_ctor_elim<A1, A2, A3>(_x_1: &A1, x_2: A2, x_3: A3);
        case x_2 owned, k x_3 owned;
        0 => k, 1 => (1, 0), _ => unreachable
    }

    crate::lean_elim! {
        /// `T.b.elim`: borrowed premise and continuation.
        pub fn t_b_elim<A1, A2>(x_1: &A1, x_2: &A2);
        case x_1 borrowed, k x_2 borrowed;
        1 => (0), _ => k
    }

    /// spec 016 FR62: an eliminator written as a `lean_elim!` invocation applies the continuation
    /// to the matched constructor's fields, in the order listed, or returns it.
    #[test]
    fn eliminators_apply_the_continuation_to_the_fields() {
        let sub = Closure::from_fn_with(Vec::new(), 2, |_caps, xs| {
            let a = Nat::from_obj(xs[0].clone()).to_u64().unwrap();
            let b = Nat::from_obj(xs[1].clone()).to_u64().unwrap();
            Nat::from_u64(a * 10 + b).into_obj()
        });
        let b = Obj::new_ctor(
            1,
            [Nat::from_u64(1).into_obj(), Nat::from_u64(2).into_obj()],
            0,
        )
        .finish();
        // fields (1, 0): 2 * 10 + 1
        let r = t_ctor_elim(&Obj::boxed(0), b.clone(), sub.clone().into_obj());
        assert_eq!(Nat::from_obj(r).to_u64(), Some(21));
        let k = Nat::from_u64(7).into_obj();
        let r = t_ctor_elim(&Obj::boxed(0), Obj::boxed(0), k.clone());
        assert_eq!(
            Nat::from_obj(r).to_u64(),
            Some(7),
            "a nullary constructor returns k"
        );
        let one = Closure::from_fn_with(Vec::new(), 1, |_caps, xs| xs[0].clone());
        let r = t_b_elim(&b, &one.into_obj());
        assert_eq!(Nat::from_obj(r).to_u64(), Some(1));
        let r = t_b_elim(&Obj::boxed(0), &k);
        assert_eq!(Nat::from_obj(r).to_u64(), Some(7));
    }
}
