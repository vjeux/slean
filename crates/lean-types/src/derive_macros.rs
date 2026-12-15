//! spec 016 FR63: the declarative macros lean-abi-gen's derived functions expand from (`derived/`
//! in each crate the derived instances go to), exported for every crate.

/// A regular eliminator (`T.ctorElim`, `T.<ctor>.elim`): a `case` on the major premise `x` whose
/// alternatives return the continuation `k` (`k`), apply it to object fields of the matched
/// constructor (`(0, 1)`) or to its fields and boxed scalars (`([o 0] [s u8 8] [b u64 u64 16] [u 0])`:
/// object field 0, a `u8` at byte 8 boxed in place, a `u64` boxed in an object, `usize` field 0),
/// or cannot happen (`unreachable`). It expands to the function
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
    (@arm $x:ident $k:ident $kh:ident ($([$($it:tt)*])*)) => {
        <lean_obj::closure::Closure as lean_obj::Value>::cast_ref($crate::lean_elim!(@ref $kh $k))
            .apply(vec![$($crate::lean_elim!(@val $x [$($it)*])),*])
    };
    (@val $x:ident [o $i:literal]) => {
        $x.ctor().expect("a constructor").field($i).clone()
    };
    (@val $x:ident [s $acc:ident $off:literal]) => {
        lean_obj::Obj::boxed($x.ctor().expect("a constructor").$acc($off) as usize)
    };
    (@val $x:ident [b $t:ident $acc:ident $off:literal]) => {
        lean_obj::Value::into_obj(<$crate::Boxed<$t> as $crate::BoxedApi<$t>>::new(
            $x.ctor().expect("a constructor").$acc($off),
        ))
    };
    (@val $x:ident [u $i:literal]) => {
        lean_obj::Value::into_obj(<$crate::Boxed<usize> as $crate::BoxedApi<usize>>::new(
            $x.ctor().expect("a constructor").usize($i),
        ))
    };
    (@ref owned $k:ident) => {
        &$k
    };
    (@ref borrowed $k:ident) => {
        $k
    };
}

/// spec 016 FR65: the items of a generated derived file, as written: the invocation only keeps
/// rustfmt from re-laying them out.
#[macro_export]
macro_rules! lean_items {
    ($($i:item)*) => {
        $($i)*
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

    crate::lean_elim! {
        /// `S.ctorElim`: scalar fields, boxed.
        pub fn s_ctor_elim<A1, A2>(x_1: A1, x_2: A2);
        case x_1 owned, k x_2 owned;
        0 => ([o 0] [s u8 16] [b u64 u64 8] [u 0]), _ => unreachable
    }

    /// spec 016 FR63: an eliminator written as a `lean_elim!` invocation applies the continuation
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
        // A constructor with one object field, a `usize`, a `u64` and a `u8`: each read and boxed.
        let four = Closure::from_fn_with(Vec::new(), 4, |_caps, xs| {
            let a = Nat::from_obj(xs[0].clone()).to_u64().unwrap();
            let b = xs[1].unbox().unwrap() as u64;
            let c = <crate::Boxed<u64> as crate::BoxedApi<u64>>::get(
                <crate::Boxed<u64> as Value>::cast_ref(&xs[2]),
            );
            let d = <crate::Boxed<usize> as crate::BoxedApi<usize>>::get(
                <crate::Boxed<usize> as Value>::cast_ref(&xs[3]),
            ) as u64;
            Nat::from_u64(a * 1000 + b * 100 + c * 10 + d).into_obj()
        });
        let s = Obj::new_ctor(0, [Nat::from_u64(1).into_obj()], 17)
            .usize(0, 3)
            .u64(8, 4)
            .u8(16, 2)
            .finish();
        let r = s_ctor_elim(s, four.into_obj());
        assert_eq!(Nat::from_obj(r).to_u64(), Some(1243));
    }
}
