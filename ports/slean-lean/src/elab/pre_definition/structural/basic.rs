//! Port of Lean v4.36.0's `src/Lean/Elab/PreDefinition/Structural/Basic.lean` (Copyright
//! Microsoft Corporation, Apache 2.0).

use lean_obj::{LArray, Nat, PtrMap};
use lean_types::expr_data::ExprDataApi;
use lean_types::init::prelude::Name;
use lean_types::lean::expr::{Expr, ExprView};

/// Whether some subterm of `e` satisfies `p` (`Expr.find?`'s `isSome`; each shared subterm is
/// visited once).
fn any_subterm(e: &Expr, p: &impl Fn(&Expr) -> bool, seen: &mut PtrMap<Expr, ()>) -> bool {
    if seen.contains(e) {
        return false;
    }
    if p(e) {
        return true;
    }
    seen.insert(e.clone(), ());
    match e.view() {
        ExprView::App { r#fn, arg } => any_subterm(r#fn, p, seen) || any_subterm(arg, p, seen),
        ExprView::Lam {
            binder_type, body, ..
        }
        | ExprView::ForallE {
            binder_type, body, ..
        } => any_subterm(binder_type, p, seen) || any_subterm(body, p, seen),
        ExprView::LetE {
            r#type,
            value,
            body,
            ..
        } => {
            any_subterm(r#type, p, seen)
                || any_subterm(value, p, seen)
                || any_subterm(body, p, seen)
        }
        ExprView::Mdata { expr, .. } => any_subterm(expr, p, seen),
        ExprView::Proj { r#struct, .. } => any_subterm(r#struct, p, seen),
        _ => false,
    }
}

/// `recArgHasLooseBVarsAt recFnName recArgPos e`: whether `e` contains an application
/// `recFnName .. t ..` whose recursive argument `t` (at `recArgPos`) has loose bound variables.
#[lean_obj::lean_export("Lean.Elab.Structural.recArgHasLooseBVarsAt", boxed)]
pub fn rec_arg_has_loose_bvars_at(rec_fn_name: Name, rec_arg_pos: Nat, e: &Expr) -> bool {
    let p = |e: &Expr| {
        if !crate::data::vocab::expr::is_app_of(e, &rec_fn_name) {
            return false;
        }
        let n = crate::data::vocab::expr::get_app_num_args(e);
        n > rec_arg_pos
            && crate::data::vocab::expr_odb::more_entries::get_arg_bang(e, &rec_arg_pos, &n)
                .loose_bvar_range()
                > 0
    };
    any_subterm(e, &p, &mut PtrMap::new())
}

/// `Positions.numIndices positions`: the number of indices in all groups.
#[lean_obj::lean_export("Lean.Elab.Structural.Positions.numIndices", boxed)]
pub fn positions_num_indices(positions: &LArray<LArray<Nat>>) -> Nat {
    positions.iter().fold(Nat::from_u64(0), |s, poss| {
        s.add(&Nat::from_u64(poss.len() as u64))
    })
}

/// `panic! msg` at `declName` (line `line`, column 2) of this module: the message printed, the
/// instance's default returned.
fn panic_at<T: lean_obj::Value>(
    inst: &lean_types::init::prelude::Inhabited<T>,
    decl_name: &str,
    line: u64,
    msg: &str,
) -> T {
    let msg = slean_init::system::init::util::mk_panic_message_with_decl(
        &lean_obj::LString::new("Lean.Elab.PreDefinition.Structural.Basic"),
        &lean_obj::LString::new(decl_name),
        Nat::from_u64(line),
        Nat::from_u64(2),
        &lean_obj::LString::new(msg),
    );
    ::lean_obj::retype(slean_init::core_data::init::prelude::panic(
        ::lean_obj::retype_ref(inst),
        msg,
    ))
}

/// `Positions.groupAndSort f xs ys`: for each `y` of `ys`, the indices of the `xs` whose `f` is
/// `y` (decided by the `DecidableEq` instance), with the original's sanity check that this is a
/// grouped permutation of all indices (a panic and `#[]` otherwise).
#[lean_obj::lean_export("Lean.Elab.Structural.Positions.groupAndSort", erased = [0, 1], red_arg(x2, x3, x4, x5, x6))]
pub fn positions_group_and_sort(
    inst_inhabited: lean_types::init::prelude::Inhabited<lean_obj::Obj>,
    inst_dec_eq: lean_obj::Obj,
    f: lean_obj::Obj,
    xs: LArray<lean_obj::Obj>,
    ys: LArray<lean_obj::Obj>,
) -> LArray<LArray<Nat>> {
    use lean_obj::Value as _;
    use lean_obj::closure::Closure;
    use lean_types::init::prelude::InhabitedApi as _;
    let (f, dec_eq) = (Closure::from_obj(f), Closure::from_obj(inst_dec_eq));
    positions_of_groups(group_indices(xs.len(), ys.len(), |i, g| {
        // `xs[i]!`
        let x = xs.get(i).cloned();
        let fx = f.apply1(x.unwrap_or_else(|| inst_inhabited.default().clone()));
        let y = ys.get(g).expect("a group of `ys`").clone();
        dec_eq.apply2(fx, y).unbox() == Some(1)
    }))
}

/// Groups of indices as a `Positions`.
pub fn positions_of_groups(groups: Vec<Vec<usize>>) -> LArray<LArray<Nat>> {
    let group = |g: Vec<usize>| LArray::from_vec(g.into_iter().map(Nat::small).collect());
    LArray::from_vec(groups.into_iter().map(group).collect())
}

/// `groupAndSort`'s groups: for each of the `groups`, the indices below `n` that `is_in` finds in
/// it. Its `assert!`, that this is every index once, reports and gives `#[]` otherwise.
pub fn group_indices(
    n: usize,
    groups: usize,
    is_in: impl Fn(usize, usize) -> bool,
) -> Vec<Vec<usize>> {
    let positions: Vec<Vec<usize>> = (0..groups)
        .map(|g| (0..n).filter(|&i| is_in(i, g)).collect())
        .collect();
    // `assert! Array.range xs.size == positions.flatten.qsort Nat.blt`
    let mut flat: Vec<usize> = positions.iter().flatten().copied().collect();
    flat.sort_unstable();
    if !flat.into_iter().eq(0..n) {
        let _ = panic_at(
            &<lean_types::init::prelude::Inhabited<_> as lean_types::init::prelude::InhabitedApi<
                _,
            >>::mk(LArray::<Nat>::new()),
            "Lean.Elab.Structural.Positions.groupAndSort",
            63,
            "assertion violation: Array.range xs.size == positions.flatten.qsort Nat.blt\n  ",
        );
        return Vec::new();
    }
    positions
}

/// `Positions.mapMwith f positions ys xs`: `f y` on the `xs` at `y`'s positions, for each `y` of
/// `ys` (`zipWithM` in the given monad), with the original's sanity checks (a panic and
/// `pure #[]` otherwise).
#[lean_obj::lean_export("Lean.Elab.Structural.Positions.mapMwith", erased = [0, 1, 2, 3], red_arg(x4, x5, x6, x7, x8, x9))]
pub fn positions_map_m_with(
    inst_monad: lean_types::init::prelude::Monad<lean_obj::Obj>,
    inst_inhabited: lean_types::init::prelude::Inhabited<lean_obj::Obj>,
    f: lean_obj::Obj,
    positions: LArray<LArray<Nat>>,
    ys: LArray<lean_obj::Obj>,
    xs: LArray<lean_obj::Obj>,
) -> lean_obj::Obj {
    use lean_obj::Value as _;
    use lean_obj::closure::Closure;
    use lean_types::init::prelude::InhabitedApi as _;
    let default = || {
        ::lean_obj::retype::<_, lean_types::init::prelude::Inhabited<lean_obj::Obj>>(
            slean_init::core_data::init::prelude::inst_inhabited_of_monad(
                ::lean_obj::retype(inst_monad.clone()),
                ::lean_obj::retype(lean_types::init::prelude::Inhabited::mk(LArray::<
                    lean_obj::Obj,
                >::new(
                ))),
            ),
        )
    };
    if positions.len() != ys.len() {
        return panic_at(
            &default(),
            "Lean.Elab.Structural.Positions.mapMwith",
            73,
            "assertion violation: positions.size = ys.size\n  ",
        );
    }
    if positions_num_indices(&positions) != Nat::from_u64(xs.len() as u64) {
        return panic_at(
            &default(),
            "Lean.Elab.Structural.Positions.mapMwith",
            74,
            "assertion violation: positions.numIndices = xs.size\n  ",
        );
    }
    // `fun y poss => f y (poss.map (xs[·]!))`
    let k = Closure::from_fn_with(
        vec![f, xs.into_obj(), inst_inhabited.into_obj()],
        2,
        |caps, mut args| {
            use lean_types::init::prelude::InhabitedApi as _;
            let xs = LArray::<lean_obj::Obj>::cast_ref(&caps[1]);
            let inh = lean_types::init::prelude::Inhabited::<lean_obj::Obj>::cast_ref(&caps[2]);
            let poss = LArray::<Nat>::from_obj(args.pop().expect("two arguments"));
            let y = args.pop().expect("two arguments");
            let picked: Vec<lean_obj::Obj> = poss
                .iter()
                .map(|i| {
                    i.to_small()
                        .and_then(|i| xs.get(i).cloned())
                        .unwrap_or_else(|| inh.default().clone())
                })
                .collect();
            Closure::from_obj(caps[0].take()).into_apply2(y, LArray::from_vec(picked).into_obj())
        },
    );
    slean_init::core_data::init::data::array::basic::array_zip_with_m(
        inst_monad,
        k.into_obj(),
        ys,
        ::lean_obj::retype(positions),
    )
}
