//! Std/Sat/AIG/Basic.lean (Copyright (c) 2024 Lean FRO, LLC, Apache 2.0; spec 002 FR29): the empty
//! AIG, and an AIG drawn as a Graphviz digraph from an entry node.

use lean_obj::LArray;
use lean_obj::closure::Closure;
use lean_obj::{LString, Nat, Obj, Value};
use lean_types::init::data::to_string::basic::ToString;
use lean_types::init::prelude::Hashable;
use lean_types::lean_std::data::hash_set::basic::HashSet;
use lean_types::lean_std::internal::sat::aig::basic::{
    AIG, AIGApi, Decl, DeclApi, DeclView, Entrypoint, EntrypointApi, RefApi,
};
use slean_rt::containers::hash_set::HashSetExt;
use std::fmt::Write as _;

/// `AIG.empty`: `{ decls := #[.false], cache := Cache.empty }`, the proofs erased: the circuit that
/// holds only the constant `false` node, and an empty `Decl` cache (`{}`: `emptyWithCapacity 8`).
/// `α`'s `Hashable` and `DecidableEq` instances are not used.
pub fn aig_empty<T: Value>() -> AIG<T> {
    AIG::mk(
        LArray::from_vec(vec![Decl::r#false()]),
        slean_rt::containers::hash_map::raw::empty(8),
    )
}

/// `AIG.empty` as compiled code calls it (`Std.Internal.Sat.AIG.empty`, its type erased and its instances
/// borrowed and not used).
#[lean_obj::lean_export("Std.Internal.Sat.AIG.empty", erased = [0], boxed, red_arg(void), red_arg_boxed)]
pub fn aig_empty_with(_hashable: &Hashable<Obj>, _dec_eq: &Obj) -> AIG<Obj> {
    aig_empty()
}

/// `toGraphviz.invEdgeStyle isInv`.
fn inv_edge_style(is_inv: bool) -> &'static str {
    if is_inv {
        " [color=red]"
    } else {
        " [color=blue]"
    }
}

/// `toGraphviz entry`: the edges of the nodes below `entry`'s in depth-first order (`go`), then
/// each visited node's label in the visited set's order (`toGraphvizString`), an atom's by `α`'s
/// `ToString`.
#[lean_obj::lean_export("Std.Internal.Sat.AIG.toGraphviz", erased = [0], boxed, red_arg(x2, x4))]
pub fn to_graphviz(
    _inst1: &Obj,
    inst2: ToString<Obj>,
    _inst3: &Hashable<Obj>,
    entry: Entrypoint<Obj>,
) -> LString {
    let aig = entry.aig();
    let decls = aig.decls();
    let decl = |i: usize| decls.get(i).expect("an AIG node index is in the AIG");
    let index = |n: &Nat| n.to_u64().expect("an AIG node index is an array index") as usize;
    // `go "" decls hinv idx h |>.run ∅`, the recursion's pending right inputs on a stack.
    let mut dag = String::new();
    let mut visited: HashSet<Nat> = HashSet::empty();
    let mut stack = vec![index(entry.r#ref().gate())];
    while let Some(idx) = stack.pop() {
        let key = Nat::from_u64(idx as u64);
        if visited.contains(&key) {
            continue;
        }
        visited = visited.insert(key);
        if let DeclView::Gate { l, r } = decl(idx).view() {
            let (l, r) = (index(l.view()), index(r.view()));
            let (lidx, linv, ridx, rinv) = (l >> 1, l & 1 != 0, r >> 1, r & 1 != 0);
            let _ = write!(
                dag,
                "{idx} -> {lidx}{}; {idx} -> {ridx}{};",
                inv_edge_style(linv),
                inv_edge_style(rinv)
            );
            stack.push(ridx);
            stack.push(lidx);
        }
    }
    let to_string = Closure::cast_ref(inst2.as_obj());
    let nodes = visited.fold(String::new(), |mut acc, y| {
        let idx = index(y);
        match decl(idx).view() {
            DeclView::False => {
                let _ = write!(acc, "{idx} [label=\"false\", shape=box];");
            }
            DeclView::Atom { idx: a } => {
                let label = LString::from_obj(to_string.apply1(a.clone()));
                let _ = write!(
                    acc,
                    "{idx} [label=\"{}\", shape=doublecircle];",
                    label.as_str()
                );
            }
            DeclView::Gate { .. } => {
                let _ = write!(acc, "{idx} [label=\"{idx} ∧\",shape=trapezium];");
            }
            DeclView::_Phantom(never, _) => match never {},
        }
        acc
    });
    LString::new(&format!("Digraph AIG {{{nodes}{dag}}}"))
}

/// This module's closed constants (spec 016): compiled Rust, each computed once, on first
/// use, and kept persistent.
pub mod lean_consts {
    use lean_obj::cst::{boxed, ctor, nat, obj, s};
    lean_obj::import! {
        fn f_l_lean_mkatom(a0: lean_obj::Obj) -> lean_obj::Obj = "l_Lean_mkAtom";
        fn f_l_lean_name_mkstr1(a0: lean_obj::Obj) -> lean_obj::Obj = "l_Lean_Name_mkStr1";
        fn f_l_lean_name_mkstr4(a0: lean_obj::Obj, a1: lean_obj::Obj, a2: lean_obj::Obj, a3: lean_obj::Obj) -> lean_obj::Obj = "l_Lean_Name_mkStr4";
        fn f_l_lean_name_mkstr5(a0: lean_obj::Obj, a1: lean_obj::Obj, a2: lean_obj::Obj, a3: lean_obj::Obj, a4: lean_obj::Obj) -> lean_obj::Obj = "l_Lean_Name_mkStr5";
    }
    lean_obj::lean_const! { #[lean_obj::lean_export("Std.Internal.Sat.AIG.Cache.empty._auto_1", module = "Std.Internal.Sat.AIG.Basic")] pub c_l_std_sat_aig_cache_empty_auto_1 "Std.Internal.Sat.AIG.Cache.empty._auto_1" = {
        let v6941_x_1 = c_l_std_sat_aig_cache_empty_auto_1_closed_16();
        let v6940_x_1 = c_l_std_sat_aig_cache_empty_auto_1_closed_16();
        let v6939_x_1 = c_l_std_sat_aig_cache_empty_auto_1_closed_16();
        let v6938_x_1 = c_l_std_sat_aig_cache_empty_auto_1_closed_16();
        let v6935_x_1 = c_l_std_sat_aig_cache_empty_auto_1_closed_16();
        let v6935_x_2 = c_l_std_sat_aig_cache_empty_auto_1_closed_5();
        let v6936_x_1 = obj(<lean_obj::LArray<lean_obj::Obj> as lean_obj::Value>::from_obj(v6935_x_2.clone()).push(v6935_x_1.clone()));
        let v6934_x_1 = s("optConfig");
        let v6934_x_2 = c_l_std_sat_aig_cache_empty_auto_1_closed_2();
        let v6934_x_3 = c_l_std_sat_aig_cache_empty_auto_1_closed_1();
        let v6934_x_4 = c_l_std_sat_aig_cache_empty_auto_1_closed_0();
        let v6936_x_2 = f_l_lean_name_mkstr4(v6934_x_4.clone(), v6934_x_3.clone(), v6934_x_2.clone(), v6934_x_1.clone());
        let v6936_x_3 = boxed(2);
        let v6937_x_1 = ctor(1, [v6936_x_3.clone(), v6936_x_2.clone(), v6936_x_1.clone()], 0).finish();
        let v6931_x_1 = c_l_std_sat_aig_cache_empty_auto_1_closed_10();
        let v6932_x_1 = f_l_lean_mkatom(v6931_x_1.clone());
        let v6932_x_2 = c_l_std_sat_aig_cache_empty_auto_1_closed_5();
        let v6937_x_2 = obj(<lean_obj::LArray<lean_obj::Obj> as lean_obj::Value>::from_obj(v6932_x_2.clone()).push(v6932_x_1.clone()));
        let v6938_x_2 = obj(<lean_obj::LArray<lean_obj::Obj> as lean_obj::Value>::from_obj(v6937_x_2.clone()).push(v6937_x_1.clone()));
        let v6939_x_2 = obj(<lean_obj::LArray<lean_obj::Obj> as lean_obj::Value>::from_obj(v6938_x_2.clone()).push(v6938_x_1.clone()));
        let v6940_x_2 = obj(<lean_obj::LArray<lean_obj::Obj> as lean_obj::Value>::from_obj(v6939_x_2.clone()).push(v6939_x_1.clone()));
        let v6941_x_2 = obj(<lean_obj::LArray<lean_obj::Obj> as lean_obj::Value>::from_obj(v6940_x_2.clone()).push(v6940_x_1.clone()));
        let v6942_x_1 = obj(<lean_obj::LArray<lean_obj::Obj> as lean_obj::Value>::from_obj(v6941_x_2.clone()).push(v6941_x_1.clone()));
        let v6930_x_1 = c_l_std_sat_aig_cache_empty_auto_1_closed_10();
        let v6930_x_2 = c_l_std_sat_aig_cache_empty_auto_1_closed_2();
        let v6930_x_3 = c_l_std_sat_aig_cache_empty_auto_1_closed_1();
        let v6930_x_4 = c_l_std_sat_aig_cache_empty_auto_1_closed_0();
        let v6942_x_2 = f_l_lean_name_mkstr4(v6930_x_4.clone(), v6930_x_3.clone(), v6930_x_2.clone(), v6930_x_1.clone());
        let v6942_x_3 = boxed(2);
        let v6943_x_1 = ctor(1, [v6942_x_3.clone(), v6942_x_2.clone(), v6942_x_1.clone()], 0).finish();
        let v6943_x_2 = c_l_std_sat_aig_cache_empty_auto_1_closed_5();
        let v6944_x_1 = obj(<lean_obj::LArray<lean_obj::Obj> as lean_obj::Value>::from_obj(v6943_x_2.clone()).push(v6943_x_1.clone()));
        let v6944_x_2 = c_l_std_sat_aig_cache_empty_auto_1_closed_9();
        let v6944_x_3 = boxed(2);
        let v6945_x_1 = ctor(1, [v6944_x_3.clone(), v6944_x_2.clone(), v6944_x_1.clone()], 0).finish();
        let v6945_x_2 = c_l_std_sat_aig_cache_empty_auto_1_closed_5();
        let v6946_x_1 = obj(<lean_obj::LArray<lean_obj::Obj> as lean_obj::Value>::from_obj(v6945_x_2.clone()).push(v6945_x_1.clone()));
        let v6952_x_1 = s("tacticSeq1Indented");
        let v6952_x_2 = c_l_std_sat_aig_cache_empty_auto_1_closed_2();
        let v6952_x_3 = c_l_std_sat_aig_cache_empty_auto_1_closed_1();
        let v6952_x_4 = c_l_std_sat_aig_cache_empty_auto_1_closed_0();
        let v6946_x_2 = f_l_lean_name_mkstr4(v6952_x_4.clone(), v6952_x_3.clone(), v6952_x_2.clone(), v6952_x_1.clone());
        let v6946_x_3 = boxed(2);
        let v6947_x_1 = ctor(1, [v6946_x_3.clone(), v6946_x_2.clone(), v6946_x_1.clone()], 0).finish();
        let v6947_x_2 = c_l_std_sat_aig_cache_empty_auto_1_closed_5();
        let v6949_x_1 = obj(<lean_obj::LArray<lean_obj::Obj> as lean_obj::Value>::from_obj(v6947_x_2.clone()).push(v6947_x_1.clone()));
        let v6950_x_1 = s("tacticSeq");
        let v6950_x_2 = c_l_std_sat_aig_cache_empty_auto_1_closed_2();
        let v6950_x_3 = c_l_std_sat_aig_cache_empty_auto_1_closed_1();
        let v6950_x_4 = c_l_std_sat_aig_cache_empty_auto_1_closed_0();
        let v6949_x_2 = f_l_lean_name_mkstr4(v6950_x_4.clone(), v6950_x_3.clone(), v6950_x_2.clone(), v6950_x_1.clone());
        let v6949_x_3 = boxed(2);
        ctor(1, [v6949_x_3.clone(), v6949_x_2.clone(), v6949_x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { pub(crate) c_l_std_sat_aig_cache_empty_auto_1_closed_0 "Std.Internal.Sat.AIG.Cache.empty._auto_1._closed_0" = { s("Lean") } }
    lean_obj::lean_const! { pub(crate) c_l_std_sat_aig_cache_empty_auto_1_closed_1 "Std.Internal.Sat.AIG.Cache.empty._auto_1._closed_1" = { s("Parser") } }
    lean_obj::lean_const! { pub(crate) c_l_std_sat_aig_cache_empty_auto_1_closed_10 "Std.Internal.Sat.AIG.Cache.empty._auto_1._closed_10" = { s("simp") } }
    lean_obj::lean_const! { pub(crate) c_l_std_sat_aig_cache_empty_auto_1_closed_16 "Std.Internal.Sat.AIG.Cache.empty._auto_1._closed_16" = {
        let x_1 = c_l_std_sat_aig_cache_empty_auto_1_closed_5();
        let x_2 = c_l_std_sat_aig_cache_empty_auto_1_closed_9();
        let x_3 = boxed(2);
        ctor(1, [x_3.clone(), x_2.clone(), x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { pub(crate) c_l_std_sat_aig_cache_empty_auto_1_closed_2 "Std.Internal.Sat.AIG.Cache.empty._auto_1._closed_2" = { s("Tactic") } }
    lean_obj::lean_const! { pub(crate) c_l_std_sat_aig_cache_empty_auto_1_closed_5 "Std.Internal.Sat.AIG.Cache.empty._auto_1._closed_5" = { let _x_1 = nat(0); obj(lean_obj::LArray::<lean_obj::Obj>::new()) } }
    lean_obj::lean_const! { pub(crate) c_l_std_sat_aig_cache_empty_auto_1_closed_9 "Std.Internal.Sat.AIG.Cache.empty._auto_1._closed_9" = { let x_1 = s("null"); f_l_lean_name_mkstr1(x_1.clone()) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Std.Internal.Sat.AIG.term⟦_,_,_⟧", module = "Std.Internal.Sat.AIG.Basic")] pub c_l_std_sat_aig_term_u27e6_x2c_x2c_u27e7 "Std.Internal.Sat.AIG.«term⟦_,_,_⟧»" = {
        let x_1 = c_l_std_sat_aig_term_u27e6_x2c_x2c_u27e7_closed_5();
        x_1
    } }
    lean_obj::lean_const! { pub(crate) c_l_std_sat_aig_term_u27e6_x2c_x2c_u27e7_closed_0 "Std.Internal.Sat.AIG.«term⟦_,_,_⟧»._closed_0" = {
        let x_1 = s("term⟦_,_,_⟧");
        x_1
    } }
    lean_obj::lean_const! { pub(crate) c_l_std_sat_aig_term_u27e6_x2c_x2c_u27e7_closed_1 "Std.Internal.Sat.AIG.«term⟦_,_,_⟧»._closed_1" = {
        let x_1 = c_l_std_sat_aig_term_u27e6_x2c_x2c_u27e7_closed_0();
        let x_2 = c_l_std_sat_aig_term_u27e6_x2c_u27e7_closed_2();
        let x_3 = c_l_std_sat_aig_term_u27e6_x2c_u27e7_closed_1();
        let x_int = s("Internal");
        let x_4 = c_l_std_sat_aig_term_u27e6_x2c_u27e7_closed_0();
        let x_5 = f_l_lean_name_mkstr5(x_4.clone(), x_int.clone(), x_3.clone(), x_2.clone(), x_1.clone());
        x_5
    } }
    lean_obj::lean_const! { pub(crate) c_l_std_sat_aig_term_u27e6_x2c_x2c_u27e7_closed_2 "Std.Internal.Sat.AIG.«term⟦_,_,_⟧»._closed_2" = {
        let x_1 = c_l_std_sat_aig_term_u27e6_x2c_u27e7_closed_14();
        let x_2 = c_l_std_sat_aig_term_u27e6_x2c_u27e7_closed_16();
        let x_3 = c_l_std_sat_aig_term_u27e6_x2c_u27e7_closed_6();
        let x_4 = ctor(2, [x_3.clone(), x_2.clone(), x_1.clone()], 0).finish();
        x_4
    } }
    lean_obj::lean_const! { pub(crate) c_l_std_sat_aig_term_u27e6_x2c_x2c_u27e7_closed_3 "Std.Internal.Sat.AIG.«term⟦_,_,_⟧»._closed_3" = {
        let x_1 = c_l_std_sat_aig_term_u27e6_x2c_u27e7_closed_11();
        let x_2 = c_l_std_sat_aig_term_u27e6_x2c_x2c_u27e7_closed_2();
        let x_3 = c_l_std_sat_aig_term_u27e6_x2c_u27e7_closed_6();
        let x_4 = ctor(2, [x_3.clone(), x_2.clone(), x_1.clone()], 0).finish();
        x_4
    } }
    lean_obj::lean_const! { pub(crate) c_l_std_sat_aig_term_u27e6_x2c_x2c_u27e7_closed_4 "Std.Internal.Sat.AIG.«term⟦_,_,_⟧»._closed_4" = {
        let x_1 = c_l_std_sat_aig_term_u27e6_x2c_u27e7_closed_18();
        let x_2 = c_l_std_sat_aig_term_u27e6_x2c_x2c_u27e7_closed_3();
        let x_3 = c_l_std_sat_aig_term_u27e6_x2c_u27e7_closed_6();
        let x_4 = ctor(2, [x_3.clone(), x_2.clone(), x_1.clone()], 0).finish();
        x_4
    } }
    lean_obj::lean_const! { pub(crate) c_l_std_sat_aig_term_u27e6_x2c_x2c_u27e7_closed_5 "Std.Internal.Sat.AIG.«term⟦_,_,_⟧»._closed_5" = {
        let x_1 = c_l_std_sat_aig_term_u27e6_x2c_x2c_u27e7_closed_4();
        let x_2 = boxed(1024);
        let x_3 = c_l_std_sat_aig_term_u27e6_x2c_x2c_u27e7_closed_1();
        let x_4 = ctor(3, [x_3.clone(), x_2.clone(), x_1.clone()], 0).finish();
        x_4
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Std.Internal.Sat.AIG.term⟦_,_⟧", module = "Std.Internal.Sat.AIG.Basic")] pub c_l_std_sat_aig_term_u27e6_x2c_u27e7 "Std.Internal.Sat.AIG.«term⟦_,_⟧»" = {
        let x_1 = c_l_std_sat_aig_term_u27e6_x2c_u27e7_closed_20();
        x_1
    } }
    lean_obj::lean_const! { pub(crate) c_l_std_sat_aig_term_u27e6_x2c_u27e7_closed_0 "Std.Internal.Sat.AIG.«term⟦_,_⟧»._closed_0" = {
        let x_1 = s("Std");
        x_1
    } }
    lean_obj::lean_const! { pub(crate) c_l_std_sat_aig_term_u27e6_x2c_u27e7_closed_1 "Std.Internal.Sat.AIG.«term⟦_,_⟧»._closed_1" = {
        let x_1 = s("Sat");
        x_1
    } }
    lean_obj::lean_const! { pub(crate) c_l_std_sat_aig_term_u27e6_x2c_u27e7_closed_10 "Std.Internal.Sat.AIG.«term⟦_,_⟧»._closed_10" = {
        let x_1 = c_l_std_sat_aig_term_u27e6_x2c_u27e7_closed_9();
        let x_2 = f_l_lean_name_mkstr1(x_1.clone());
        x_2
    } }
    lean_obj::lean_const! { pub(crate) c_l_std_sat_aig_term_u27e6_x2c_u27e7_closed_11 "Std.Internal.Sat.AIG.«term⟦_,_⟧»._closed_11" = {
        let x_1 = boxed(0);
        let x_2 = c_l_std_sat_aig_term_u27e6_x2c_u27e7_closed_10();
        let x_3 = ctor(7, [x_2.clone(), x_1.clone()], 0).finish();
        x_3
    } }
    lean_obj::lean_const! { pub(crate) c_l_std_sat_aig_term_u27e6_x2c_u27e7_closed_12 "Std.Internal.Sat.AIG.«term⟦_,_⟧»._closed_12" = {
        let x_1 = c_l_std_sat_aig_term_u27e6_x2c_u27e7_closed_11();
        let x_2 = c_l_std_sat_aig_term_u27e6_x2c_u27e7_closed_8();
        let x_3 = c_l_std_sat_aig_term_u27e6_x2c_u27e7_closed_6();
        let x_4 = ctor(2, [x_3.clone(), x_2.clone(), x_1.clone()], 0).finish();
        x_4
    } }
    lean_obj::lean_const! { pub(crate) c_l_std_sat_aig_term_u27e6_x2c_u27e7_closed_13 "Std.Internal.Sat.AIG.«term⟦_,_⟧»._closed_13" = {
        let x_1 = s(", ");
        x_1
    } }
    lean_obj::lean_const! { pub(crate) c_l_std_sat_aig_term_u27e6_x2c_u27e7_closed_14 "Std.Internal.Sat.AIG.«term⟦_,_⟧»._closed_14" = {
        let x_1 = c_l_std_sat_aig_term_u27e6_x2c_u27e7_closed_13();
        let x_2 = ctor(5, [x_1.clone()], 0).finish();
        x_2
    } }
    lean_obj::lean_const! { pub(crate) c_l_std_sat_aig_term_u27e6_x2c_u27e7_closed_15 "Std.Internal.Sat.AIG.«term⟦_,_⟧»._closed_15" = {
        let x_1 = c_l_std_sat_aig_term_u27e6_x2c_u27e7_closed_14();
        let x_2 = c_l_std_sat_aig_term_u27e6_x2c_u27e7_closed_12();
        let x_3 = c_l_std_sat_aig_term_u27e6_x2c_u27e7_closed_6();
        let x_4 = ctor(2, [x_3.clone(), x_2.clone(), x_1.clone()], 0).finish();
        x_4
    } }
    lean_obj::lean_const! { pub(crate) c_l_std_sat_aig_term_u27e6_x2c_u27e7_closed_16 "Std.Internal.Sat.AIG.«term⟦_,_⟧»._closed_16" = {
        let x_1 = c_l_std_sat_aig_term_u27e6_x2c_u27e7_closed_11();
        let x_2 = c_l_std_sat_aig_term_u27e6_x2c_u27e7_closed_15();
        let x_3 = c_l_std_sat_aig_term_u27e6_x2c_u27e7_closed_6();
        let x_4 = ctor(2, [x_3.clone(), x_2.clone(), x_1.clone()], 0).finish();
        x_4
    } }
    lean_obj::lean_const! { pub(crate) c_l_std_sat_aig_term_u27e6_x2c_u27e7_closed_17 "Std.Internal.Sat.AIG.«term⟦_,_⟧»._closed_17" = {
        let x_1 = s("⟧");
        x_1
    } }
    lean_obj::lean_const! { pub(crate) c_l_std_sat_aig_term_u27e6_x2c_u27e7_closed_18 "Std.Internal.Sat.AIG.«term⟦_,_⟧»._closed_18" = {
        let x_1 = c_l_std_sat_aig_term_u27e6_x2c_u27e7_closed_17();
        let x_2 = ctor(5, [x_1.clone()], 0).finish();
        x_2
    } }
    lean_obj::lean_const! { pub(crate) c_l_std_sat_aig_term_u27e6_x2c_u27e7_closed_19 "Std.Internal.Sat.AIG.«term⟦_,_⟧»._closed_19" = {
        let x_1 = c_l_std_sat_aig_term_u27e6_x2c_u27e7_closed_18();
        let x_2 = c_l_std_sat_aig_term_u27e6_x2c_u27e7_closed_16();
        let x_3 = c_l_std_sat_aig_term_u27e6_x2c_u27e7_closed_6();
        let x_4 = ctor(2, [x_3.clone(), x_2.clone(), x_1.clone()], 0).finish();
        x_4
    } }
    lean_obj::lean_const! { pub(crate) c_l_std_sat_aig_term_u27e6_x2c_u27e7_closed_2 "Std.Internal.Sat.AIG.«term⟦_,_⟧»._closed_2" = {
        let x_1 = s("AIG");
        x_1
    } }
    lean_obj::lean_const! { pub(crate) c_l_std_sat_aig_term_u27e6_x2c_u27e7_closed_20 "Std.Internal.Sat.AIG.«term⟦_,_⟧»._closed_20" = {
        let x_1 = c_l_std_sat_aig_term_u27e6_x2c_u27e7_closed_19();
        let x_2 = boxed(1024);
        let x_3 = c_l_std_sat_aig_term_u27e6_x2c_u27e7_closed_4();
        let x_4 = ctor(3, [x_3.clone(), x_2.clone(), x_1.clone()], 0).finish();
        x_4
    } }
    lean_obj::lean_const! { pub(crate) c_l_std_sat_aig_term_u27e6_x2c_u27e7_closed_3 "Std.Internal.Sat.AIG.«term⟦_,_⟧»._closed_3" = {
        let x_1 = s("term⟦_,_⟧");
        x_1
    } }
    lean_obj::lean_const! { pub(crate) c_l_std_sat_aig_term_u27e6_x2c_u27e7_closed_4 "Std.Internal.Sat.AIG.«term⟦_,_⟧»._closed_4" = {
        let x_1 = c_l_std_sat_aig_term_u27e6_x2c_u27e7_closed_3();
        let x_2 = c_l_std_sat_aig_term_u27e6_x2c_u27e7_closed_2();
        let x_3 = c_l_std_sat_aig_term_u27e6_x2c_u27e7_closed_1();
        let x_int = s("Internal");
        let x_4 = c_l_std_sat_aig_term_u27e6_x2c_u27e7_closed_0();
        let x_5 = f_l_lean_name_mkstr5(x_4.clone(), x_int.clone(), x_3.clone(), x_2.clone(), x_1.clone());
        x_5
    } }
    lean_obj::lean_const! { pub(crate) c_l_std_sat_aig_term_u27e6_x2c_u27e7_closed_5 "Std.Internal.Sat.AIG.«term⟦_,_⟧»._closed_5" = {
        let x_1 = s("andthen");
        x_1
    } }
    lean_obj::lean_const! { pub(crate) c_l_std_sat_aig_term_u27e6_x2c_u27e7_closed_6 "Std.Internal.Sat.AIG.«term⟦_,_⟧»._closed_6" = {
        let x_1 = c_l_std_sat_aig_term_u27e6_x2c_u27e7_closed_5();
        let x_2 = f_l_lean_name_mkstr1(x_1.clone());
        x_2
    } }
    lean_obj::lean_const! { pub(crate) c_l_std_sat_aig_term_u27e6_x2c_u27e7_closed_7 "Std.Internal.Sat.AIG.«term⟦_,_⟧»._closed_7" = {
        let x_1 = s("⟦");
        x_1
    } }
    lean_obj::lean_const! { pub(crate) c_l_std_sat_aig_term_u27e6_x2c_u27e7_closed_8 "Std.Internal.Sat.AIG.«term⟦_,_⟧»._closed_8" = {
        let x_1 = c_l_std_sat_aig_term_u27e6_x2c_u27e7_closed_7();
        let x_2 = ctor(5, [x_1.clone()], 0).finish();
        x_2
    } }
    lean_obj::lean_const! { pub(crate) c_l_std_sat_aig_term_u27e6_x2c_u27e7_closed_9 "Std.Internal.Sat.AIG.«term⟦_,_⟧»._closed_9" = {
        let x_1 = s("term");
        x_1
    } }
}
