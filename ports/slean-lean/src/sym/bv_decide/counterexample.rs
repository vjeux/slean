//! Port of Lean v4.37.0's `src/Lean/Meta/Tactic/BVDecide/Counterexample.lean` (Copyright (c) 2024
//! Lean FRO, LLC, Apache 2.0): reading a SAT assignment back as bitvector values of the atoms, and
//! explaining a counterexample (uninterpreted symbols, unused relevant hypotheses).
//!
//! `DiagnosisM` and the explainers are private to the file and never escape
//! `explainCounterExampleQuality`: their state is plain Rust here, with Lean's own hash sets where
//! their iteration order reaches the message. Safe code over lean-types handles;
//! its C entries are generated (by its `#[lean_export]` attributes).

use crate::core::rt::core_m::CoreOps;
use crate::core::rt::message::{MessageData, of_str};
use crate::meta::basic::MetaOps;
use lean_obj::{HashEq, Int, LArray, Nat, Obj, Value};
use lean_types::init::prelude::{BitVec, BitVecApi, Fin, FinApi, Name};
use lean_types::lean::exception::Exception;
use lean_types::lean::expr::{Expr, ExprView};
use lean_types::lean::meta::tactic::bv_decide::counterexample::{
    CounterExample, Diagnosis, DiagnosisApi,
};
use lean_types::lean::meta::tactic::bv_decide::normalize::hyp::Hyp;
use lean_types::lean_std::data::hash_map::basic::HashMap;
use lean_types::lean_std::data::hash_set::basic::HashSet;
use lean_types::lean_std::data::tree_map::basic::TreeMap;
use lean_types::lean_std::internal::sat::aig::basic::{AIG, DeclView};
use lean_types::lean_std::tactic::bv_decide::bitblast::bv_expr::basic::{
    BVBit, PackedBitVec, PackedBitVecApi,
};
use lean_types::monad::MetaM;
use lean_types::prelude::*;
use lean_types::{Boxed, Prod};
use slean_rt::containers::hash_map::raw as hraw;
use slean_rt::containers::key::KeyOps;
use slean_rt::containers::{HashMapExt, HashSetExt, TreeMapExt};

/// `2 ^ k`.
fn pow2(k: &Nat) -> Nat {
    slean_rt::nat::pow(&Nat::small(2), k)
}

type Res<T> = Result<T, Exception>;

/// `BitVec.ofNat w n`: `n` modulo `2^w`.
fn bitvec_of_nat(w: &Nat, n: &Nat) -> BitVec {
    let m = pow2(w);
    BitVec::mk(Fin::mk(n.modulo(&m)))
}

/// `reconstructCounterExample aig assignment atomsAssignment`: each atom's value (its bits read
/// from the assignment, a bit past the assignment's end true, as CaDiCaL sets it), then the atoms
/// with no bit in the AIG as zero.
pub fn reconstruct_counter_example(
    aig: &AIG<BVBit>,
    assignment: &LArray<Prod<Boxed<bool>, Nat>>,
    atoms: &HashMap<Nat, Prod<Nat, Prod<Expr, Boxed<bool>>>>,
) -> LArray<Prod<Expr, Prod<Boxed<bool>, PackedBitVec>>> {
    let bits = aig
        .decls()
        .iter()
        .enumerate()
        .filter_map(|(idx, decl)| match decl.view() {
            DeclView::Atom { idx: bit_var } => {
                Some((idx, bit_var.var().clone(), bit_var.idx().val().clone()))
            }
            _ => None,
        });
    reconstruct_counter_example_of_bits(bits, assignment, atoms)
}

/// `reconstructCounterExample` over the AIG's atoms given as `(node index, variable, bit)` in node
/// order (perf-sat, spec 028 FR9: the flat bitblaster's AIG feeds it; agreed with tactics).
pub fn reconstruct_counter_example_of_bits(
    bits: impl Iterator<Item = (usize, Nat, Nat)>,
    assignment: &LArray<Prod<Boxed<bool>, Nat>>,
    atoms: &HashMap<Nat, Prod<Nat, Prod<Expr, Boxed<bool>>>>,
) -> LArray<Prod<Expr, Prod<Boxed<bool>, PackedBitVec>>> {
    type BitMap = TreeMap<Nat, Boxed<bool>>;
    let cmp = |a: &Nat, b: &Nat| a.cmp(b);
    let mut sparse: HashMap<Nat, BitMap> = HashMap::empty();
    for (idx, var, bit) in bits {
        let var_set = assignment.get(idx).map_or(true, |p| p.fst().get());
        let bit_map = sparse.get(&var).cloned().unwrap_or_else(BitMap::empty);
        let bit_map = bit_map.insert(cmp, bit, Boxed::new(var_set));
        sparse = sparse.insert(var, bit_map);
    }
    let mut final_map: Vec<Prod<Expr, Prod<Boxed<bool>, PackedBitVec>>> = Vec::new();
    let entries: Vec<(Nat, BitMap)> = sparse.fold(Vec::new(), |mut v, k, m| {
        v.push((k.clone(), m.clone()));
        v
    });
    for (bv_var, bit_map) in entries {
        let bits: Vec<(Nat, bool)> = bit_map.foldl(Vec::new(), |mut v, k, b| {
            v.push((k.clone(), b.get()));
            v
        });
        let mut value = Nat::small(0);
        let mut current = Nat::small(0);
        for (bit_idx, bit_value) in bits {
            if bit_idx != current {
                crate::sym::sym_m::lean_panic(
                    "PANIC at Lean.Meta.Tactic.BVDecide.reconstructCounterExample Lean.Meta.Tactic.BVDecide.Counterexample:63:6: assertion violation: bitIdx == currentBit\n      ",
                );
                // The panic's `ForInStep` default, `.done (0, 0)`, ends the loop.
                value = Nat::small(0);
                current = Nat::small(0);
                break;
            }
            if bit_value {
                value = value.add(&pow2(&current));
            }
            current = current.add(&Nat::small(1));
        }
        let (atom_expr, synthetic) = match atoms.get(&bv_var) {
            Some(p) => (p.snd().fst().clone(), p.snd().snd().get()),
            None => {
                crate::sym::sym_m::lean_panic(
                    "PANIC at Std.DHashMap.Internal.AssocList.get! Std.Data.DHashMap.Internal.AssocList.Basic:163:11: key is not present in hash table",
                );
                (Expr::bvar(Nat::small(0)), false)
            }
        };
        let packed = PackedBitVec::mk(current.clone(), bitvec_of_nat(&current, &value));
        final_map.push(Prod::new(
            atom_expr,
            Prod::new(Boxed::new(synthetic), packed),
        ));
    }
    let rest: Vec<(Nat, Nat, Expr, bool)> = atoms.fold(Vec::new(), |mut v, k, p| {
        v.push((
            k.clone(),
            p.fst().clone(),
            p.snd().fst().clone(),
            p.snd().snd().get(),
        ));
        v
    });
    for (atom_id, width, atom_expr, synthetic) in rest {
        if sparse.contains(&atom_id) {
            continue;
        }
        let packed = PackedBitVec::mk(width.clone(), bitvec_of_nat(&width, &Nat::small(0)));
        final_map.push(Prod::new(
            atom_expr,
            Prod::new(Boxed::new(synthetic), packed),
        ));
    }
    LArray::from_vec(final_map)
}

// ----- DiagnosisM

/// `Hashable Hyp` and `BEq Hyp`: by the hypothesis's type.
struct HypOps;

impl KeyOps for HypOps {
    fn hash(&self, k: &Obj) -> u64 {
        <lean_types::lean::expr::kinds::Expr as HashEq>::lean_hash(Hyp::cast_ref(k).r#type().obj())
    }
    fn eq(&self, a: &Obj, b: &Obj) -> bool {
        <lean_types::lean::expr::kinds::Expr as HashEq>::lean_beq(
            Hyp::cast_ref(a).r#type().obj(),
            Hyp::cast_ref(b).r#type().obj(),
        )
    }
}

/// The elements of a `Std.HashSet` in its `toList` order (its fold order).
fn set_to_list(s: &Obj) -> Vec<Obj> {
    hraw::fold(s, Vec::new(), |mut v, k, _| {
        v.push(k.clone());
        v
    })
}

/// `Diagnosis`, as `DiagnosisM.diagnose` builds it (its Lean structure once done:
/// [`DiagnosisBuilder::finish`]).
struct DiagnosisBuilder {
    uninterpreted_symbols: HashSet<Expr>,
    function_symbols: Vec<Expr>,
    function_symbol_set: HashSet<Expr>,
    unused_relevant_hypotheses: Obj,
    derived_equations: Vec<(Expr, Expr)>,
}

fn c0(n: &str) -> Expr {
    Expr::r#const(crate::sym::names::make(n), lean_types::List::nil())
}

fn app(f: Expr, args: &[&Expr]) -> Expr {
    args.iter().fold(f, |f, a| Expr::app(f, (*a).clone()))
}

fn ofnat0() -> Expr {
    Expr::r#const(
        crate::sym::names::make("OfNat.ofNat"),
        lean_types::List::cons(
            lean_types::lean::level::Level::zero(),
            lean_types::List::nil(),
        ),
    )
}

/// `toExpr (a : UIntN)` (`UInt8` … `USize`): `OfNat.ofNat T (lit n) (T.instOfNat (lit n))`.
fn uint_to_expr(ty: &str, n: &Nat) -> Expr {
    let r = crate::data::vocab::expr::mk_raw_nat_lit(n.clone());
    app(
        ofnat0(),
        &[
            &c0(ty),
            &r,
            &Expr::app(c0(&format!("{ty}.instOfNat")), r.clone()),
        ],
    )
}

/// `toExpr (i : IntN)` (`Int8` … `ISize`): a numeral, negated with `Neg.neg` below zero.
fn int_to_expr(ty: &str, i: &Int) -> Expr {
    let mk_nat = |n: Nat| {
        let r = crate::data::vocab::expr::mk_raw_nat_lit(n);
        app(
            ofnat0(),
            &[
                &c0(ty),
                &r,
                &Expr::app(c0(&format!("{ty}.instOfNat")), r.clone()),
            ],
        )
    };
    if i >= &Int::from_i64(0) {
        mk_nat(i.nat_abs())
    } else {
        let neg = Expr::r#const(
            crate::sym::names::make("Neg.neg"),
            lean_types::List::cons(
                lean_types::lean::level::Level::zero(),
                lean_types::List::nil(),
            ),
        );
        app(
            neg,
            &[&c0(ty), &c0(&format!("{ty}.instNeg")), &mk_nat(i.nat_abs())],
        )
    }
}

/// `toExpr (bv : BitVec w)`: `BitVec.ofNat w n`.
fn bitvec_to_expr(w: &Nat, n: &Nat) -> Expr {
    app(
        c0("BitVec.ofNat"),
        &[
            &crate::data::vocab::expr::mk_nat_lit(w.clone()),
            &crate::data::vocab::expr::mk_nat_lit(n.clone()),
        ],
    )
}

/// `bv.toInt` of a `w`-bit value: its two's complement reading.
fn to_int(w: &Nat, n: &Nat) -> Int {
    let half = pow2(w);
    // `if 2 * n < 2^w then n else n - 2^w`
    if n.add(n) < half {
        Int::of_nat(n)
    } else {
        Int::of_nat(n).sub(&Int::of_nat(&half))
    }
}

/// `throwError m!"Value for {T} was not {k} bits but {w} bits"`.
fn width_error<T>(m: &mut MetaM<'_>, ty: &str, bits: u32, w: &Nat) -> Res<T> {
    let msg = MessageData::compose(
        MessageData::compose(
            of_str(&format!("Value for {ty} was not {bits} bits but ")),
            crate::core::rt::message::of_text(&w.to_string()),
        ),
        of_str(" bits"),
    );
    crate::meta::imports::throw_error_meta(m, msg)
}

/// `diagnose.transformEquation var value` (private): the equation's variable and value as the
/// user wrote them (an EPR predicate application or sort element first, else a bit vector), and
/// the free variable it is about, if any.
fn transform_equation(
    m: &mut MetaM<'_>,
    var: &Expr,
    value: &PackedBitVec,
) -> Res<(Expr, Expr, Option<lean_types::lean::expr::FVarId>)> {
    let fvar_id_q = |e: &Expr| match e.view() {
        ExprView::Fvar { fvar_id } => Some(fvar_id.clone()),
        _ => None,
    };
    if let Some((var, value)) = transform_epr_equation_q(m, var, value)? {
        let fvar = fvar_id_q(&crate::sym::expr_match::safe::spine(&var).0);
        return Ok((var, value, fvar));
    }
    let (var, value) = transform_bit_vec_equation(m, var, value)?;
    let fvar = fvar_id_q(&var);
    Ok((var, value, fvar))
}

/// Whether the bit vector of `value` is `1` (`value.bv == 1`).
fn is_one(value: &PackedBitVec) -> bool {
    let w = value.w().clone();
    *value.bv().to_fin().val() == Nat::small(1).modulo(&pow2(&w))
}

/// `diagnose.transformEprEquation? var value` (private): an EPR predicate atom as the predicate
/// application and its truth value, or an EPR sort element as the element and its name
/// (`<sort>ᵢ`).
fn transform_epr_equation_q(
    m: &mut MetaM<'_>,
    var: &Expr,
    value: &PackedBitVec,
) -> Res<Option<(Expr, Expr)>> {
    let (f, args) = crate::sym::expr_match::safe::spine(var);
    if let ExprView::Const { decl_name, .. } = f.view()
        && *decl_name == crate::sym::names::make("BitVec.ofBool")
        && args.len() == 1
    {
        let Some((pred_app, prop)) = is_epr_pred_app_q(&args[0]) else {
            return Ok(None);
        };
        let one = is_one(value);
        let value = match (prop, one) {
            (true, true) => "True",
            (true, false) => "False",
            (false, true) => "Bool.true",
            (false, false) => "Bool.false",
        };
        return Ok(Some((pred_app, c0(value))));
    }
    let Some((sort, elem)) = is_epr_element_q(var) else {
        return Ok(None);
    };
    let ExprView::Fvar { fvar_id } = sort.view() else {
        return crate::meta::imports::throw_error_meta(m, of_str("EPR sort is not an FVarId"));
    };
    let sort_name = crate::meta::meta_basic::exports::fvar_id_get_user_name(m, fvar_id.clone())?;
    let sub = slean_init::core_data::init::data::repr::nat_to_subscript_string(
        value.bv().to_fin().val().clone(),
    );
    let elem_name = slean_init::core_data::init::meta::defs::name_append_after(sort_name, sub);
    Ok(Some((
        elem,
        Expr::r#const(elem_name, lean_types::List::nil()),
    )))
}

/// `isEprElement? e`: an EPR sort element's encoding (`toBvAux` of an element, or the encoding
/// `toBvFunₙ` of a function applied to such encodings) as its sort and the element (the function
/// applied to the elements).
fn is_epr_element_q(e: &Expr) -> Option<(Expr, Expr)> {
    use slean_rt::containers::HashMapExt;
    let (f, args) = crate::sym::expr_match::safe::spine(e);
    let ExprView::Const { decl_name, .. } = f.view() else {
        return None;
    };
    if *decl_name == crate::sym::names::make("Std.Tactic.BVDecide.EPR.BitVec.toBvAux") {
        if args.len() != 4 {
            return None;
        }
        return Some((args[0].clone(), args[3].clone()));
    }
    use slean_init::sat::lean_std::tactic::bv_decide::epr::bit_vec as eb;
    let arity = eb::to_bv_fun_arity().get(decl_name)?.to_u64()? as usize;
    if args.len() != 5 * arity + 4 {
        return None;
    }
    let elems = args[4 * arity + 4..]
        .iter()
        .map(|arg| is_epr_element_q(arg).map(|(_, elem)| elem))
        .collect::<Option<Vec<Expr>>>()?;
    let elem = elems
        .into_iter()
        .fold(args[4 * arity + 3].clone(), |acc, a| Expr::app(acc, a));
    Some((args[4 * arity].clone(), elem))
}

/// `diagnose.isEprPredApp? e` (private): a full application of a `toBvPredₙ` encoding to EPR
/// sort elements as the original predicate applied to the elements, and whether it is the `Prop`
/// encoding (else the `Bool` one).
fn is_epr_pred_app_q(e: &Expr) -> Option<(Expr, bool)> {
    use slean_rt::containers::HashMapExt;
    let (f, args) = crate::sym::expr_match::safe::spine(e);
    let ExprView::Const { decl_name, .. } = f.view() else {
        return None;
    };
    use slean_init::sat::lean_std::tactic::bv_decide::epr::bit_vec as eb;
    let (arity, prop) = match eb::to_bv_pred_prop_arity().get(decl_name) {
        Some(a) => (a.clone(), true),
        None => (eb::to_bv_pred_bool_arity().get(decl_name)?.clone(), false),
    };
    let arity = arity.to_u64()? as usize;
    if args.len() != 5 * arity + 1 {
        return None;
    }
    let elems = args[4 * arity + 1..]
        .iter()
        .map(|arg| is_epr_element_q(arg).map(|(_, elem)| elem))
        .collect::<Option<Vec<Expr>>>()?;
    let pred = elems
        .into_iter()
        .fold(args[4 * arity].clone(), |acc, a| Expr::app(acc, a));
    Some((pred, prop))
}

/// `diagnose.transformBitVecEquation var value` (private): the equation's variable and value as
/// the user wrote them (a fixed-width integer, a `Bool` or proposition, an enumeration
/// constructor).
fn transform_bit_vec_equation(
    m: &mut MetaM<'_>,
    var: &Expr,
    value: &PackedBitVec,
) -> Res<(Expr, Expr)> {
    let w = value.w().clone();
    let n = value.bv().to_fin().val().clone();
    if matches!(var.view(), ExprView::Fvar { .. }) {
        return Ok((var.clone(), bitvec_to_expr(&w, &n)));
    }
    let (f, args) = crate::sym::expr_match::safe::spine(var);
    let head = match f.view() {
        ExprView::Const { decl_name, .. } => {
            fn name_str(n: &Name) -> Option<String> {
                match n.view() {
                    lean_types::init::prelude::NameView::Anonymous => Some(String::new()),
                    lean_types::init::prelude::NameView::Str { pre, str } => {
                        let p = name_str(pre)?;
                        if p.is_empty() {
                            Some(str.as_str().to_owned())
                        } else {
                            Some(format!("{p}.{}", str.as_str()))
                        }
                    }
                    _ => None,
                }
            }
            name_str(decl_name).unwrap_or_default()
        }
        _ => String::new(),
    };
    let unsigned = |ty: &str, bits: u32| {
        (head == format!("{ty}.toBitVec") && args.len() == 1).then_some((ty.to_string(), bits))
    };
    let w_is = |bits: u64| w == Nat::from_u64(bits);
    if head == "BitVec.ofBool" && args.len() == 1 {
        let one = Nat::small(1).modulo(&pow2(&w));
        let b = n == one;
        let x = &args[0];
        // v4.37: a `Bool.ofProp p` atom stands for the proposition `p`.
        if crate::data::vocab::expr::is_app_of_arity(
            x,
            &crate::sym::names::make("Std.Tactic.BVDecide.Bool.ofProp"),
            Nat::small(1),
        ) {
            let ExprView::App { arg: p, .. } = x.view() else {
                unreachable!("an application")
            };
            return Ok((p.clone(), c0(if b { "True" } else { "False" })));
        }
        return Ok((x.clone(), c0(if b { "Bool.true" } else { "Bool.false" })));
    }
    for (ty, bits) in [
        ("UInt8", 8u32),
        ("UInt16", 16),
        ("UInt32", 32),
        ("UInt64", 64),
    ] {
        if unsigned(ty, bits).is_some() {
            if !w_is(bits as u64) {
                return width_error(m, ty, bits, &w);
            }
            return Ok((args[0].clone(), uint_to_expr(ty, &n)));
        }
    }
    for (name, bits) in [("USize.toBitVec32", 32u32), ("USize.toBitVec64", 64)] {
        if head == name && args.len() == 2 {
            if !w_is(bits as u64) {
                return width_error(m, "USize", bits, &w);
            }
            return Ok((args[0].clone(), uint_to_expr("USize", &n)));
        }
    }
    for (ty, bits) in [("Int8", 8u32), ("Int16", 16), ("Int32", 32), ("Int64", 64)] {
        if head == format!("{ty}.toBitVec") && args.len() == 1 {
            if !w_is(bits as u64) {
                return width_error(m, ty, bits, &w);
            }
            return Ok((args[0].clone(), int_to_expr(ty, &to_int(&w, &n))));
        }
    }
    for (name, bits) in [("ISize.toBitVec32", 32u32), ("ISize.toBitVec64", 64)] {
        if head == name && args.len() == 2 {
            if !w_is(bits as u64) {
                return width_error(m, "ISize", bits, &w);
            }
            // `ISize.ofInt value.bv.toInt`, at 64 bits.
            return Ok((args[0].clone(), int_to_expr("ISize", &to_int(&w, &n))));
        }
    }

    if let ExprView::App { r#fn, arg } = var.view()
        && let ExprView::Const { decl_name, us } = r#fn.view()
    {
        let env = m.inner().env().clone();
        if let Some(p) = crate::sym::bv_decide::normalize::enums::entry_enum_to_bit_vec_type_q(
            env,
            decl_name.clone(),
        )
        .get()
        {
            let p = p.clone();
            let info = crate::core::rt::monad_env::get_const_info(m, p.clone())?;
            use lean_types::lean::declaration::ConstantInfoView;
            let ConstantInfoView::InductInfo { val } = info.view() else {
                crate::sym::sym_m::lean_panic(
                    "PANIC at _private.Lean.Meta.Tactic.BVDecide.Counterexample.0.Lean.Meta.Tactic.BVDecide.DiagnosisM.diagnose.transformEquation Lean.Meta.Tactic.BVDecide.Counterexample:257:61: unreachable code has been reached",
                );
                return Err(
                    crate::lean_globals::lean::exception::INST_INHABITED_EXCEPTION
                        .get()
                        .default()
                        .clone(),
                );
            };
            let ctors: Vec<Name> = val.ctors().iter().cloned().collect();
            let i = n.to_u64().map_or(usize::MAX, |v| v as usize);
            let ctor = match ctors.get(i) {
                Some(c) => c.clone(),
                None => {
                    crate::sym::sym_m::lean_panic(
                        "PANIC at List.get!Internal Init.GetElem:333:18: invalid index",
                    );
                    Name::anonymous()
                }
            };
            return Ok((arg.clone(), Expr::r#const(ctor, us.clone())));
        }
    }

    let _ = m;
    Ok((var.clone(), bitvec_to_expr(&w, &n)))
}

/// `DiagnosisM.diagnose`: the derived equations, the function and uninterpreted symbols, and the
/// unused hypotheses that mention a free variable of the counterexample. Its state is the plain
/// Rust `Diagnosis`: `DiagnosisM.run`, `DiagnosisM.unusedHyps`, `DiagnosisM.equations`,
/// `DiagnosisM.addUninterpretedSymbol`, `DiagnosisM.addFunctionSymbol`,
/// `DiagnosisM.isFunctionSymbol`, `DiagnosisM.addUnusedRelevantHypothesis`,
/// `DiagnosisM.addDerivedEquation` and `DiagnosisM.checkRelevantHypsUsed` are inline here.
fn diagnose(m: &mut MetaM<'_>, cex: &CounterExample) -> Res<Diagnosis> {
    let mut d = DiagnosisBuilder {
        uninterpreted_symbols: HashSet::empty(),
        function_symbols: Vec::new(),
        function_symbol_set: HashSet::empty(),
        unused_relevant_hypotheses: HashSet::<Expr>::empty().into_obj(),
        derived_equations: Vec::new(),
    };

    for fa in cex.function_atoms().iter() {
        if is_epr_pred_app_q(fa).is_some() || is_epr_element_q(fa).is_some() {
            continue;
        }
        d.function_symbol_set = d.function_symbol_set.insert(fa.clone());
        d.function_symbols.push(fa.clone());
    }

    for eq in cex.equations().iter() {
        let (var, value, fvar_id) = transform_equation(m, eq.fst(), eq.snd())?;
        d.derived_equations.push((var.clone(), value));
        match &fvar_id {
            Some(fvar_id) => {
                // `checkRelevantHypsUsed fvarId`.
                for hyp in set_to_list(cex.unused_hypotheses().obj()) {
                    let h = Hyp::cast_ref(&hyp);
                    if crate::data::vocab::expr2::contains_fvar(h.r#type(), fvar_id) {
                        let s = std::mem::replace(&mut d.unused_relevant_hypotheses, Obj::boxed(0));
                        d.unused_relevant_hypotheses =
                            hraw::insert(&HypOps, s, hyp.clone(), Obj::boxed(0), false);
                    }
                }
            }
            None => {
                if d.function_symbol_set.contains(&var) {
                    continue;
                }
                d.uninterpreted_symbols = d.uninterpreted_symbols.insert(var.clone());
            }
        }
    }
    Ok(d.finish())
}

impl DiagnosisBuilder {
    /// The Lean `Diagnosis` the explainers read.
    fn finish(self) -> Diagnosis {
        Diagnosis::mk(
            self.uninterpreted_symbols,
            LArray::from_vec(self.function_symbols),
            self.function_symbol_set,
            HashSet::from_obj(self.unused_relevant_hypotheses),
            LArray::from_vec(
                self.derived_equations
                    .into_iter()
                    .map(|(a, b)| Prod::new(a, b))
                    .collect(),
            ),
        )
    }
}

/// An item of an explainer's list: `m!"{e}"` after its prefix.
fn expr_item<'a>(e: &Expr) -> Box<dyn FnOnce(MessageData) -> MessageData + 'a> {
    let e = e.clone();
    Box::new(move |pre| MessageData::compose(pre, crate::core::rt::message::of_expr(&e)))
}

/// `functionExplainer d`: the expressions used as uninterpreted functions.
fn function_explainer(d: &Diagnosis) -> Option<MessageData> {
    explain(
        "The prover used the following expressions as uninterpreted functions:",
        d.function_symbols().iter().map(expr_item).collect(),
    )
}

/// `uninterpretedExplainer d`: the unsupported expressions abstracted as variables.
fn uninterpreted_explainer(d: &Diagnosis) -> Option<MessageData> {
    let syms: Vec<Expr> = set_to_list(d.uninterpreted_symbols().obj())
        .iter()
        .map(|o| Expr::cast_ref(o).clone())
        .collect();
    explain(
        "It abstracted the following unsupported expressions as opaque variables:",
        syms.iter().map(expr_item).collect(),
    )
}

/// `unusedRelevantHypothesesExplainer d`: the relevant hypotheses the prover could not use.
fn unused_relevant_hypotheses_explainer(d: &Diagnosis) -> Option<MessageData> {
    let hyps: Vec<Box<dyn FnOnce(MessageData) -> MessageData>> =
        set_to_list(d.unused_relevant_hypotheses().obj())
            .iter()
            .map(|o| -> Box<dyn FnOnce(MessageData) -> MessageData> {
                let h = Hyp::cast_ref(o).clone();
                Box::new(move |pre| {
                    let t = MessageData::compose(
                        pre,
                        crate::core::rt::message::of_expr(&h.r#type().clone()),
                    );
                    let v = MessageData::compose(t, of_str(" derived via "));
                    MessageData::compose(
                        v,
                        crate::sym::bv_decide::normalize::hyp::entry_hyp_source_msg(
                            h.source().clone(),
                        ),
                    )
                })
            })
            .collect();
    explain(
        "The following potentially relevant hypotheses could not be used:",
        hyps,
    )
}

/// An explainer's list: the header, then `m!"\n  - {item}"` per element (each item given its
/// prefix, as the interpolation nests it).
fn explain(
    header: &str,
    items: Vec<Box<dyn FnOnce(MessageData) -> MessageData + '_>>,
) -> Option<MessageData> {
    if items.is_empty() {
        return None;
    }
    let mut msg = of_str(header);
    for i in items {
        msg = MessageData::compose(msg, i(of_str("\n  - ")));
    }
    Some(msg)
}

/// `explainCounterExampleQuality counterExample`: the counterexample's message, its
/// assignment preceded by what makes it spurious, if anything (`theoryExplainers` =
/// `functionExplainer`, `spuriousExplainers` = `uninterpretedExplainer` and
/// `unusedRelevantHypothesesExplainer`, inline).
pub fn explain_counter_example_quality(
    m: &mut MetaM<'_>,
    cex: &CounterExample,
) -> Res<MessageData> {
    let goal = cex.goal().clone();
    let d = m.with_mvar_context(&goal, |m| diagnose(m, cex))?;
    // `theoryExplainers`, then `spuriousExplainers`, folded in their order.
    let theory: Vec<MessageData> = [function_explainer(&d)].into_iter().flatten().collect();
    let spurious: Vec<MessageData> = [
        uninterpreted_explainer(&d),
        unused_relevant_hypotheses_explainer(&d),
    ]
    .into_iter()
    .flatten()
    .collect();
    let bullets = |xs: &[MessageData]| {
        xs.iter().fold(of_str(""), |acc, e| {
            MessageData::compose(
                MessageData::compose(MessageData::compose(acc, of_str("- ")), e.clone()),
                of_str("\n"),
            )
        })
    };
    let mut err = of_str("");
    if !theory.is_empty() {
        err = MessageData::compose(err, bullets(&theory));
    }
    if spurious.is_empty() {
        err = MessageData::compose(
            err,
            of_str("The prover found a counterexample, consider the following assignment:\n"),
        );
    } else {
        err = MessageData::compose(
            err,
            of_str("The prover found a potentially spurious counterexample:\n"),
        );
        err = MessageData::compose(err, bullets(&spurious));
        err = MessageData::compose(err, of_str("Consider the following assignment:\n"));
    }
    for p in d.derived_equations().iter() {
        let (var, value) = (p.fst(), p.snd());
        let eq = MessageData::compose(
            MessageData::compose(
                MessageData::compose(crate::core::rt::message::of_expr(var), of_str(" = ")),
                crate::core::rt::message::of_expr(value),
            ),
            of_str("\n"),
        );
        err = MessageData::compose(err, eq);
    }
    Ok(err)
}

// ----- C entries (the compiled signatures' argument forms)

/// `reconstructCounterExample aig assignment atomsAssignment`.
#[lean_obj::lean_export("Lean.Meta.Tactic.BVDecide.reconstructCounterExample", boxed)]
pub fn entry_reconstruct_counter_example(
    aig: AIG<BVBit>,
    assignment: &LArray<Prod<Boxed<bool>, Nat>>,
    atoms: &HashMap<Nat, Prod<Nat, Prod<Expr, Boxed<bool>>>>,
) -> LArray<Prod<Expr, Prod<Boxed<bool>, PackedBitVec>>> {
    reconstruct_counter_example(&aig, assignment, atoms)
}

/// `explainCounterExampleQuality counterExample`.
#[lean_obj::lean_export("Lean.Meta.Tactic.BVDecide.explainCounterExampleQuality", boxed)]
pub fn entry_explain_counter_example_quality(
    m: &mut MetaM<'_>,
    cex: CounterExample,
) -> Res<MessageData> {
    explain_counter_example_quality(m, &cex)
}

/// `functionExplainer d`.
#[lean_obj::lean_export(
    "_private.Lean.Meta.Tactic.BVDecide.Counterexample.0.Lean.Meta.Tactic.BVDecide.functionExplainer"
)]
pub fn entry_function_explainer(d: Diagnosis) -> lean_types::Option<MessageData> {
    lean_types::Option::from_option(function_explainer(&d))
}

/// `uninterpretedExplainer d`.
#[lean_obj::lean_export(
    "_private.Lean.Meta.Tactic.BVDecide.Counterexample.0.Lean.Meta.Tactic.BVDecide.uninterpretedExplainer",
    boxed
)]
pub fn entry_uninterpreted_explainer(d: &Diagnosis) -> lean_types::Option<MessageData> {
    lean_types::Option::from_option(uninterpreted_explainer(d))
}

/// `unusedRelevantHypothesesExplainer d`.
#[lean_obj::lean_export(
    "_private.Lean.Meta.Tactic.BVDecide.Counterexample.0.Lean.Meta.Tactic.BVDecide.unusedRelevantHypothesesExplainer",
    boxed
)]
pub fn entry_unused_relevant_hypotheses_explainer(
    d: &Diagnosis,
) -> lean_types::Option<MessageData> {
    lean_types::Option::from_option(unused_relevant_hypotheses_explainer(d))
}

lean_obj::import! {
    /// `functionExplainer`, as `theoryExplainers` holds it.
    pap fn function_explainer_pap() -> lean_obj::closure::Closure =
        "l___private_Lean_Meta_Tactic_BVDecide_Counterexample_0__Lean_Meta_Tactic_BVDecide_functionExplainer" / 1;
    /// `uninterpretedExplainer._boxed`, as `spuriousExplainers` holds it.
    pap fn uninterpreted_explainer_pap() -> lean_obj::closure::Closure =
        "l___private_Lean_Meta_Tactic_BVDecide_Counterexample_0__Lean_Meta_Tactic_BVDecide_uninterpretedExplainer___boxed" / 1;
    /// `unusedRelevantHypothesesExplainer._boxed`, as `spuriousExplainers` holds it.
    pap fn unused_relevant_hypotheses_explainer_pap() -> lean_obj::closure::Closure =
        "l___private_Lean_Meta_Tactic_BVDecide_Counterexample_0__Lean_Meta_Tactic_BVDecide_unusedRelevantHypothesesExplainer___boxed" / 1;
}

/// This module's closed constants (spec 016): the explainer lists.
pub mod lean_consts {
    lean_obj::lean_const! { #[lean_obj::lean_export("_private.Lean.Meta.Tactic.BVDecide.Counterexample.0.Lean.Meta.Tactic.BVDecide.theoryExplainers", module = "Lean.Meta.Tactic.BVDecide.Counterexample")] pub c_l_private_bvdecide_counterexample_theoryexplainers "_private.Lean.Meta.Tactic.BVDecide.Counterexample.0.Lean.Meta.Tactic.BVDecide.theoryExplainers" = {
        lean_obj::Value::into_obj(<lean_types::List<lean_obj::Obj> as lean_types::ListApi<_>>::from_vec(vec![lean_obj::Value::into_obj(super::function_explainer_pap())]))
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("_private.Lean.Meta.Tactic.BVDecide.Counterexample.0.Lean.Meta.Tactic.BVDecide.spuriousExplainers", module = "Lean.Meta.Tactic.BVDecide.Counterexample")] pub c_l_private_bvdecide_counterexample_spuriousexplainers "_private.Lean.Meta.Tactic.BVDecide.Counterexample.0.Lean.Meta.Tactic.BVDecide.spuriousExplainers" = {
        lean_obj::Value::into_obj(<lean_types::List<lean_obj::Obj> as lean_types::ListApi<_>>::from_vec(vec![
            lean_obj::Value::into_obj(super::uninterpreted_explainer_pap()),
            lean_obj::Value::into_obj(super::unused_relevant_hypotheses_explainer_pap()),
        ]))
    } }
}
