//! Port of Lean v4.35.0's `src/Lean/Meta/Tactic/BVDecide/Counterexample.lean` (Copyright (c) 2024
//! Lean FRO, LLC, Apache 2.0): reading a SAT assignment back as bitvector values of the atoms, and
//! explaining a counterexample (uninterpreted symbols, unused relevant hypotheses).
//!
//! `DiagnosisM` and the explainers are private to the file and never escape
//! `explainCounterExampleQuality`: their state is plain Rust here, with Lean's own hash sets where
//! their iteration order reaches the message. Safe code over lean-types handles;
//! its C entries are generated (by its `#[lean_export]` attributes).

use crate::core::rt::message::{MessageData, of_str};
use crate::meta::basic::MetaOps;
use lean_obj::{HashEq, Int, LArray, Nat, Obj, Value};
use lean_types::init::prelude::{BitVec, BitVecApi, Fin, FinApi, Name};
use lean_types::lean::exception::Exception;
use lean_types::lean::expr::{Expr, ExprView};
use lean_types::lean::meta::tactic::bv_decide::counterexample::CounterExample;
use lean_types::lean::meta::tactic::bv_decide::normalize::basic::Hyp;
use lean_types::lean_std::data::hash_map::basic::HashMap;
use lean_types::lean_std::data::hash_set::basic::HashSet;
use lean_types::lean_std::data::tree_map::basic::TreeMap;
use lean_types::lean_std::tactic::bv_decide::bitblast::bv_expr::basic::{
    BVBit, BVBitApi, PackedBitVec, PackedBitVecApi,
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

/// The reflection's atoms: atom number ↦ (width, expression, synthetic).
pub type AtomsAssignment = HashMap<Nat, Prod<Nat, Prod<Expr, Boxed<bool>>>>;

/// `BitVec.ofNat w n`: `n` modulo `2^w`.
fn bitvec_of_nat(w: &Nat, n: &Nat) -> BitVec {
    let m = pow2(w);
    BitVec::mk(Fin::mk(n.modulo(&m)))
}

/// `Hashable BVBit` and `BEq BVBit` (Std's derived instances), for the `Std.HashMap BVBit Nat`
/// that maps an atom's bit to its CNF variable.
pub(crate) struct BVBitOps;

impl KeyOps for BVBitOps {
    fn hash(&self, k: &Obj) -> u64 {
        lean_types::derive_hand::bv_bit_hash(BVBit::cast_ref(k))
    }
    fn eq(&self, a: &Obj, b: &Obj) -> bool {
        lean_types::derive_hand::bv_bit_dec_eq(BVBit::cast_ref(a), BVBit::cast_ref(b))
    }
}

/// `atomsAssignment[k]!`: the atom's width, expression and synthetic flag, or `get!`'s panic and
/// `default`.
fn atom_entry(atoms: &AtomsAssignment, k: &Nat) -> (Nat, Expr, bool) {
    match atoms.get(k) {
        Some(p) => (p.fst().clone(), p.snd().fst().clone(), p.snd().snd().get()),
        None => {
            crate::sym::sym_m::lean_panic(
                "PANIC at Std.DHashMap.Internal.AssocList.get! Std.Data.DHashMap.Internal.AssocList.Basic:163:11: key is not present in hash table",
            );
            (Nat::small(0), Expr::bvar(Nat::small(0)), false)
        }
    }
}

/// `reconstructCounterExample var2Cnf assignment aigSize atomsAssignment`: the value of each
/// non-synthetic atom, its bits read from the assignment at their CNF variable past the AIG's
/// nodes (a bit past the assignment's end true, as CaDiCaL sets it). `var2Cnf` is the
/// `Std.HashMap BVBit Nat` of `relabelNat'`, read in its fold order (`filter`, then `toArray`).
pub fn reconstruct_counter_example(
    var2cnf: &Obj,
    assignment: &LArray<Prod<Boxed<bool>, Nat>>,
    aig_size: &Nat,
    atoms: &AtomsAssignment,
) -> LArray<Prod<Expr, PackedBitVec>> {
    type BitMap = TreeMap<Nat, Boxed<bool>>;
    let cmp = |a: &Nat, b: &Nat| a.cmp(b);
    let bits: Vec<(BVBit, Nat)> = hraw::fold(var2cnf, Vec::new(), |mut v, k, n| {
        v.push((BVBit::cast_ref(k).clone(), Nat::cast_ref(n).clone()));
        v
    });
    let mut sparse: HashMap<Nat, BitMap> = HashMap::empty();
    for (bit, cnf_var) in bits {
        let (_, _, synthetic) = atom_entry(atoms, bit.var());
        if synthetic {
            continue;
        }
        let idx = cnf_var.add(aig_size);
        let var_set = idx
            .to_u64()
            .and_then(|i| assignment.get(i as usize))
            .map_or(true, |p| p.fst().get());
        let bit_var = bit.var().clone();
        let bit_map = sparse.get(&bit_var).cloned().unwrap_or_else(BitMap::empty);
        let bit_idx = Nat::cast_ref(bit.idx().as_obj()).clone();
        let bit_map = bit_map.insert(cmp, bit_idx, Boxed::new(var_set));
        sparse = sparse.insert(bit_var, bit_map);
    }
    let mut final_map: Vec<Prod<Expr, PackedBitVec>> = Vec::new();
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
                    "PANIC at Lean.Meta.Tactic.BVDecide.reconstructCounterExample Lean.Meta.Tactic.BVDecide.Counterexample:67:6: assertion violation: bitIdx == currentBit\n      ",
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
        let (_, atom_expr, _) = atom_entry(atoms, &bv_var);
        let packed = PackedBitVec::mk(current.clone(), bitvec_of_nat(&current, &value));
        final_map.push(Prod::new(atom_expr, packed));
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

/// `Diagnosis`.
struct Diagnosis {
    uninterpreted_symbols: HashSet<Expr>,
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
/// user wrote them (a fixed-width integer, a `Bool`, an enumeration constructor).
fn transform_equation(m: &mut MetaM<'_>, var: &Expr, value: &PackedBitVec) -> Res<(Expr, Expr)> {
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
        return Ok((
            args[0].clone(),
            c0(if b { "Bool.true" } else { "Bool.false" }),
        ));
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
        && let lean_types::init::prelude::NameView::Str { pre: p, str: s } = decl_name.view()
    {
        if s.as_str() == "enumToBitVec" {
            let p = p.clone();
            let info = crate::core::rt::monad_env::get_const_info(m, p.clone())?;
            use lean_types::lean::declaration::ConstantInfoView;
            let ConstantInfoView::InductInfo { val } = info.view() else {
                crate::sym::sym_m::lean_panic(
                    "PANIC at _private.Lean.Meta.Tactic.BVDecide.Counterexample.0.Lean.Meta.Tactic.BVDecide.DiagnosisM.diagnose.transformEquation Lean.Meta.Tactic.BVDecide.Counterexample:219:61: unreachable code has been reached",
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

/// `DiagnosisM.diagnose`: the derived equations, the uninterpreted symbols, and the unused
/// hypotheses that mention a free variable of the counterexample. Its state is the plain Rust
/// `Diagnosis`: `DiagnosisM.run`, `DiagnosisM.unusedHyps`, `DiagnosisM.equations`,
/// `DiagnosisM.addUninterpretedSymbol`, `DiagnosisM.addUnusedRelevantHypothesis`,
/// `DiagnosisM.addDerivedEquation` and `DiagnosisM.checkRelevantHypsUsed` are inline here.
fn diagnose(m: &mut MetaM<'_>, cex: &CounterExample) -> Res<Diagnosis> {
    let mut d = Diagnosis {
        uninterpreted_symbols: HashSet::empty(),
        unused_relevant_hypotheses: HashSet::<Expr>::empty().into_obj(),
        derived_equations: Vec::new(),
    };

    for eq in cex.equations().iter() {
        let (var, value) = transform_equation(m, eq.fst(), eq.snd())?;
        d.derived_equations.push((var.clone(), value));
        match var.view() {
            ExprView::Fvar { fvar_id } => {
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
            _ => d.uninterpreted_symbols = d.uninterpreted_symbols.insert(var.clone()),
        }
    }
    Ok(d)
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
/// assignment preceded by what makes it spurious, if anything (`explainers` =
/// `uninterpretedExplainer` and `unusedRelevantHypothesesExplainer`, inline).
pub fn explain_counter_example_quality(
    m: &mut MetaM<'_>,
    cex: &CounterExample,
) -> Res<MessageData> {
    let goal = cex.goal().clone();
    let d = m.with_mvar_context(&goal, |m| diagnose(m, cex))?;
    let of_expr = |e: &Expr| -> Box<dyn FnOnce(MessageData) -> MessageData + '_> {
        let e = e.clone();
        Box::new(move |pre| MessageData::compose(pre, crate::core::rt::message::of_expr(&e)))
    };
    // `uninterpretedExplainer`, `unusedRelevantHypothesesExplainer`.
    let uninterpreted: Vec<Expr> = set_to_list(d.uninterpreted_symbols.obj())
        .iter()
        .map(|o| Expr::cast_ref(o).clone())
        .collect();
    let hyps: Vec<Box<dyn FnOnce(MessageData) -> MessageData + '_>> =
        set_to_list(&d.unused_relevant_hypotheses)
            .iter()
            .map(|o| -> Box<dyn FnOnce(MessageData) -> MessageData + '_> {
                let h = Hyp::cast_ref(o).clone();
                Box::new(move |pre| {
                    let t = MessageData::compose(
                        pre,
                        crate::core::rt::message::of_expr(&h.r#type().clone()),
                    );
                    let v = MessageData::compose(t, of_str(" derived via "));
                    MessageData::compose(
                        v,
                        crate::sym::bv_decide::normalize::basic::entry_hyp_source_msg(
                            h.source().clone(),
                        ),
                    )
                })
            })
            .collect();
    let explanations: Vec<MessageData> = [
        explain(
            "It abstracted the following unsupported expressions as opaque variables:",
            uninterpreted.iter().map(of_expr).collect(),
        ),
        explain(
            "The following potentially relevant hypotheses could not be used:",
            hyps,
        ),
    ]
    .into_iter()
    .flatten()
    .collect();
    let mut err = of_str("");
    if explanations.is_empty() {
        err = MessageData::compose(
            err,
            of_str("The prover found a counterexample, consider the following assignment:\n"),
        );
    } else {
        err = MessageData::compose(
            err,
            of_str("The prover found a potentially spurious counterexample:\n"),
        );
        let bullets = explanations.iter().fold(of_str(""), |acc, e| {
            MessageData::compose(
                MessageData::compose(MessageData::compose(acc, of_str("- ")), e.clone()),
                of_str("\n"),
            )
        });
        err = MessageData::compose(err, bullets);
        err = MessageData::compose(err, of_str("Consider the following assignment:\n"));
    }
    for (var, value) in d.derived_equations {
        let eq = MessageData::compose(
            MessageData::compose(
                MessageData::compose(crate::core::rt::message::of_expr(&var), of_str(" = ")),
                crate::core::rt::message::of_expr(&value),
            ),
            of_str("\n"),
        );
        err = MessageData::compose(err, eq);
    }
    Ok(err)
}

// ----- C entries (the compiled signatures' argument forms)

/// `reconstructCounterExample var2Cnf assignment aigSize atomsAssignment`.
#[lean_obj::lean_export("Lean.Meta.Tactic.BVDecide.reconstructCounterExample", boxed)]
pub fn entry_reconstruct_counter_example(
    var2cnf: Obj,
    assignment: &LArray<Prod<Boxed<bool>, Nat>>,
    aig_size: &Nat,
    atoms: &AtomsAssignment,
) -> LArray<Prod<Expr, PackedBitVec>> {
    reconstruct_counter_example(&var2cnf, assignment, aig_size, atoms)
}

/// `explainCounterExampleQuality counterExample`.
#[lean_obj::lean_export("Lean.Meta.Tactic.BVDecide.explainCounterExampleQuality", boxed)]
pub fn entry_explain_counter_example_quality(
    m: &mut MetaM<'_>,
    cex: CounterExample,
) -> Res<MessageData> {
    explain_counter_example_quality(m, &cex)
}
