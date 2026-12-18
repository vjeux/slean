//! Port of Lean v4.37.0's `src/Lean/Meta/Tactic/BVDecide/Prover/Cegar/Function.lean` (Copyright
//! (c) 2026 Lean FRO, LLC, Apache 2.0): the UF theory solver of the CEGAR loop. It detects model
//! conflicts with function congruence and adds congruence lemmas as needed (dynamic
//! Ackermannization).
//!
//! `FunModel` (a map from a function's pattern to its known input/output pairs) is Lean's
//! `Std.HashMap`, its keys hashed as Lean hashes them: the pattern by pointer (`Sym.ExprPtr`), the
//! arguments as an `Array PackedBitVec` (`mixHash` from 7 over the derived `Hashable`).

#![forbid(unsafe_code)]

use crate::core::rt::names::name_dotted;
use lean_obj::closure::Closure;
use lean_obj::{LArray, LString, Nat, Obj, Value};
use lean_types::init::prelude::{Name, NameApi};
use lean_types::lean::exception::Exception;
use lean_types::lean::expr::{BinderInfo, Expr};
use lean_types::lean::message::MessageData;
use lean_types::lean::meta::sym::expr_ptr::{ExprPtr, ExprPtrApi};
use lean_types::lean::meta::tactic::bv_decide::normalize::hyp::{
    Hyp, HypApi, HypSource, HypSourceApi,
};
use lean_types::lean::meta::tactic::bv_decide::prover::cegar::basic::{
    CegarHyp, CegarHypApi, CounterExample, CounterExampleApi, FunStateApi as CegarFunStateApi,
    StateApi as CegarStateApi, TheoryStateApi,
};
use lean_types::lean_std::tactic::bv_decide::bitblast::bv_expr::basic::{
    PackedBitVec, PackedBitVecApi,
};
use lean_types::lean_std::tactic::bv_decide::syntax::BVDecideConfigApi;
use lean_types::monad::{CegarM, LemmaM, MetaM, SymM};
use lean_types::prelude::*;
use lean_types::{Prod, ProdApi};
use slean_rt::containers::HashMapExt;
use slean_rt::containers::hash_map::raw;
use slean_rt::containers::key::KeyOps;

type Res<T> = Result<T, Exception>;

/// The `SymM` under a `CegarM`.
fn sym<'b, 'a>(d: &'b mut CegarM<'a>) -> &'b mut SymM<'a> {
    d.inner_mut()
        .inner_mut()
        .inner_mut()
        .inner_mut()
        .inner_mut()
}

/// The `MetaM` under a `CegarM`.
fn meta<'b, 'a>(d: &'b mut CegarM<'a>) -> &'b mut MetaM<'a> {
    sym(d).inner_mut()
}

/// `BVExpr.evalEfficient assign expr` at width `w`: slean-init's Rust (spec 002 FR29: no
/// compiled `evalEfficient`).
fn bv_expr_eval_efficient(w: Nat, assign: Obj, e: Obj) -> Nat {
    use slean_init::sat::lean_std::tactic::bv_decide::bitblast::efficient_eval as ev;
    ev::bv_expr_eval_efficient(&w, assign, Value::cast_ref(&e))
}

/// `BVLogicalExpr.evalEfficient assign expr`.
fn bv_logical_eval_efficient(assign: Obj, e: Obj) -> bool {
    use slean_init::sat::lean_std::tactic::bv_decide::bitblast::efficient_eval as ev;
    ev::bv_logical_eval_efficient(assign, Value::cast_ref(&e))
}

lean_obj::import! {
    /// `ReifiedBVExpr.of x` (Reflect/Reify.lean).
    fn reified_bv_expr_of(l: &mut LemmaM<'_>, e: Expr) -> Result<lean_types::Option<Obj>, Exception> =
        "l_Lean_Meta_Tactic_BVDecide_ReifiedBVExpr_of"(e, l..12);
    /// `ReifiedBVLogical.of x` (Reflect/Reify.lean).
    fn reified_bv_logical_of(l: &mut LemmaM<'_>, e: Expr) -> Result<lean_types::Option<Obj>, Exception> =
        "l_Lean_Meta_Tactic_BVDecide_ReifiedBVLogical_of"(e, l..12);
    /// `addFunctionCongruenceLemma`'s `tacticProof`: `simp +contextual only [implies_true]`.
    pap fn congr_tactic_proof(tactic: LString) -> Closure =
        "l___private_Lean_Meta_Tactic_BVDecide_Prover_Cegar_Function_0__Lean_Meta_Tactic_BVDecide_Cegar_addFunctionCongruenceLemma___lam__0___boxed" / 6;
    /// `addFunctionCongruenceLemma`'s `grindProof`: `return none`.
    pap fn congr_grind_proof(none: Obj) -> Closure =
        "l___private_Lean_Meta_Tactic_BVDecide_Prover_Cegar_Function_0__Lean_Meta_Tactic_BVDecide_Cegar_addFunctionCongruenceLemma___lam__1___boxed" / 6;
}

// ---------------------------------------------------------------------------------------------
// `FunModel`

/// `Sym.ExprPtr` keys: hashed and compared by the expression's address.
struct PtrKey;

impl KeyOps for PtrKey {
    fn hash(&self, k: &Obj) -> u64 {
        <lean_types::lean::meta::sym::expr_ptr::kinds::ExprPtr as lean_obj::HashEq>::lean_hash(k)
    }
    fn eq(&self, a: &Obj, b: &Obj) -> bool {
        <lean_types::lean::meta::sym::expr_ptr::kinds::ExprPtr as lean_obj::HashEq>::lean_beq(a, b)
    }
}

/// `Array PackedBitVec` keys: `instance : Hashable (Array α)` (`mixHash` from 7) over the
/// derived `Hashable PackedBitVec`; equal when of one size and equal pointwise.
struct ArgsKey;

impl KeyOps for ArgsKey {
    fn hash(&self, k: &Obj) -> u64 {
        LArray::<PackedBitVec>::cast_ref(k).iter().fold(7, |r, a| {
            lean_types::hash_eq::mix_hash(
                r,
                crate::sym::bv_decide::instances::packed_bit_vec_hash(a),
            )
        })
    }
    fn eq(&self, a: &Obj, b: &Obj) -> bool {
        let (a, b) = (
            LArray::<PackedBitVec>::cast_ref(a),
            LArray::<PackedBitVec>::cast_ref(b),
        );
        a.len() == b.len() && a.iter().zip(b.iter()).all(|(x, y)| packed_bit_vec_eq(x, y))
    }
}

/// `x == y` on packed bitvectors (the derived `DecidableEq`).
fn packed_bit_vec_eq(x: &PackedBitVec, y: &PackedBitVec) -> bool {
    crate::sym::bv_decide::instances::packed_bit_vec_eq(x, y)
}

/// `FunModel.Entry.new args value funExpr`: `{(args, (value, funExpr))}`.
pub fn entry_new(args: LArray<PackedBitVec>, value: PackedBitVec, fun_expr: Expr) -> Obj {
    entry_insert(raw::empty(8), args, value, fun_expr)
}

/// `entry.insert args value funExpr`.
pub fn entry_insert(
    entry: Obj,
    args: LArray<PackedBitVec>,
    value: PackedBitVec,
    fun_expr: Expr,
) -> Obj {
    raw::insert(
        &ArgsKey,
        entry,
        args.into_obj(),
        Prod::new(value, fun_expr).into_obj(),
        true,
    )
}

/// `funModel.findConflictWith? fn args value`: the application of `fn` registered at `args` with a
/// different value, if any.
pub fn find_conflict_with(
    model: &Obj,
    f: &Expr,
    args: &LArray<PackedBitVec>,
    value: &PackedBitVec,
) -> Option<Expr> {
    let key = ExprPtr::mk(f.clone()).into_obj();
    let (_, entry) = raw::find_entry(&PtrKey, model, &key)?;
    let args = args.clone().into_obj();
    let (_, pair) = raw::find_entry(&ArgsKey, entry, &args)?;
    let pair = Prod::<PackedBitVec, Expr>::cast_ref(pair);
    if !packed_bit_vec_eq(value, pair.fst()) {
        Some(pair.snd().clone())
    } else {
        None
    }
}

/// `funModel.insert fn args value funExpr`: `model.alter ⟨fn⟩`, the entry extended or created.
pub fn fun_model_insert(
    model: Obj,
    f: &Expr,
    args: LArray<PackedBitVec>,
    value: PackedBitVec,
    fun_expr: Expr,
) -> Obj {
    let key = ExprPtr::mk(f.clone()).into_obj();
    match raw::find_entry(&PtrKey, &model, &key) {
        Some((old_key, entry)) => {
            // `alter` keeps the stored key and the entry's position.
            let (old_key, entry) = (old_key.clone(), entry.clone());
            let entry = entry_insert(entry, args, value, fun_expr);
            raw::insert(&PtrKey, model, old_key, entry, true)
        }
        None => {
            let entry = entry_new(args, value, fun_expr);
            raw::insert(&PtrKey, model, key, entry, true)
        }
    }
}

// ---------------------------------------------------------------------------------------------
// Congruence lemmas

/// `withLocalDeclsDND decls k`: one anonymous default local per type, in order.
fn with_local_decls_dnd<R>(
    m: &mut MetaM<'_>,
    types: &[Expr],
    acc: &mut Vec<Expr>,
    k: &mut dyn FnMut(&mut MetaM<'_>, &[Expr]) -> Res<R>,
) -> Res<R> {
    if acc.len() < types.len() {
        let ty = types[acc.len()].clone();
        crate::meta::scoped::with_local_decl_imp(
            m,
            Name::anonymous(),
            BinderInfo::Default,
            ty,
            0,
            |m, x| {
                acc.push(x);
                let r = with_local_decls_dnd(m, types, acc, k);
                acc.pop();
                r
            },
        )
    } else {
        let xs = acc.clone();
        k(m, &xs)
    }
}

/// `lambdaTelescope e k`.
fn lambda_telescope<R>(
    m: &mut MetaM<'_>,
    e: Expr,
    k: impl FnOnce(&mut MetaM<'_>, &[Expr], Expr) -> Res<R>,
) -> Res<R> {
    crate::meta::imports::lambda_telescope_imp(m, e, true, false, true, false, None, false, k)
}

/// `addFunctionCongruenceLemma.mkCongrLemmaForPattern pattern`: for `pattern = fun xs => f xs`,
/// `fun x₁ y₁ … xₙ yₙ (h₁ : x₁ = y₁) … (hₙ : xₙ = yₙ) => congr (… (congrArg pattern h₁) …) hₙ`.
fn mk_congr_lemma_for_pattern(m: &mut MetaM<'_>, pattern: &Expr) -> Res<Expr> {
    lambda_telescope(m, pattern.clone(), |m, lhs_args, _| {
        let lhs_args = lhs_args.to_vec();
        lambda_telescope(m, pattern.clone(), |m, rhs_args, _| {
            let mut equality_types = Vec::new();
            for (l, r) in lhs_args.iter().zip(rhs_args.iter()) {
                equality_types.push(crate::meta::app_builder::mk_eq(m, l.clone(), r.clone())?);
            }
            let rhs_args = rhs_args.to_vec();
            let mut k = |m: &mut MetaM<'_>, equalities: &[Expr]| -> Res<Expr> {
                let first = equalities
                    .first()
                    .cloned()
                    .expect("mkCongrLemmaForPattern: index out of bounds");
                let mut lem = crate::meta::app_builder::mk_app_m(
                    m,
                    &name_dotted("congrArg"),
                    &[pattern.clone(), first],
                )?;
                for equality in equalities.iter().skip(1) {
                    lem = crate::meta::app_builder::mk_app_m(
                        m,
                        &name_dotted("congr"),
                        &[lem, equality.clone()],
                    )?;
                }
                let mut fvars = Vec::new();
                for (l, r) in lhs_args.iter().zip(rhs_args.iter()) {
                    fvars.push(l.clone());
                    fvars.push(r.clone());
                }
                fvars.extend(equalities.iter().cloned());
                crate::meta::binding::mk_lambda_fvars(
                    m,
                    &LArray::from_vec(fvars),
                    lem,
                    false,
                    true,
                    false,
                    true,
                    BinderInfo::Implicit,
                )
            };
            with_local_decls_dnd(m, &equality_types, &mut Vec::new(), &mut k)
        })
    })
}

/// `addFunctionCongruenceLemma.getCongrLemmaForPattern pattern`: the pattern's congruence lemma,
/// cached by the pattern's address.
fn get_congr_lemma_for_pattern(d: &mut CegarM<'_>, pattern: &Expr) -> Res<Expr> {
    let key = ExprPtr::mk(pattern.clone());
    let cached = d.with_state(|s| {
        s.theory_state()
            .fun_state()
            .congr_cache()
            .get(&key)
            .cloned()
    });
    if let Some(lem) = cached {
        return Ok(lem);
    }
    let lem = mk_congr_lemma_for_pattern(meta(d), pattern)?;
    d.state().update(|s| {
        let ts = s.theory_state().clone();
        let cache = ts
            .fun_state()
            .congr_cache()
            .clone()
            .insert(key, lem.clone());
        let fun_state = ts.fun_state().clone().with_congr_cache(cache);
        s.with_theory_state(ts.with_fun_state(fun_state))
    });
    Ok(lem)
}

/// `addFunctionCongruenceLemma lhs rhs mask pattern`: the congruence lemma of `pattern`
/// instantiated at the masked arguments of `lhs` and `rhs`, queued as a new hypothesis.
pub fn add_function_congruence_lemma(
    d: &mut CegarM<'_>,
    lhs: &Expr,
    rhs: &Expr,
    mask: &LArray<lean_types::Boxed<bool>>,
    pattern: &Expr,
) -> Res<()> {
    let lhs_args = crate::data::vocab::expr::get_app_args(lhs.clone());
    let rhs_args = crate::data::vocab::expr::get_app_args(rhs.clone());
    let mut congr_lemma = get_congr_lemma_for_pattern(d, pattern)?;
    for ((l, r), m) in lhs_args.iter().zip(rhs_args.iter()).zip(mask.iter()) {
        if !m.view() {
            continue;
        }
        congr_lemma = crate::data::vocab::expr::mk_app2(congr_lemma, l.clone(), r.clone());
    }
    let congr_lemma = crate::sym::sym_m::share_common_inc(sym(d), congr_lemma)?;
    let congr_statement = crate::sym::infer_type::infer_type(sym(d), congr_lemma.clone())?;
    {
        let stmt = congr_statement.clone();
        crate::core::rt::trace::trace(d, &name_dotted("Meta.Tactic.bv.uf"), move || {
            MessageData::compose(
                crate::data::vocab::message_format::string_to_message_data_port(LString::new(
                    "new lemma: ",
                )),
                crate::data::vocab::message_format::of_expr_port(stmt),
            )
        })?;
    }
    let hyp = CegarHyp::mk(
        Hyp::mk(
            name_dotted("congr"),
            congr_statement,
            congr_lemma,
            HypSource::cegar(),
        ),
        congr_tactic_proof(LString::new("Tactic")).into_obj(),
        congr_grind_proof(lean_types::Option::<Obj>::none().into_obj()).into_obj(),
        false,
    );
    super::basic::push_new_hyp(d, hyp);
    Ok(())
}

// ---------------------------------------------------------------------------------------------
// `checkUf`

/// `⟨0#1⟩`, the value of an atom the counterexample does not assign.
fn zero_packed() -> PackedBitVec {
    PackedBitVec::mk(
        Nat::small(1),
        lean_types::init::prelude::BitVec::from_obj(Nat::small(0).into_obj()),
    )
}

/// `checkUf.evalArgs args mask`: the masked arguments evaluated in the counterexample.
fn eval_args(
    d: &mut CegarM<'_>,
    cex: &CounterExample,
    args: &LArray<Expr>,
    mask: &LArray<lean_types::Boxed<bool>>,
) -> Res<LArray<PackedBitVec>> {
    let atom_cex = cex.atom_cex().clone();
    // `(cex.atomCex.getD · ⟨0#1⟩)`.
    let assign = Closure::from_fn_with(vec![atom_cex.into_obj()], 1, |caps, mut args| {
        let idx = Nat::from_obj(args.pop().expect("the atom index"));
        let m = lean_types::lean_std::data::hash_map::basic::HashMap::<Nat, PackedBitVec>::cast_ref(
            &caps[0],
        );
        m.get(&idx).cloned().unwrap_or_else(zero_packed).into_obj()
    })
    .into_obj();
    let mut relevant: Vec<PackedBitVec> = Vec::new();
    for idx in 0..args.len() {
        let masked = mask
            .get(idx)
            .map(|b| b.view())
            .expect("evalArgs: index out of bounds");
        if !masked {
            continue;
        }
        let arg = args.get(idx).expect("an argument").clone();
        if crate::sym::bv_decide::reflect::reify::is_valid_bit_vec_atom(
            d.inner_mut().inner_mut(),
            &arg,
        )?
        .is_some()
        {
            let Some(reified) = reified_bv_expr_of(d.inner_mut(), arg)?.get().cloned() else {
                return unreachable_cegar(171, 50);
            };
            use lean_types::lean::meta::tactic::bv_decide::reflect::basic::{
                ReifiedBVExpr, ReifiedBVExprApi,
            };
            let reified = ReifiedBVExpr::from_obj(reified);
            let res = bv_expr_eval_efficient(
                reified.width().clone(),
                assign.clone(),
                reified.bv_expr().clone().into_obj(),
            );
            relevant.push(PackedBitVec::mk(
                reified.width().clone(),
                lean_types::init::prelude::BitVec::from_obj(res.into_obj()),
            ));
        } else if crate::sym::bv_decide::reflect::reify::is_valid_bool_atom(
            d.inner_mut().inner_mut(),
            &arg,
        )? {
            let Some(reified) = reified_bv_logical_of(d.inner_mut(), arg)?.get().cloned() else {
                return unreachable_cegar(175, 53);
            };
            use lean_types::lean::meta::tactic::bv_decide::reflect::basic::{
                ReifiedBVLogical, ReifiedBVLogicalApi,
            };
            let reified = ReifiedBVLogical::from_obj(reified);
            let res =
                bv_logical_eval_efficient(assign.clone(), reified.bv_expr().clone().into_obj());
            relevant.push(PackedBitVec::mk(
                Nat::small(1),
                lean_types::init::prelude::BitVec::from_obj(Nat::small(res as usize).into_obj()),
            ));
        } else {
            return unreachable_cegar(179, 8);
        }
    }
    Ok(LArray::from_vec(relevant))
}

/// `unreachable!` in `checkUf.evalArgs` (at `line:col`): Lean's panic message, then the default
/// exception.
fn unreachable_cegar<T>(line: usize, col: usize) -> Res<T> {
    let msg = slean_init::system::init::util::mk_panic_message_with_decl(
        &LString::new("Lean.Meta.Tactic.BVDecide.Prover.Cegar.Function"),
        &LString::new(
            "_private.Lean.Meta.Tactic.BVDecide.Prover.Cegar.Function.0.Lean.Meta.Tactic.BVDecide.Cegar.checkUf.evalArgs",
        ),
        Nat::small(line),
        Nat::small(col),
        &LString::new("unreachable code has been reached"),
    );
    let none = lean_types::init::prelude::Inhabited::mk(Obj::boxed(0));
    let _ = slean_init::core_data::init::prelude::panic(&none, msg);
    Err(
        crate::lean_globals::lean::exception::INST_INHABITED_EXCEPTION
            .get()
            .default()
            .clone(),
    )
}

/// `checkUf cex`: congruence lemmas for the function applications whose values in the
/// counterexample conflict; whether one was added.
pub fn check_uf(d: &mut CegarM<'_>, cex: &CounterExample) -> Res<bool> {
    let cls = name_dotted("Meta.Tactic.bv");
    crate::core::rt::trace::with_trace_node(
        d,
        &cls,
        crate::core::rt::trace::bool_trace_result,
        |_, _| {
            Ok(
                crate::data::vocab::message_format::string_to_message_data_port(LString::new(
                    "UF conflict detection",
                )),
            )
        },
        |d| check_uf_body(d, cex),
        true,
        "",
    )
}

fn check_uf_body(d: &mut CegarM<'_>, cex: &CounterExample) -> Res<bool> {
    use lean_types::lean::meta::tactic::bv_decide::reflect::basic::{
        FunAtomApi, FunStateApi, StateApi as ReifyStateApi, TheoryStateApi as ReifyTheoryStateApi,
    };
    if !super::basic::get_tactic_context(d).config().uf() {
        return Ok(false);
    }
    let fun_state = d
        .inner_mut()
        .inner_mut()
        .with_state(|s| s.theory_state().fun_state().clone());
    let mut fun_model = raw::empty(8);
    let mut added_lemma = false;
    let uf = name_dotted("Meta.Tactic.bv.uf");
    for ((fun_atom, mask), fun_pattern) in fun_state
        .atoms()
        .iter()
        .zip(fun_state.masks().iter())
        .zip(fun_state.patterns().iter())
    {
        let fun_expr = fun_atom.fun_expr().clone();
        let args = eval_args(
            d,
            cex,
            &crate::data::vocab::expr::get_app_args(fun_expr.clone()),
            mask,
        )?;
        let key = if fun_atom.is_bool_atom() {
            crate::sym::bv_decide::reflect::basic::mk_bool_atom_wrapper(sym(d), &fun_expr)?
        } else {
            fun_expr.clone()
        };
        let value = expr_cex_get_bang(cex.expr_cex().clone().into_obj(), key);
        {
            let (f, v, p) = (fun_expr.clone(), value.clone(), fun_pattern.clone());
            crate::core::rt::trace::trace(d, &uf, move || {
                let bv = slean_init::arith::init::data::bit_vec::basic::repr(
                    v.w().clone(),
                    v.bv().clone(),
                );
                let bv = slean_init::core_data::init::data::format::basic::pretty(
                    bv,
                    slean_init::lean_globals::init::data::format::basic::DEF_WIDTH.get(),
                    Nat::small(0),
                    Nat::small(0),
                );
                MessageData::compose(
                    MessageData::compose(
                        MessageData::compose(
                            MessageData::compose(
                                MessageData::compose(
                                    crate::data::vocab::message_format::string_to_message_data_port(
                                        LString::new("Checking: "),
                                    ),
                                    crate::data::vocab::message_format::of_expr_port(f),
                                ),
                                crate::data::vocab::message_format::string_to_message_data_port(
                                    LString::new(", value: "),
                                ),
                            ),
                            crate::core::rt::message::of_text_string(bv),
                        ),
                        crate::data::vocab::message_format::string_to_message_data_port(
                            LString::new(", pattern: "),
                        ),
                    ),
                    crate::data::vocab::message_format::of_expr_port(p),
                )
            })?;
        }
        match find_conflict_with(&fun_model, fun_pattern, &args, &value) {
            Some(conflict) => {
                if slean_leanobj::expr_eq::expr_eqv(&fun_expr, &conflict) {
                    let msg = slean_init::system::init::util::mk_panic_message_with_decl(
                        &LString::new("Lean.Meta.Tactic.BVDecide.Prover.Cegar.Function"),
                        &LString::new("Lean.Meta.Tactic.BVDecide.Cegar.checkUf"),
                        Nat::small(157),
                        Nat::small(6),
                        &LString::new("assertion violation: funAtom.funExpr != conflict\n      "),
                    );
                    // `panic!` in the loop body: the monad's default step (`instInhabitedOfMonad`),
                    // `.done` with the default accumulator, ends the loop with `addedLemma` false.
                    let unit = lean_types::init::prelude::Inhabited::<Obj>::from_obj(Obj::boxed(0));
                    let _ = lean_types::externs::init::prelude::panic_core(&unit, msg);
                    set_current_model(d, raw::empty(8));
                    return Ok(false);
                }
                {
                    let (f, c) = (fun_expr.clone(), conflict.clone());
                    crate::core::rt::trace::trace(d, &uf, move || {
                        MessageData::compose(
                            MessageData::compose(
                                MessageData::compose(
                                    crate::data::vocab::message_format::string_to_message_data_port(
                                        LString::new("Detected UF conflict on: "),
                                    ),
                                    crate::data::vocab::message_format::of_expr_port(f),
                                ),
                                crate::data::vocab::message_format::string_to_message_data_port(
                                    LString::new(" vs "),
                                ),
                            ),
                            crate::data::vocab::message_format::of_expr_port(c),
                        )
                    })?;
                }
                add_function_congruence_lemma(d, &fun_expr, &conflict, mask, fun_pattern)?;
                added_lemma = true;
            }
            None => {
                fun_model = fun_model_insert(fun_model, fun_pattern, args, value, fun_expr);
            }
        }
    }
    set_current_model(d, fun_model);
    Ok(added_lemma)
}

/// `CegarM.modifyTheoryState fun s => { s with funState.currentModel := funModel }` (v4.37).
fn set_current_model(d: &mut CegarM<'_>, fun_model: Obj) {
    let model = FunModel::from_obj(fun_model);
    super::basic::modify_theory_state(d, |ts| {
        let fun_state = ts.fun_state().clone().with_current_model(model);
        ts.with_fun_state(fun_state)
    });
}

// ---------------------------------------------------------------------------------------------
// Entries

use lean_types::lean::meta::tactic::bv_decide::prover::cegar::basic::{Entry as FnEntry, FunModel};

/// `FunModel.Entry.new`.
#[lean_obj::lean_export(
    "_private.Lean.Meta.Tactic.BVDecide.Prover.Cegar.Function.0.Lean.Meta.Tactic.BVDecide.Cegar.FunModel.Entry.new"
)]
pub fn entry_entry_new(args: LArray<PackedBitVec>, value: PackedBitVec, fun_expr: Expr) -> FnEntry {
    FnEntry::from_obj(entry_new(args, value, fun_expr))
}

/// `FunModel.Entry.insert`.
#[lean_obj::lean_export(
    "_private.Lean.Meta.Tactic.BVDecide.Prover.Cegar.Function.0.Lean.Meta.Tactic.BVDecide.Cegar.FunModel.Entry.insert"
)]
pub fn entry_entry_insert(
    entry: FnEntry,
    args: LArray<PackedBitVec>,
    value: PackedBitVec,
    fun_expr: Expr,
) -> FnEntry {
    FnEntry::from_obj(entry_insert(entry.into_obj(), args, value, fun_expr))
}

/// `FunModel.findConflictWith?`.
#[lean_obj::lean_export(
    "_private.Lean.Meta.Tactic.BVDecide.Prover.Cegar.Function.0.Lean.Meta.Tactic.BVDecide.Cegar.FunModel.findConflictWith?",
    boxed
)]
pub fn entry_find_conflict_with(
    model: &FunModel,
    f: &Expr,
    args: &LArray<PackedBitVec>,
    value: &PackedBitVec,
) -> lean_types::Option<Expr> {
    match find_conflict_with(model.obj(), f, args, value) {
        Some(e) => lean_types::Option::some(e),
        None => lean_types::Option::none(),
    }
}

/// `FunModel.insert`.
#[lean_obj::lean_export(
    "_private.Lean.Meta.Tactic.BVDecide.Prover.Cegar.Function.0.Lean.Meta.Tactic.BVDecide.Cegar.FunModel.insert"
)]
pub fn entry_fun_model_insert(
    model: FunModel,
    f: Expr,
    args: LArray<PackedBitVec>,
    value: PackedBitVec,
    fun_expr: Expr,
) -> FunModel {
    FunModel::from_obj(fun_model_insert(
        model.into_obj(),
        &f,
        args,
        value,
        fun_expr,
    ))
}

/// `addFunctionCongruenceLemma`.
#[lean_obj::lean_export(
    "_private.Lean.Meta.Tactic.BVDecide.Prover.Cegar.Function.0.Lean.Meta.Tactic.BVDecide.Cegar.addFunctionCongruenceLemma",
    boxed
)]
pub fn entry_add_function_congruence_lemma(
    d: &mut CegarM<'_>,
    lhs: Expr,
    rhs: Expr,
    mask: LArray<lean_types::Boxed<bool>>,
    pattern: Expr,
) -> Res<()> {
    add_function_congruence_lemma(d, &lhs, &rhs, &mask, &pattern)
}

/// `Cegar.checkUf`.
#[lean_obj::lean_export("Lean.Meta.Tactic.BVDecide.Cegar.checkUf", boxed)]
pub fn entry_check_uf(d: &mut CegarM<'_>, cex: CounterExample) -> Res<bool> {
    check_uf(d, &cex)
}

/// `cex.exprCex[key]!`: the value, or `get!`'s panic message and `default`.
fn expr_cex_get_bang(m: Obj, key: Expr) -> PackedBitVec {
    use slean_rt::containers::HashMapExt;
    let map =
        lean_types::lean_std::data::hash_map::basic::HashMap::<Expr, PackedBitVec>::from_obj(m);
    if let Some(v) = map.get(&key) {
        return v.clone();
    }
    let msg = slean_init::system::init::util::mk_panic_message_with_decl(
        &LString::new("Std.Data.DHashMap.Internal.AssocList.Basic"),
        &LString::new("Std.DHashMap.Internal.AssocList.get!"),
        Nat::small(163),
        Nat::small(11),
        &LString::new("key is not present in hash table"),
    );
    lean_types::externs::init::prelude::panic_core(
        &crate::sym::bv_decide::instances::inhabited_packed_bit_vec(),
        msg,
    )
}

// ---------------------------------------------------------------------------------------------
// `addFunctionCongruenceLemma`'s two proof closures, as entries (their paps reach Rust).

/// `addFunctionCongruenceLemma._lam_0 tactic`: `` `(tactic| simp +contextual only [implies_true]) ``
/// as a tactic sequence, at the current reference (the parser kinds under `Lean.Parser.<tactic>`).
#[lean_obj::lean_export(
    "_private.Lean.Meta.Tactic.BVDecide.Prover.Cegar.Function.0.Lean.Meta.Tactic.BVDecide.Cegar.addFunctionCongruenceLemma._lam_0",
    via = "Lean.Meta.MetaM",
    boxed
)]
pub fn congr_tactic_proof_lam_0(
    m: &mut lean_types::monad::MetaM<'_>,
    tactic: Obj,
) -> Result<lean_types::init::prelude::Syntax, Exception> {
    use lean_types::init::prelude::{NameApi as _, Syntax, SyntaxApi as _};
    use lean_types::lean::core_m::ContextApi as _;
    let tactic = LString::from_obj(tactic);
    let r = m.inner().ctx().r#ref().clone();
    let si = slean_init::core_data::init::prelude::source_info_from_ref(&r, false);
    let k = |s: &str| {
        Name::str(
            Name::str(
                Name::str(
                    Name::str(Name::anonymous(), LString::new("Lean")),
                    LString::new("Parser"),
                ),
                tactic.clone(),
            ),
            LString::new(s),
        )
    };
    let null = Name::str(Name::anonymous(), LString::new("null"));
    let ident = |s: &str| {
        Syntax::from_obj(
            slean_init::core_data::init::meta::defs::mk_ident(Name::str(
                Name::anonymous(),
                LString::new(s),
            ))
            .into_obj(),
        )
    };
    let atom = |s: &str| Syntax::atom(si.clone(), LString::new(s));
    let node =
        |kind: Name, args: Vec<Syntax>| Syntax::node(si.clone(), kind, LArray::from_vec(args));
    let pos_config = node(k("posConfigItem"), vec![atom("+"), ident("contextual")]);
    let opt_config = node(
        k("optConfig"),
        vec![node(
            null.clone(),
            vec![node(k("configItem"), vec![pos_config])],
        )],
    );
    let empty = node(null.clone(), vec![]);
    let only = node(null.clone(), vec![atom("only")]);
    let lemma = node(
        k("simpLemma"),
        vec![empty.clone(), empty.clone(), ident("implies_true")],
    );
    let lemmas = node(
        null.clone(),
        vec![atom("["), node(null.clone(), vec![lemma]), atom("]")],
    );
    let simp = node(
        k("simp"),
        vec![atom("simp"), opt_config, empty.clone(), only, lemmas, empty],
    );
    let seq = node(
        k("tacticSeq"),
        vec![node(k("tacticSeq1Indented"), vec![node(null, vec![simp])])],
    );
    Ok(seq)
}

/// `addFunctionCongruenceLemma._lam_1 none`: `return none` (no `grind` proof).
#[lean_obj::lean_export(
    "_private.Lean.Meta.Tactic.BVDecide.Prover.Cegar.Function.0.Lean.Meta.Tactic.BVDecide.Cegar.addFunctionCongruenceLemma._lam_1",
    via = "Lean.Meta.MetaM",
    boxed
)]
pub fn congr_grind_proof_lam_1(
    _m: &mut lean_types::monad::MetaM<'_>,
    none: Obj,
) -> Result<Obj, Exception> {
    Ok(none)
}
