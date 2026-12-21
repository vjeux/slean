//! Port of `Lean.Compiler.LCNF.PropagateBorrow` (`src/Lean/Compiler/LCNF/PropagateBorrow.lean`):
//! the ownedness of variables (borrowed or owned values flowing into join point parameters), and
//! the parameters' borrow flags updated from it. The fixpoint's working state is Rust data (spec
//! 019 FR3); its result is the Lean map `applyOwnedness` reads.

use crate::compiler::lcnf::basic::FKey;
use crate::compiler::lcnf::impure::lcnf_m::{
    code_update_alts, code_update_cont, code_update_jp, find_fun_decl, fun_decl_update,
    map_alts_code, param_update_borrow,
};
use crate::compiler::to_ir_type::name1;
use lean_obj::{LArray, Obj};
use lean_types::init::prelude::{Name, NameView};
use lean_types::lean::compiler::lcnf::basic::{
    Arg, ArgView, Code, CodeView, Decl, DeclApi, DeclValue, DeclValueView, FunDeclApi, LetValue,
    LetValueView, Param, ParamApi, Purity, SignatureApi,
};
use lean_types::lean::compiler::lcnf::propagate_borrow::Ownedness;
use lean_types::lean::exception::Exception;
use lean_types::lean::expr::FVarId;
use lean_types::lean_std::data::hash_map::basic::HashMap as LHashMap;
use lean_types::monad::CompilerM;
use lean_types::prelude::*;
use lean_types::{Boxed, BoxedApi};
use rustc_hash::FxHashMap;
use slean_rt::containers::hash_map::HashMapExt;

type Res<T> = Result<T, Exception>;

/// `Lean.Compiler.LCNF.Ownedness.join`.
pub fn ownedness_join(a: Ownedness, b: Ownedness) -> Ownedness {
    match (a, b) {
        (Ownedness::Bot, v) => v,
        (Ownedness::Borrow, Ownedness::Borrow) => Ownedness::Borrow,
        (Ownedness::Own, Ownedness::Own) => Ownedness::Own,
        _ => Ownedness::Top,
    }
}

/// `analyzePropagatedBorrows`' `State`.
struct State {
    values: FxHashMap<FKey, Ownedness>,
    /// Insertion order, for the Lean map built at the end.
    order: Vec<FVarId>,
    modified: bool,
}

impl State {
    fn get(&self, f: &FVarId) -> Ownedness {
        self.values
            .get(&FKey(f.clone()))
            .copied()
            .unwrap_or(Ownedness::Bot)
    }
    fn insert(&mut self, f: &FVarId, v: Ownedness) {
        if self.values.insert(FKey(f.clone()), v).is_none() {
            self.order.push(f.clone());
        }
    }
    /// `join`.
    fn join(&mut self, f: &FVarId, v: Ownedness) {
        let old = self.get(f);
        let new = ownedness_join(old, v);
        if old != new {
            self.insert(f, new);
            self.modified = true;
        }
    }
}

/// `n == ``Array.foo` (two components).
fn is_array_fn(n: &Name, f: &str) -> bool {
    match n.view() {
        NameView::Str { pre, str } => str.as_str() == f && name1(pre) == Some("Array"),
        _ => false,
    }
}

fn arg_fvar(args: &LArray<Arg>, i: usize) -> Option<FVarId> {
    let a = match args.get(i) {
        Some(a) => a.clone(),
        None => crate::compiler_ir::array_get_bang_out_of_bounds(Arg::erased()),
    };
    match a.view() {
        ArgView::Fvar { fvar_id } => Some(fvar_id.clone()),
        _ => None,
    }
}

/// `analyzePropagatedBorrows.collectLetValue`.
fn collect_let_value(s: &mut State, z: &FVarId, v: &LetValue) {
    match v.view() {
        LetValueView::Oproj { var, .. } => {
            let pv = s.get(var);
            s.join(z, pv);
        }
        LetValueView::Fap { r#fn, args }
            if is_array_fn(r#fn, "getInternal") || is_array_fn(r#fn, "uget") =>
        {
            if let Some(p) = arg_fvar(args, 1) {
                let pv = s.get(&p);
                s.join(z, pv);
            }
        }
        LetValueView::Fap { r#fn, args } if is_array_fn(r#fn, "get!Internal") => {
            if let Some(p) = arg_fvar(args, 1) {
                let pv = s.get(&p);
                s.join(z, pv);
            }
            if let Some(p) = arg_fvar(args, 2) {
                let pv = s.get(&p);
                s.join(z, pv);
            }
        }
        LetValueView::Fap { args, .. } => {
            let v = if args.is_empty() {
                Ownedness::Borrow
            } else {
                Ownedness::Own
            };
            s.join(z, v);
        }
        LetValueView::Ctor { i, .. } => {
            let iv = i.view();
            let scalar = iv.size.is_zero() && iv.usize.is_zero() && iv.ssize.is_zero();
            s.join(
                z,
                if scalar {
                    Ownedness::Borrow
                } else {
                    Ownedness::Own
                },
            );
        }
        _ => s.join(z, Ownedness::Own),
    }
}

/// `analyzePropagatedBorrows.collectCode`.
fn collect_code(m: &mut CompilerM<'_>, s: &mut State, code: &Code) {
    let mut code = code;
    loop {
        match code.view() {
            CodeView::Jp { decl, k } => {
                for p in decl.params().iter() {
                    if !s.values.contains_key(&FKey(p.fvar_id().clone())) {
                        s.insert(
                            p.fvar_id(),
                            if p.borrow() {
                                Ownedness::Borrow
                            } else {
                                Ownedness::Bot
                            },
                        );
                    }
                }
                collect_code(m, s, k);
                code = decl.value();
            }
            CodeView::Let { decl, k } => {
                collect_let_value(s, decl.fvar_id(), decl.value());
                code = k;
            }
            CodeView::Jmp { fvar_id, args } => {
                if let Some(jp) = find_fun_decl(m, Purity::Impure, fvar_id) {
                    for (a, p) in args.iter().zip(jp.params().iter()) {
                        if let ArgView::Fvar { fvar_id: a } = a.view() {
                            let av = s.get(a);
                            s.join(p.fvar_id(), av);
                        }
                    }
                }
                return;
            }
            CodeView::Cases { cases } => {
                for alt in cases.view().alts.iter() {
                    collect_code(
                        m,
                        s,
                        crate::compiler::lcnf::impure::emit_util::alt_code(alt),
                    );
                }
                return;
            }
            CodeView::Uset { k, .. } | CodeView::Sset { k, .. } => code = k,
            _ => return,
        }
    }
}

/// `Lean.Compiler.LCNF.Decl.analyzePropagatedBorrows`: the ownedness of the variables of
/// `decl`, a fixpoint.
pub fn decl_analyze_propagated_borrows(
    m: &mut CompilerM<'_>,
    decl: &Decl,
) -> Res<LHashMap<FVarId, Boxed<Ownedness>>> {
    let mut s = State {
        values: FxHashMap::default(),
        order: Vec::new(),
        modified: false,
    };
    if let DeclValueView::Code { code } = decl.value().view() {
        for p in decl.to_signature().params().iter() {
            s.insert(
                p.fvar_id(),
                if p.borrow() {
                    Ownedness::Borrow
                } else {
                    Ownedness::Top
                },
            );
        }
        loop {
            s.modified = false;
            collect_code(m, &mut s, code);
            if !s.modified {
                break;
            }
        }
    }
    let mut out: LHashMap<FVarId, Boxed<Ownedness>> = HashMapExt::empty();
    for f in &s.order {
        out = out.insert(f.clone(), Boxed::new(s.values[&FKey(f.clone())]));
    }
    Ok(out)
}

/// `Lean.Compiler.LCNF.Decl.analyzePropagatedBorrows` (owned declaration).
#[lean_obj::lean_export("Lean.Compiler.LCNF.Decl.analyzePropagatedBorrows", boxed)]
pub fn decl_analyze_propagated_borrows_entry(
    m: &mut CompilerM<'_>,
    decl: Decl,
) -> Res<LHashMap<FVarId, Boxed<Ownedness>>> {
    decl_analyze_propagated_borrows(m, &decl)
}

/// `Lean.Compiler.LCNF.Ownedness.toBorrow`.
pub fn ownedness_to_borrow(o: Ownedness) -> Option<bool> {
    match o {
        Ownedness::Bot => None,
        Ownedness::Borrow => Some(true),
        _ => Some(false),
    }
}

/// `applyOwnedness.updateParams`.
fn update_params(
    m: &mut CompilerM<'_>,
    values: &LHashMap<FVarId, Boxed<Ownedness>>,
    ps: &LArray<Param>,
) -> LArray<Param> {
    let mut out = Vec::with_capacity(ps.len());
    for p in ps.iter() {
        let o = match values.get(p.fvar_id()) {
            Some(o) => o.get(),
            None => crate::compiler_ir::hash_map_get_bang_missing(Ownedness::Bot),
        };
        out.push(match ownedness_to_borrow(o) {
            None => p.clone(),
            Some(b) => param_update_borrow(m, p, b),
        });
    }
    LArray::from_vec(out)
}

/// `applyOwnedness.goCode`.
fn go_code(
    m: &mut CompilerM<'_>,
    values: &LHashMap<FVarId, Boxed<Ownedness>>,
    code: &Code,
) -> Res<Code> {
    match code.view() {
        CodeView::Jp { decl, k } => {
            let ps = update_params(m, values, decl.params());
            let v = go_code(m, values, decl.value())?;
            let decl = fun_decl_update(m, decl, decl.r#type().clone(), ps, v);
            let k = go_code(m, values, k)?;
            Ok(code_update_jp(code, decl, k))
        }
        CodeView::Cases { cases } => {
            let alts = map_alts_code(m, cases.view().alts, |m, c| go_code(m, values, c))?;
            Ok(code_update_alts(code, alts))
        }
        CodeView::Let { k, .. } | CodeView::Uset { k, .. } | CodeView::Sset { k, .. } => {
            let k = go_code(m, values, k)?;
            Ok(code_update_cont(code, k))
        }
        _ => Ok(code.clone()),
    }
}

/// `Lean.Compiler.LCNF.Decl.applyOwnedness`: the borrow flags of `decl`'s parameters and join
/// point parameters from `values`.
#[lean_obj::lean_export("Lean.Compiler.LCNF.Decl.applyOwnedness", boxed)]
pub fn decl_apply_ownedness(
    m: &mut CompilerM<'_>,
    decl: Decl,
    values: LHashMap<FVarId, Boxed<Ownedness>>,
) -> Res<Decl> {
    let values = &values;
    match decl.value().view() {
        DeclValueView::Code { code } => {
            let sig = decl.to_signature().clone();
            let params = update_params(m, values, sig.params());
            let code = go_code(m, values, code)?;
            Ok(decl
                .clone()
                .with_to_signature(sig.with_params(params))
                .with_value(DeclValue::code(code)))
        }
        _ => Ok(decl),
    }
}

#[allow(dead_code)]
fn _unused(_: Obj) {}
