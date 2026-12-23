//! Port of `Lean.Compiler.LCNF.ReduceJpArity` (`src/Lean/Compiler/LCNF/ReduceJpArity.lean`), on the flat arena
//! (compiler/lcnf/arena/): join points drop the parameters their bodies do not use, and their jumps the matching
//! arguments. The pass of that name runs it, and the simplifier after `simpJpCases?`.

use crate::compiler::lcnf::arena::{AltN, Arena, C, CasesN, CodeN, Kind, Span, Sync, V};
use crate::compiler::lcnf::basic::{UsedSink, code_fvars, type_fvars};
use crate::compiler::lcnf::code_form::{CodeForm as _, LeanCode, Node};
use lean_types::lean::compiler::lcnf::basic::{Code, Decl, DeclValue, DeclValueView};
use lean_types::lean::exception::Exception;
use lean_types::lean::expr::FVarId;
use lean_types::monad::CompilerM;
use lean_types::prelude::*;
use slean_base::hash::table::FxHashMap;
use slean_rt::containers::key::Key as _;

type Res<T> = Result<T, Exception>;

/// Which of a join point's parameters `collectUsed` meets.
struct ParamsUsed<'a> {
    params: Vec<&'a FVarId>,
    used: Vec<bool>,
}

impl UsedSink for ParamsUsed<'_> {
    fn add(&mut self, x: &FVarId) {
        if let Some(i) = self.params.iter().position(|p| p.key_eq(x)) {
            self.used[i] = true;
        }
    }
    fn clear(&mut self) {
        self.used.fill(false);
    }
}

impl Arena {
    /// `ReduceJpArity.reduce code`.
    pub fn reduce_jp_arity(&mut self, m: &mut CompilerM<'_>, code: C) -> Res<C> {
        self.reduce_jps(m, &mut FxHashMap::default(), code)
    }

    /// `reduce`; `masks` has the parameters that each join point keeps, where it has lost one.
    fn reduce_jps(
        &mut self,
        m: &mut CompilerM<'_>,
        masks: &mut FxHashMap<V, Vec<bool>>,
        c: C,
    ) -> Res<C> {
        let mut spine = Vec::new();
        let mut c = c;
        let tail = loop {
            match self.code(c).clone() {
                CodeN::Let(_, k) => {
                    spine.push(c);
                    c = k;
                }
                CodeN::Fun(v, k) | CodeN::Jp(v, k) => {
                    let Kind::Fun { mut params, body } = self.var(v).kind else {
                        unreachable!("a local function's variable")
                    };
                    let value = self.reduce_jps(m, masks, body)?;
                    if matches!(self.code(c), CodeN::Jp(..)) {
                        let keep = self.params_used(params, value);
                        let all = self.params_of(params).to_vec();
                        let (kept, lost): (Vec<_>, Vec<_>) =
                            all.into_iter().zip(&keep).partition(|(_, keep)| **keep);
                        if !lost.is_empty() {
                            for (p, _) in lost {
                                self.erase_var(p);
                            }
                            let kept: Vec<V> = kept.into_iter().map(|(p, _)| p).collect();
                            let ty = self.infer_param_type(m, &kept, value)?;
                            self.var_mut(v).ty = ty;
                            self.touch(v);
                            params = self.mk_plist(kept);
                            masks.insert(v, keep);
                        }
                    }
                    self.set_fun(v, params, value);
                    spine.push(c);
                    c = k;
                }
                CodeN::Cases(i) => {
                    let cases = self.cases[i as usize].clone();
                    let old = self.alts_of(cases.alts).to_vec();
                    let mut alts = Vec::with_capacity(old.len());
                    let mut same = true;
                    for alt in old {
                        let (AltN::Alt(_, _, k) | AltN::Default(k)) = alt;
                        let new = self.reduce_jps(m, masks, k)?;
                        same &= new == k;
                        alts.push(alt.with_code(new));
                    }
                    if same {
                        break c;
                    }
                    let alts = self.mk_alts(alts);
                    break self.mk_cases(CasesN { alts, ..cases });
                }
                CodeN::Return(_) | CodeN::Unreach(_) => break c,
                CodeN::Jmp(j, args) => {
                    let Some(keep) = masks.get(&j) else {
                        break c;
                    };
                    let args = self.args_of(args).iter().zip(keep);
                    let args: Vec<_> = args.filter(|(_, k)| **k).map(|(a, _)| a.clone()).collect();
                    let args = self.mk_args(args);
                    break self.mk_code(CodeN::Jmp(j, args));
                }
            }
        };
        Ok(self.rebuild(spine, tail))
    }

    /// Which of `params` the code `value` uses, or the type of one that is used and comes after it.
    fn params_used(&self, params: Span, value: C) -> Vec<bool> {
        let params = self.params_of(params);
        let mut used = ParamsUsed {
            params: params.iter().map(|&p| &self.var(p).fvar).collect(),
            used: vec![false; params.len()],
        };
        code_fvars(self, value, &mut used);
        let mut keep = vec![false; params.len()];
        for (i, &p) in params.iter().enumerate().rev() {
            if used.used[i] {
                keep[i] = true;
                type_fvars(&self.var(p).ty, &mut used);
            }
        }
        keep
    }
}

/// Whether there is a join point in `c`. Most declarations have none.
fn has_join_point(mut c: &Code) -> bool {
    loop {
        c = match LeanCode.node(c) {
            Node::Let { k, .. } | Node::Do(_, k) => k,
            Node::Fun { jp, body, .. } if jp || has_join_point(body) => return true,
            Node::Fun { k, .. } => k,
            Node::Cases { alts, .. } => {
                return LeanCode.alts(alts).any(|alt| has_join_point(alt.code()));
            }
            Node::Jmp(..) | Node::Return(_) | Node::Unreach(_) => return false,
        }
    }
}

/// `Lean.Compiler.LCNF.Decl.reduceJpArity`.
#[lean_obj::lean_export("Lean.Compiler.LCNF.Decl.reduceJpArity", boxed)]
pub fn decl_reduce_jp_arity(m: &mut CompilerM<'_>, decl: Decl) -> Res<Decl> {
    let DeclValueView::Code { code } = decl.value().view() else {
        return Ok(decl);
    };
    if !has_join_point(code) {
        return Ok(decl);
    }
    let mut a = Arena::default();
    a.decode_params(decl.to_signature().params(), Sync::Synced, false);
    let c = a
        .decode_code(m, code, Sync::Synced, false)
        .expect("reduceJpArity: pure code");
    let c = a.reduce_jp_arity(m, c)?;
    a.sync_lctx(m);
    let code = a.encode_code(c);
    Ok(decl.with_value(DeclValue::code(code)))
}

/// `ReduceJpArity.lean`'s pass at Lean's ABI (spec 002 FR3).
pub mod entries {
    use super::*;
    use lean_obj::Value as _;
    use lean_types::lean::compiler::lcnf::pass_manager::Pass;

    mod paps {
        lean_obj::import! {
            /// `Decl.reduceJpArity` as a closure over its exported entry.
            pub pap fn decl_reduce_jp_arity() -> lean_obj::closure::Closure =
                "l_Lean_Compiler_LCNF_Decl_reduceJpArity___boxed" / 6;
            /// `reduceJpArity`'s `fun h => .mkPerDeclaration …` (exported below).
            pub pap fn reduce_lam(phase: lean_obj::Obj) -> lean_obj::closure::Closure =
                "l_Lean_Compiler_LCNF_reduceJpArity___lam__0___boxed" / 2;
        }
    }

    /// `reduceJpArity phase`: `phase.withPurityCheck .pure fun h =>
    /// .mkPerDeclaration `reduceJpArity phase (h ▸ Decl.reduceJpArity)`.
    #[lean_obj::lean_export("Lean.Compiler.LCNF.reduceJpArity", boxed, repr(x0 = u8))]
    pub fn reduce_jp_arity(phase: lean_types::lean::compiler::lcnf::compiler_m::Phase) -> Pass {
        let k = paps::reduce_lam(lean_obj::Obj::boxed(phase as usize));
        ::lean_obj::retype(
            crate::compiler::lcnf::pass_manager::pass_entries::with_purity_check(
                ::lean_obj::retype_ref(
                    crate::lean_globals::lean::compiler::lcnf::pass_manager::INST_INHABITED_PASS
                        .get(),
                ),
                lean_types::lean::compiler::lcnf::compiler_m::Phase::from_repr(phase as u8),
                lean_types::lean::compiler::lcnf::basic::Purity::Pure,
                k.into_obj(),
            ),
        )
    }

    /// `reduceJpArity._lam_0 phase _`.
    #[lean_obj::lean_export("Lean.Compiler.LCNF.reduceJpArity._lam_0", erased = [1], boxed)]
    pub fn reduce_lam_0(phase: u8) -> lean_obj::Obj {
        let name = crate::compiler::closed!(
            lean_types::init::prelude::Name,
            lean_types::init::prelude::Name::str(
                lean_types::init::prelude::Name::anonymous(),
                lean_obj::LString::new("reduceJpArity")
            )
        );
        crate::compiler::lcnf::pass_manager::pass_entries::mk_per_declaration(
            name,
            lean_types::lean::compiler::lcnf::compiler_m::Phase::from_repr(phase),
            crate::compiler::closed!(lean_obj::Obj, paps::decl_reduce_jp_arity().into_obj()),
            lean_obj::Nat::small(0),
        )
        .into_obj()
    }
}
