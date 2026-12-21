//! Port of `Lean.Compiler.LCNF.Simp` (`src/Lean/Compiler/LCNF/Simp.lean`) and of its modules
//! `Simp/{Config, SimpM, Used, FunDeclInfo, DiscrM, Basic, InlineCandidate, InlineProj,
//! SimpValue, DefaultAlt, Main}.lean`: the LCNF simplifier. `Decl.simp` and the `SimpM` entries
//! run on the flat arena (compiler/lcnf/arena/: spec 023 FR86); this module keeps the entries Lean
//! code calls, the helpers they share, and `DiscrM`'s maps on object code (JpCases').

use crate::compiler::lcnf::basic::{FKey, alt_code};
use crate::compiler::lcnf::compiler_m::{CompilerTrace, throw_error};
// This crate's own ports, called in place.
use crate::compiler::lcnf::compiler_m_ports::entries as compiler_m;
use crate::compiler::lcnf::types::entries as types;
use crate::core::rt::core_m::CoreOps;
use lean_obj::{LArray, LString, Nat};
use lean_types::List;
use lean_types::init::prelude::Name;
use lean_types::lean::compiler::inline_attrs::InlineAttributeKind;
use lean_types::lean::compiler::lcnf::basic::{
    Arg, Cases, Code, CodeView, Decl, FunDecl, LetDecl, LetValue, LetValueView, Param, Purity,
};
use lean_types::lean::declaration::{ConstantInfoView, ConstructorVal};
use lean_types::lean::exception::Exception;
use lean_types::lean::expr::{Expr, ExprView, FVarId};
use lean_types::lean::message::MessageData;
use lean_types::monad::CompilerM;
use lean_types::prelude::*;
use rustc_hash::FxHashMap;
use slean_rt::containers::key::Key;

pub mod default_alt;
pub mod discr_m;
pub mod fun_decl_info;
pub mod inline_candidate;
pub mod inline_proj;
pub(crate) mod jp_cases;
pub(crate) mod lean_api;
mod main;
pub mod simp_m;
pub mod simp_value;
pub mod used;
pub use main::{decl_simp, decl_simp_go};

type Res<T> = Result<T, Exception>;

const PURE: u8 = Purity::Pure as u8;

/// `Simp.CtorInfo`: a constructor application, or a natural number literal (morally one).
#[derive(Clone)]
enum CtorInfo {
    Ctor {
        val: ConstructorVal,
        args: LArray<Arg>,
    },
    NatVal(Nat),
}

fn nat_name(s: &str) -> Name {
    Name::str(
        Name::str(Name::anonymous(), LString::new("Nat")),
        LString::new(s),
    )
}

impl CtorInfo {
    /// Lean's `CtorInfo` (the exported entries' argument).
    fn from_lean(c: &lean_types::lean::compiler::lcnf::simp::discr_m::CtorInfo) -> CtorInfo {
        use lean_types::lean::compiler::lcnf::simp::discr_m::CtorInfoView;
        match c.view() {
            CtorInfoView::Ctor { val, args } => CtorInfo::Ctor {
                val: val.clone(),
                args: args.clone(),
            },
            CtorInfoView::NatVal { n } => CtorInfo::NatVal(n.clone()),
            _ => unreachable!(),
        }
    }

    /// `CtorInfo.getName`.
    fn name(&self) -> Name {
        match self {
            CtorInfo::Ctor { val, .. } => val.to_constant_val().name().clone(),
            CtorInfo::NatVal(n) if n.to_u64() == Some(0) => nat_name("zero"),
            CtorInfo::NatVal(_) => nat_name("succ"),
        }
    }

    /// `CtorInfo.getNumParams`.
    fn num_params(&self) -> Nat {
        match self {
            CtorInfo::Ctor { val, .. } => val.num_params().clone(),
            CtorInfo::NatVal(_) => Nat::small(0),
        }
    }

    /// `CtorInfo.getNumFields`.
    fn num_fields(&self) -> Nat {
        match self {
            CtorInfo::Ctor { val, .. } => val.num_fields().clone(),
            CtorInfo::NatVal(n) if n.to_u64() == Some(0) => Nat::small(0),
            CtorInfo::NatVal(_) => Nat::small(1),
        }
    }
}

/// A `Name` keyed by Lean's equality.
#[derive(Clone)]
pub(crate) struct NameKey(pub(crate) Name);

impl PartialEq for NameKey {
    fn eq(&self, o: &Self) -> bool {
        self.0.key_eq(&o.0)
    }
}

impl Eq for NameKey {}

impl std::hash::Hash for NameKey {
    fn hash<H: std::hash::Hasher>(&self, h: &mut H) {
        self.0.key_hash().hash(h)
    }
}

/// An `Expr` keyed by Lean's structural equality and cached hash (`PersistentExprMap`).
#[derive(Clone)]
struct ExprKey(Expr);

impl PartialEq for ExprKey {
    fn eq(&self, o: &Self) -> bool {
        self.0.key_eq(&o.0)
    }
}

impl Eq for ExprKey {}

impl std::hash::Hash for ExprKey {
    fn hash<H: std::hash::Hasher>(&self, h: &mut H) {
        self.0.key_hash().hash(h)
    }
}

/// The trace class (or any name) of `parts`.
pub(crate) fn trace_class(parts: &[&str]) -> Name {
    cls(parts)
}

pub(crate) fn cls(parts: &[&str]) -> Name {
    crate::data::names::name(parts)
}

pub(crate) fn tracing(m: &CompilerM<'_>, c: &Name) -> bool {
    crate::core::rt::trace::is_tracing_enabled_for(m.inner(), c)
}

pub(crate) fn add_trace(m: &mut CompilerM<'_>, c: &Name, msg: MessageData) -> Res<()> {
    crate::core::rt::trace::add_trace(&mut CompilerTrace(m), c, msg)
}

/// `Decl.inlineAttr?` matches `some k`.
pub(crate) fn has_inline_attr(decl: &Decl, k: InlineAttributeKind) -> bool {
    decl.inline_attr_q()
        .get()
        .is_some_and(|b| b.get() as u8 == k as u8)
}

// The local context's lookups are read in place (compiler_m_ports.rs), not through Lean's ABI
// (`findLetDecl?` & co. as exported entries): no Option boxed per lookup.
pub(crate) fn find_let_decl(m: &mut CompilerM<'_>, f: &FVarId) -> Res<Option<LetDecl>> {
    Ok(crate::compiler::lcnf::compiler_m_ports::find_let_decl(
        m,
        Purity::Pure,
        f,
    ))
}

/// `Simp.findFunDecl'?`: `findFunDecl?`, following aliases `let _x.i := _x.j`.
pub(crate) fn find_fun_decl_follow(m: &mut CompilerM<'_>, f: &FVarId) -> Res<Option<FunDecl>> {
    find_fun_decl_follow_pu(m, PURE, f)
}

/// `findFunDecl'? fvarId` (Simp/Basic.lean): `findFunDecl?`, following `let _x.i := _x.j` aliases.
fn find_fun_decl_follow_pu(m: &mut CompilerM<'_>, pu: u8, f: &FVarId) -> Res<Option<FunDecl>> {
    let pu = if pu == PURE {
        Purity::Pure
    } else {
        Purity::Impure
    };
    Ok(crate::compiler::lcnf::lctx_store::follow_fun_decl(m, pu, f))
}

/// `env.find? n` as a constructor.
pub(crate) fn find_ctor_val(m: &CompilerM<'_>, n: &Name) -> Option<ConstructorVal> {
    let env = m.inner().env();
    let c = crate::env::environment::find_q(env, n.clone(), false);
    match c.get()?.view() {
        ConstantInfoView::CtorInfo { val } => Some(val.clone()),
        _ => None,
    }
}

pub(crate) fn nat(n: &Nat) -> usize {
    n.to_u64().map_or(usize::MAX, |x| x as usize)
}

/// `getConfig`'s field, from CompilerM's context.
pub(crate) fn config_options(
    m: &CompilerM<'_>,
) -> lean_types::lean::compiler::lcnf::config_options::ConfigOptions {
    m.ctx().config().clone()
}

/// `DiscrM`'s context (`Simp/DiscrM.lean`): what each discriminant is known to be in the current
/// alternative, and the discriminant each such constructor application stands for. Both maps are
/// scoped as `withReader` scopes them.
#[derive(Default)]
struct Discr {
    discr_ctor_map: FxHashMap<FKey, CtorInfo>,
    ctor_discr_map: FxHashMap<ExprKey, FVarId>,
    /// How many of `ctor_discr_map`'s keys apply each constructor: an application of one none
    /// does is no key, found without building it as an `Expr` (`simpCtorDiscr?`).
    ctor_heads: FxHashMap<NameKey, u32>,
}

/// The entries `Discr::enter` replaced, for `Discr::exit`.
struct DiscrSaved {
    dkey: FKey,
    saved_info: Option<CtorInfo>,
    /// The constructor application's key, with its constructor.
    ekey: Option<(ExprKey, Name)>,
    saved_discr: Option<FVarId>,
}

impl Discr {
    /// `findCtor?`.
    fn find_ctor(&self, m: &mut CompilerM<'_>, f: &FVarId) -> Res<Option<CtorInfo>> {
        if let Some(info) = self.discr_ctor_map.get(&FKey(f.clone())) {
            return Ok(Some(info.clone()));
        }

        if let Some(decl) = find_let_decl(m, f)? {
            match decl.value().view() {
                LetValueView::Lit { value } => match value.view() {
                    lean_types::lean::compiler::lcnf::basic::LitValueView::Nat { val } => {
                        return Ok(Some(CtorInfo::NatVal(val.clone())));
                    }
                    _ => {}
                },
                LetValueView::Const {
                    decl_name, args, ..
                } => {
                    return Ok(find_ctor_val(m, decl_name).map(|val| CtorInfo::Ctor {
                        val,
                        args: args.clone(),
                    }));
                }
                _ => {}
            }
        }

        Ok(None)
    }

    /// `withDiscrCtor`'s `updateCtx`: the maps knowing `discr = ctorName fields`, until `exit`.
    fn enter(
        &mut self,
        m: &mut CompilerM<'_>,
        discr: &FVarId,
        ctor_name: &Name,
        fields: &LArray<Param>,
    ) -> Res<DiscrSaved> {
        // `getConstInfoCtor`: `isCtor?` or "is not a constructor".
        let Some(ctor_val) = find_ctor_val(m, ctor_name) else {
            let msg = crate::m!(
                "`",
                crate::data::vocab::message_format::of_const_name_port(ctor_name.clone(), false),
                "` is not a constructor"
            );
            return throw_error(m, msg);
        };
        let field_args: Vec<Arg> = fields
            .iter()
            .map(|p| Arg::fvar(p.fvar_id().clone()))
            .collect();
        let discr_type = compiler_m::get_type(m, discr.clone())?;
        let ind_info = get_ind_info(m.inner_mut(), &discr_type, ctor_val.induct())?;
        let dkey = FKey(discr.clone());
        Ok(match ind_info {
            Some((us, params)) => {
                let ctor_args: LArray<Arg> = params.into_iter().chain(field_args).collect();
                let ctor = LetValue::r#const(
                    ctor_val.to_constant_val().name().clone(),
                    us,
                    ctor_args.clone(),
                );
                let info = CtorInfo::Ctor {
                    val: ctor_val.clone(),
                    args: ctor_args,
                };
                let saved_info = self.discr_ctor_map.insert(dkey.clone(), info);
                let ekey = ExprKey(
                    crate::compiler::lcnf::basic_ports::entries::let_value_to_expr(
                        Purity::Pure,
                        ctor,
                    ),
                );
                let saved_discr = self.ctor_discr_map.insert(ekey.clone(), discr.clone());
                let head = ctor_val.to_constant_val().name().clone();
                if saved_discr.is_none() {
                    *self.ctor_heads.entry(NameKey(head.clone())).or_insert(0) += 1;
                }
                DiscrSaved {
                    dkey,
                    saved_info,
                    ekey: Some((ekey, head)),
                    saved_discr,
                }
            }
            None => {
                let args: LArray<Arg> =
                    std::iter::repeat_n(Arg::erased(), nat(ctor_val.num_params()))
                        .chain(field_args)
                        .collect();
                let info = CtorInfo::Ctor {
                    val: ctor_val.clone(),
                    args,
                };
                let saved_info = self.discr_ctor_map.insert(dkey.clone(), info);
                DiscrSaved {
                    dkey,
                    saved_info,
                    ekey: None,
                    saved_discr: None,
                }
            }
        })
    }

    /// The maps as they were before the matching `enter`.
    fn exit(&mut self, s: DiscrSaved) {
        match s.saved_info {
            Some(v) => self.discr_ctor_map.insert(s.dkey, v),
            None => self.discr_ctor_map.remove(&s.dkey),
        };
        if let Some((ekey, head)) = s.ekey {
            match s.saved_discr {
                Some(v) => {
                    self.ctor_discr_map.insert(ekey, v);
                }
                None => {
                    self.ctor_discr_map.remove(&ekey);
                    self.uncount_head(head);
                }
            }
        }
    }

    /// A key applying `head` left `ctor_discr_map`.
    fn uncount_head(&mut self, head: Name) {
        let k = NameKey(head);
        if let Some(n) = self.ctor_heads.get_mut(&k) {
            *n -= 1;
            if *n == 0 {
                self.ctor_heads.remove(&k);
            }
        }
    }
}

/// `getIndInfo?`: the universe levels and parameters of `type`, an application of `ind`.
pub(crate) fn get_ind_info(
    m: &mut lean_types::monad::CoreM<'_>,
    ty: &Expr,
    ind: &Name,
) -> Res<Option<(List<lean_types::lean::level::Level>, Vec<Arg>)>> {
    let ty = crate::data::vocab::expr2::head_beta(ty.clone());
    let f = crate::data::vocab::expr::get_app_fn(&ty);
    let ExprView::Const { decl_name, us } = f.view() else {
        return Ok(None);
    };
    if !decl_name.key_eq(ind) {
        return Ok(None);
    }
    let info = crate::core::rt::monad_env::get_const_info(m, decl_name.clone())?;
    let ConstantInfoView::InductInfo { val } = info.view() else {
        return Ok(None);
    };
    let num_params = nat(val.num_params());
    let args = crate::data::vocab::expr::get_app_args(ty.clone());
    if args.len() < num_params {
        return Ok(None);
    }
    let params = args
        .iter()
        .take(num_params)
        .map(|e| match e.view() {
            ExprView::Fvar { fvar_id } => Arg::fvar(fvar_id.clone()),
            _ if types::is_erased(e) => Arg::erased(),
            _ => Arg::r#type(e.clone()),
        })
        .collect();
    Ok(Some((us.clone(), params)))
}

/// Entries for the generated exports of Simp/Basic.lean, Simp/DiscrM.lean and
/// Simp/InlineCandidate.lean's plain functions (`ports.txt`, tactic-do's section).
pub mod tdo_entries {
    use super::*;
    use lean_types::lean::compiler::lcnf::basic::Purity;
    use lean_types::lean::compiler::lcnf::simp::discr_m::CtorInfo as LeanCtorInfo;

    #[lean_obj::lean_export("Lean.Compiler.LCNF.Simp.findFunDecl'?", boxed, red_arg(x0, x1, x3 borrowed, void), red_arg_boxed, repr(x0 = u8))]
    pub fn find_fun_decl_follow(
        m: &mut CompilerM<'_>,
        pu: Purity,
        f: FVarId,
    ) -> Res<lean_types::Option<FunDecl>> {
        Ok(lean_types::Option::from_option(
            super::find_fun_decl_follow_pu(m, pu as u8, &f)?,
        ))
    }

    #[lean_obj::lean_export("Lean.Compiler.LCNF.Simp.CtorInfo.getName", boxed)]
    pub fn ctor_info_get_name(c: &LeanCtorInfo) -> Name {
        CtorInfo::from_lean(c).name()
    }

    #[lean_obj::lean_export("Lean.Compiler.LCNF.Simp.CtorInfo.getNumParams", boxed)]
    pub fn ctor_info_get_num_params(c: &LeanCtorInfo) -> Nat {
        CtorInfo::from_lean(c).num_params()
    }

    #[lean_obj::lean_export("Lean.Compiler.LCNF.Simp.CtorInfo.getNumFields", boxed)]
    pub fn ctor_info_get_num_fields(c: &LeanCtorInfo) -> Nat {
        CtorInfo::from_lean(c).num_fields()
    }

    #[lean_obj::lean_export("Lean.Compiler.LCNF.Simp.getIndInfo?", boxed)]
    pub fn get_ind_info_q(
        m: &mut lean_types::monad::CoreM<'_>,
        ty: Expr,
        ind: &Name,
    ) -> Res<lean_types::Option<lean_types::Prod<List<lean_types::lean::level::Level>, LArray<Arg>>>>
    {
        Ok(lean_types::Option::from_option(
            super::get_ind_info(m, &ty, ind)?
                .map(|(us, args)| lean_types::Prod::new(us, LArray::from_vec(args))),
        ))
    }

    #[lean_obj::lean_export("Lean.Compiler.LCNF.Simp.InlineCandidateInfo.arity", boxed)]
    pub fn inline_candidate_info_arity(
        info: &lean_types::lean::compiler::lcnf::simp::inline_candidate::InlineCandidateInfo,
    ) -> Nat {
        use lean_types::lean::compiler::lcnf::simp::inline_candidate::InlineCandidateInfoApi;
        Nat::from_u64(info.params().len() as u64)
    }
}
