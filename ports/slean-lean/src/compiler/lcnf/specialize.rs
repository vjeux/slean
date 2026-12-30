//! Port of `Lean.Compiler.LCNF.Specialize` (`src/Lean/Compiler/LCNF/Specialize.lean`): code
//! specialization. `SpecializeM`'s context (scope, ground and under-applied variables, only
//! queried) is Rust sets restored per scope; its state is Rust except `localSpecParamInfo`, a
//! Lean `Std.HashMap` because the final extension writes and the traces iterate it. `mkKey`
//! (`ToExpr` and `Meta.transform`) and `saveSpecEntries` are Lean's own; the cache is Lean's
//! `specCacheExt`. Traces use Lean's own `ToMessageData` instances.

use crate::compiler::lcnf::basic::{
    FKey, alt_update_code, code_update_alts, code_update_fun, code_update_let, map_mono_m,
};
use crate::compiler::lcnf::closure::{self, params_array};
use crate::compiler::lcnf::compiler_m::{CompilerTrace, beside_leans, find_param};
use crate::compiler::lcnf::copies::{self, Kept};
use crate::compiler::lcnf::fvar_util::{arg_for_fvar, code_for_fvar, let_value_for_fvar};
use crate::compiler::lcnf::internalize::Internalize;
use crate::core::rt::core_m::CoreOps;
use crate::data::names::name_fresh as cls;
use crate::elab_decl::util::run_meta_default as run_meta;
use crate::meta_match::util::ExprKey;
use lean_obj::closure::Closure;
use lean_obj::{LArray, LString, Nat, Value};
use lean_types::List;
use lean_types::init::prelude::Name;
use lean_types::lean::compiler::lcnf::basic::{
    AltView, Arg, ArgView, Code, CodeDecl, CodeView, Decl, DeclValue, DeclValueView, FunDecl,
    LetDecl, LetValue, LetValueView, Param, Purity, Signature,
};
use lean_types::lean::compiler::lcnf::l_ctx::LCtxApi;
use lean_types::lean::compiler::lcnf::simp::config::{Config, ConfigApi};
use lean_types::lean::compiler::lcnf::spec_info::{
    SpecEntry, SpecEntryApi, SpecParamInfo, SpecParamInfoApi, SpecParamInfoView,
};
use lean_types::lean::environment::WriteLogApi as _;
use lean_types::lean::exception::Exception;
use lean_types::lean::expr::{ExprView, FVarId};
use lean_types::lean::level::Level;
use lean_types::lean::message::MessageData;
use lean_types::lean_std::data::hash_map::basic::HashMap;
use lean_types::monad::CompilerM;
use lean_types::prelude::*;
use slean_base::hash::table::{FxHashMap, FxHashSet};
use slean_rt::containers::hash_map::HashMapExt;
use std::cell::RefCell;
use std::rc::Rc;

type Res<T> = Result<T, Exception>;

const PURE: u8 = Purity::Pure as u8;

fn tracing(m: &CompilerM<'_>, c: &Name) -> bool {
    crate::core::rt::trace::is_tracing_enabled_for(m.inner(), c)
}

fn add_trace(m: &mut CompilerM<'_>, c: &Name, msg: MessageData) -> Res<()> {
    crate::core::rt::trace::add_trace(&mut CompilerTrace(m), c, msg)
}

/// `toMessageData x` through one of Lean's instances.
fn inst_msg<T: Value>(inst: &lean_types::lean::message::ToMessageData<T>, x: &T) -> MessageData {
    use lean_types::lean::message::ToMessageDataApi;
    let f = Closure::from_obj(inst.to_message_data().clone());
    MessageData::from_obj(f.into_apply(vec![x.as_obj().clone()]))
}

/// `toMessageData (paramsInfo : Array SpecParamInfo)` (`toMessageData as.toList`).
fn params_info_msg(infos: &LArray<SpecParamInfo>) -> MessageData {
    let inst =
        crate::lean_globals::lean::compiler::lcnf::spec_info::INST_TO_MESSAGE_DATA_SPEC_PARAM_INFO
            .get();
    let msgs: Vec<MessageData> = infos.iter().map(|i| inst_msg(inst, i)).collect();
    let list = msgs
        .into_iter()
        .rev()
        .fold(List::nil(), |t, h| List::cons(h, t));
    crate::core::rt::message::of_list(list)
}

/// `SpecParamInfo.causesSpecialization`.
fn causes_spec(i: &SpecParamInfo) -> bool {
    matches!(
        i.view(),
        SpecParamInfoView::FixedInst { weak: false }
            | SpecParamInfoView::FixedHO
            | SpecParamInfoView::User
    )
}

/// `SpecializeM`'s context and state.
struct Spec {
    scope: FxHashSet<FKey>,
    ground: FxHashSet<FKey>,
    under_applied: FxHashSet<FKey>,
    decl_name: Name,
    processed_decls: Vec<Decl>,
    working_decls: Vec<Decl>,
    local_spec_param_info: HashMap<Name, LArray<SpecParamInfo>>,
    parent_masks: FxHashMap<Name, LArray<lean_types::Boxed<bool>>>,
    changed: bool,
    /// Whether it takes no other module's copies ([`Spec::own_copies`]).
    own_only: bool,
    /// What [`places_of`] says of the other modules' copies that were asked about.
    places: RefCell<FxHashMap<Name, Option<Rc<PlacesOf>>>>,
}

/// `compiler.maxRecSpecialize`, if nobody sets it.
const DEFAULT_ROUNDS: usize = 64;

/// How often each place is there.
type PlacesOf = FxHashMap<ExprKey, usize>;

/// Additions to the context sets, undone when the scope ends.
#[derive(Default)]
struct Undo(Vec<(u8, FKey)>);

impl Spec {
    fn undo(&mut self, u: Undo) {
        for (set, k) in u.0.into_iter().rev() {
            match set {
                0 => self.scope.remove(&k),
                1 => self.ground.remove(&k),
                _ => self.under_applied.remove(&k),
            };
        }
    }

    fn add(&mut self, set: u8, f: &FVarId, u: &mut Undo) {
        let key = FKey(f.clone());
        let inserted = match set {
            0 => self.scope.insert(key.clone()),
            1 => self.ground.insert(key.clone()),
            _ => self.under_applied.insert(key.clone()),
        };
        if inserted {
            u.0.push((set, key));
        }
    }

    fn is_ground_arg(&self, a: &Arg) -> bool {
        arg_for_fvar::<()>(a, &mut |f| {
            if self.ground.contains(&FKey(f.clone())) {
                Ok(())
            } else {
                Err(())
            }
        })
        .is_ok()
    }

    fn is_ground_let_value(&self, v: &LetValue) -> bool {
        let_value_for_fvar::<()>(v, &mut |f| {
            if self.ground.contains(&FKey(f.clone())) {
                Ok(())
            } else {
                Err(())
            }
        })
        .is_ok()
    }

    /// `withLetDecl`'s additions.
    fn let_decl_scope(&mut self, m: &mut CompilerM<'_>, decl: &LetDecl, u: &mut Undo) -> Res<()> {
        // `isGround decl.value <||> (isArrowClass? decl.type).isSome`.
        let grd = self.is_ground_let_value(decl.value())
            || crate::compiler::lcnf::types::entries::is_arrow_class_q(
                m.inner_mut(),
                decl.r#type().clone(),
            )?
            .get()
            .is_some();
        let under = match decl.value().view() {
            LetValueView::Const {
                decl_name, args, ..
            } => match crate::compiler::lcnf::phase_ext::get_decl_q(m, decl_name.clone())?.get() {
                Some(s) => {
                    args.len()
                        < <Decl as Value>::cast_ref(s.snd())
                            .to_signature()
                            .params()
                            .len()
                }
                None => false,
            },
            LetValueView::Fvar { fvar_id, args } => {
                match crate::compiler::lcnf::compiler_m_ports::entries::find_fun_decl_q(
                    m,
                    lean_types::lean::compiler::lcnf::basic::Purity::from_repr(PURE),
                    fvar_id,
                )?
                .get()
                {
                    Some(fd) => args.len() < fd.params().len(),
                    None => false,
                }
            }
            _ => false,
        };
        self.add(0, decl.fvar_id(), u);
        if under {
            self.add(2, decl.fvar_id(), u);
        }
        if grd {
            self.add(1, decl.fvar_id(), u);
        }
        Ok(())
    }

    /// `withFunDecl`'s additions.
    fn fun_decl_scope(&mut self, decl: &FunDecl, u: &mut Undo) {
        let grd = code_for_fvar::<()>(decl.value(), &mut |f| {
            let k = FKey(f.clone());
            if !self.scope.contains(&k) || self.ground.contains(&k) {
                Ok(())
            } else {
                Err(())
            }
        })
        .is_ok();
        self.add(0, decl.fvar_id(), u);
        if grd {
            self.add(1, decl.fvar_id(), u);
        }
    }

    fn with_params<R>(&mut self, ps: &LArray<Param>, x: impl FnOnce(&mut Self) -> R) -> R {
        let mut u = Undo::default();
        for p in ps.iter() {
            self.add(0, p.fvar_id(), &mut u);
        }
        let r = x(self);
        self.undo(u);
        r
    }

    /// `getSpecEntry?`.
    fn get_spec_entry(&self, m: &mut CompilerM<'_>, name: &Name) -> Option<SpecEntry> {
        if let Some(infos) = self.local_spec_param_info.get(name) {
            return Some(SpecEntry::mk(name.clone(), infos.clone(), true));
        }
        crate::compiler::lcnf::spec_info::entries::get_spec_entry_core_q(
            m.inner().env(),
            name.clone(),
        )
        .get()
        .cloned()
    }

    /// `shouldSpecialize`.
    fn should_specialize(
        &self,
        m: &mut CompilerM<'_>,
        entry: &SpecEntry,
        args: &LArray<Arg>,
    ) -> bool {
        let already = entry.already_specialized();
        for (info, arg) in entry.params_info().iter().zip(args.iter()) {
            match info.view() {
                SpecParamInfoView::Other | SpecParamInfoView::FixedNeutral => {}
                SpecParamInfoView::FixedInst { weak: true } => {}
                SpecParamInfoView::FixedInst { weak: false } | SpecParamInfoView::User => {
                    if self.is_ground_arg(arg) {
                        return true;
                    }
                }
                SpecParamInfoView::FixedHO => {
                    let ho = if already {
                        match arg.view() {
                            ArgView::Erased | ArgView::Type { .. } => false,
                            ArgView::Fvar { fvar_id } => {
                                find_param(m, Purity::Pure, fvar_id).is_none()
                            }
                        }
                    } else {
                        true
                    };
                    if ho {
                        return true;
                    }
                }
            }
        }
        false
    }

    /// `Collector.collect`.
    fn collect(
        &self,
        m: &mut CompilerM<'_>,
        infos: &LArray<SpecParamInfo>,
        args: &LArray<Arg>,
    ) -> Res<(Vec<Option<Arg>>, LArray<Param>, Vec<CodeDecl>)> {
        // `lctx.funDecls.contains`: collection reads the local context and never changes it, so the
        // live store answers as the `lctx` read here would; without a store, that `lctx`'s map.
        let cell = m.state_addr();
        let lean_fun_decls = (!crate::compiler::lcnf::lctx_store::active(m))
            .then(|| m.with_state(|s| s.lctx().fun_decls_pure().clone()));
        let abstract_ = |f: &FVarId| {
            let k = FKey(f.clone());
            let is_fun = match &lean_fun_decls {
                Some(ds) => ds.get(f).is_some(),
                None => crate::compiler::lcnf::lctx_store::contains_in(
                    cell,
                    crate::compiler::lcnf::lctx_store::Kind::Fun,
                    Purity::Pure,
                    f,
                )
                .unwrap_or(false),
            };
            !is_fun && !self.under_applied.contains(&k) && !self.ground.contains(&k)
        };
        let in_scope = |f: &FVarId| self.scope.contains(&FKey(f.clone()));
        let mut mask = Vec::new();
        let (params, decls) = closure::run(m, &in_scope, &abstract_, |c, m| {
            for (info, arg) in infos.iter().zip(args.iter()) {
                if matches!(info.view(), SpecParamInfoView::Other) {
                    mask.push(None);
                } else {
                    mask.push(Some(arg.clone()));
                    c.collect_arg(m, arg)?;
                }
            }
            Ok(())
        })?;
        Ok((mask, params_array(params), decls))
    }

    /// `mkSpecDecl`.
    fn mk_spec_decl(
        &self,
        m: &mut CompilerM<'_>,
        decl: &Decl,
        us: &List<Level>,
        arg_mask: &[Option<Arg>],
        params: &LArray<Param>,
        decls: &[CodeDecl],
        level_params_new: List<Name>,
    ) -> Res<Decl> {
        let at = crate::compiler::closed!(Name, Name::str(Name::anonymous(), LString::new("_at_")));
        let spec =
            crate::compiler::closed!(Name, Name::str(Name::anonymous(), LString::new("spec")));
        let n =
            slean_init::core_data::init::prelude::name_append_core(decl.to_signature().name(), at);
        let n = slean_init::core_data::init::prelude::name_append_core(&n, self.decl_name.clone());
        let n = slean_init::core_data::init::prelude::name_append_core(&n, spec);
        let idx = Nat::small(self.processed_decls.len() + self.working_decls.len());
        let name_new = slean_init::core_data::init::meta::defs::name_append_index_after(n, idx);
        let decl = {
            let mut i = Internalize {
                m: &mut *m,
                pu: Purity::Pure,
                subst: HashMapExt::empty(),
                unique_idents: false,
                renumber: None,
            };
            i.internalize_decl(decl)?
        };
        let r = self.mk_spec_decl_go(
            m,
            &decl,
            us,
            arg_mask,
            params,
            decls,
            level_params_new,
            name_new,
        );
        crate::compiler::lcnf::compiler_m_ports::entries::erase_decl(
            m,
            lean_types::lean::compiler::lcnf::basic::Purity::from_repr(PURE),
            decl,
        )?;
        r
    }

    #[allow(clippy::too_many_arguments)]
    fn mk_spec_decl_go(
        &self,
        m: &mut CompilerM<'_>,
        decl: &Decl,
        us: &List<Level>,
        arg_mask: &[Option<Arg>],
        params: &LArray<Param>,
        decls: &[CodeDecl],
        level_params_new: List<Name>,
        name_new: Name,
    ) -> Res<Decl> {
        let DeclValueView::Code { code } = decl.value().view() else {
            panic!("can only specialize decls with code");
        };
        let sig = decl.to_signature();
        let (params_new, code) = {
            let mut i = Internalize {
                m: &mut *m,
                pu: Purity::Pure,
                subst: HashMapExt::empty(),
                unique_idents: false,
                renumber: None,
            };
            let mut ps: Vec<Param> = params.iter().map(|p| i.internalize_param(p)).collect();
            let decls: Vec<CodeDecl> = decls
                .iter()
                .map(|d| i.internalize_code_decl(d))
                .collect::<Res<_>>()?;
            let inst_param = |p: &Param| {
                let ty = crate::meta::level_params::instantiate(
                    &p.r#type(),
                    sig.level_params().clone(),
                    us.clone(),
                );
                p.clone().with_type(ty)
            };
            for (param, arg) in sig.params().iter().zip(arg_mask.iter()) {
                match arg {
                    Some(a) => {
                        let a = i.internalize_arg(a);
                        let s = std::mem::replace(&mut i.subst, HashMapExt::empty());
                        i.subst = s.insert(param.fvar_id().clone(), a);
                    }
                    None => {
                        let p = inst_param(param);
                        ps.push(i.internalize_param(&p));
                    }
                }
            }
            for param in sig.params().iter().skip(arg_mask.len()) {
                let p = inst_param(param);
                ps.push(i.internalize_param(&p));
            }
            let code =
                crate::compiler::lcnf::basic_ports::entries::code_instantiate_value_level_params(
                    code.clone(),
                    sig.level_params().clone(),
                    us.clone(),
                );
            let code = i.internalize_code(&code)?;
            let code = crate::compiler::lcnf::basic::attach_code_decls(
                Purity::Pure,
                &LArray::from_vec(decls),
                code,
            );
            (ps, code)
        };
        // `params.mapM internalizeParam` keeps an empty array, and nothing was pushed.
        let params_new = if params_new.is_empty() {
            params.clone()
        } else {
            LArray::from_vec(params_new)
        };
        let ty = crate::compiler::lcnf::infer_type::entries::code_infer_type(
            m,
            lean_types::lean::compiler::lcnf::basic::Purity::from_repr(PURE),
            code.clone(),
        )?;
        let ty = crate::compiler::lcnf::reduce_arity::mk_forall_params(m, &params_new, ty)?;
        let sig_new = Signature::mk(name_new, level_params_new, ty, params_new, sig.safe());
        let d = Decl::mk(
            sig_new,
            DeclValue::code(code),
            decl.recursive(),
            lean_types::Option::none(),
        );
        Ok(crate::compiler::lcnf::level::decl_set_level_params(d))
    }

    /// `specializeApp?`.
    fn specialize_app(&mut self, m: &mut CompilerM<'_>, e: &LetValue) -> Res<Option<LetValue>> {
        let LetValueView::Const {
            decl_name,
            us,
            args,
        } = e.view()
        else {
            return Ok(None);
        };
        if args.is_empty() {
            return Ok(None);
        }
        if crate::env::reducibility_attrs::is_instance_reducible_core(
            m.inner().env(),
            decl_name.clone(),
        ) {
            return Ok(None);
        }
        let Some(entry) = self.get_spec_entry(m, decl_name) else {
            return Ok(None);
        };
        if !self.should_specialize(m, &entry, args) {
            return Ok(None);
        }
        let Some(sigma) = crate::compiler::lcnf::phase_ext::get_decl_q(m, decl_name.clone())?
            .get()
            .cloned()
        else {
            return Ok(None);
        };
        if !matches!(sigma.fst().get(), Purity::Pure) {
            return Ok(None);
        }
        let decl = <Decl as Value>::cast_ref(sigma.snd()).clone();
        if !matches!(decl.value().view(), DeclValueView::Code { .. }) {
            return Ok(None);
        }
        let c_cand = cls(&["Compiler", "specialize", "candidate"]);
        if tracing(m, &c_cand) {
            let ex = crate::compiler::lcnf::basic_ports::entries::let_value_to_expr(
                lean_types::lean::compiler::lcnf::basic::Purity::Pure,
                e.clone(),
            );
            let inst =
                crate::lean_globals::lean::compiler::lcnf::spec_info::INST_TO_MESSAGE_DATA_SPEC_ENTRY.get();
            let msg = crate::m!(
                crate::data::vocab::message_format::of_expr_port(ex),
                ", ",
                inst_msg(inst, &entry)
            );
            add_trace(m, &c_cand, msg)?;
        }
        let infos = entry.params_info().clone();
        let (arg_mask, params, decls) = self.collect(m, &infos, args)?;
        let key_args: LArray<Arg> = arg_mask.iter().flatten().cloned().collect();
        let key_body = LetValue::r#const(decl_name.clone(), us.clone(), key_args);
        let (key, level_params_new) = mk_key(m, &params, &decls, &key_body)?;
        if tracing(m, &c_cand) {
            let msg = crate::m!(
                "key: ",
                crate::data::vocab::message_format::of_expr_port(key.clone())
            );
            add_trace(m, &c_cand, msg)?;
        }
        let us_new: Vec<Level> = level_params_new
            .iter()
            .map(|n| Level::param(n.clone()))
            .collect();
        let us_new: List<Level> = us_new
            .into_iter()
            .rev()
            .fold(List::nil(), |t, h| List::cons(h, t));
        // `params.map (.fvar ·.fvarId) ++ getRemainingArgs paramsInfo args`.
        let mut args_new: Vec<Arg> = params
            .iter()
            .map(|p| Arg::fvar(p.fvar_id().clone()))
            .collect();
        for (info, arg) in infos.iter().zip(args.iter()) {
            if matches!(info.view(), SpecParamInfoView::Other) {
                args_new.push(arg.clone());
            }
        }
        args_new.extend(args.iter().skip(infos.len()).cloned());
        let args_new = LArray::from_vec(args_new);
        let c_step = cls(&["Compiler", "specialize", "step"]);
        let us_of_copy = level_params_new;
        let make = |m: &mut CompilerM<'_>| {
            let us_of_copy = us_of_copy.clone();
            self.mk_spec_decl(m, &decl, us, &arg_mask, &params, &decls, us_of_copy)
        };
        let of_call = || copies::of_call(&arg_mask, &params, &decls, &key_body);
        let is_a_copy = entry.already_specialized();
        let found = match self.find_copy(m, e, &key, is_a_copy, &decls, &of_call, &make)? {
            Found::This(cached) => {
                if tracing(m, &c_step) {
                    let msg = crate::m!("cached: ", cached.clone());
                    add_trace(m, &c_step, msg)?;
                }
                return Ok(Some(LetValue::r#const(cached, us_new, args_new)));
            }
            Found::Others if !self.own_only && !copies::gets_its_own() => return Ok(None),
            found => found,
        };
        let spec_decl = make(m)?;
        let mut parent_mask = Vec::with_capacity(args_new.len());
        for a in args_new.iter() {
            parent_mask.push(match a.view() {
                ArgView::Type { .. } | ArgView::Erased => false,
                ArgView::Fvar { fvar_id } => match find_param(m, Purity::Pure, fvar_id) {
                    Some(p) => {
                        matches!(p.r#type().view(), ExprView::ForallE { .. })
                            && crate::compiler::lcnf::types::entries::is_arrow_class_q(
                                m.inner_mut(),
                                p.r#type().clone(),
                            )?
                            .get()
                            .is_none()
                    }
                    None => false,
                },
            });
        }
        // (Lean enters the copy in its table first. Nothing reads that before the copy is finished; an error leaves it there.)
        let name = spec_decl.to_signature().name().clone();
        let made = finish(m, spec_decl, true);
        let first = matches!(found, Found::Nothing);
        let done = match &made {
            Ok(d) => Some(d),
            // (it goes on from here, once the table has the copy)
            Err(_) => None,
        };
        let entry = entry_for(m, key, first, is_a_copy, &decls, done, &of_call)?;
        cache_spec(m.inner_mut(), entry, name);
        let spec_decl = made?;
        if let Some(w) = crate::compiler::lcnf::arena::steps::writer() {
            w.copy_of(spec_decl.to_signature().name(), &decl);
        }
        if tracing(m, &c_step) {
            let pp = crate::compiler::lcnf::pretty_printer::entries::pp_decl(
                m,
                lean_types::lean::compiler::lcnf::basic::Purity::Pure,
                spec_decl.clone(),
            )?;
            let msg = crate::m!(
                "new: ",
                spec_decl.to_signature().name().clone(),
                ": ",
                crate::core::rt::message::of_format(pp)
            );
            add_trace(m, &c_step, msg)?;
        }
        let name = spec_decl.to_signature().name().clone();
        self.working_decls.push(spec_decl);
        let mask: LArray<lean_types::Boxed<bool>> = parent_mask
            .into_iter()
            .map(lean_types::Boxed::new)
            .collect();
        self.parent_masks.insert(name.clone(), mask);
        Ok(Some(LetValue::r#const(name, us_new, args_new)))
    }

    /// `visitFunDecl`.
    fn visit_fun_decl(&mut self, m: &mut CompilerM<'_>, d: &FunDecl) -> Res<FunDecl> {
        let value = self.with_params(d.params(), |s| s.visit_code(m, d.value()))?;
        let ty = d.r#type().clone();
        crate::compiler::lcnf::compiler_m_ports::entries::fun_decl_update_prime(
            m,
            lean_types::lean::compiler::lcnf::basic::Purity::from_repr(PURE),
            d.clone(),
            ty,
            value,
        )
    }

    /// `visitCode`: each declaration is in scope for the rest of the spine.
    fn visit_code(&mut self, m: &mut CompilerM<'_>, code: &Code) -> Res<Code> {
        enum Pending {
            Let(Code, LetDecl),
            Fun(Code, FunDecl),
        }
        let mut pending = Vec::new();
        let mut undo = Undo::default();
        let r = (|| -> Res<Code> {
            let mut c = code.clone();
            loop {
                match c.view() {
                    CodeView::Let { decl, k } => {
                        let mut decl = decl.clone();
                        if let Some(value) = self.specialize_app(m, decl.value())? {
                            self.changed = true;
                            let ty = decl.r#type().clone();
                            decl = crate::compiler::lcnf::compiler_m_ports::entries::update_let_decl_imp(
                                m,
                                lean_types::lean::compiler::lcnf::basic::Purity::from_repr(PURE),
                                decl,
                                ty,
                                value,
                            )?;
                        }
                        self.let_decl_scope(m, &decl, &mut undo)?;
                        pending.push(Pending::Let(c.clone(), decl));
                        let k = k.clone();
                        c = k;
                    }
                    CodeView::Fun { decl, k } => {
                        let decl = self.visit_fun_decl(m, decl)?;
                        self.fun_decl_scope(&decl, &mut undo);
                        pending.push(Pending::Fun(c.clone(), decl));
                        let k = k.clone();
                        c = k;
                    }
                    CodeView::Jp { decl, k } => {
                        let decl = self.visit_fun_decl(m, decl)?;
                        self.add(0, decl.fvar_id(), &mut undo);
                        pending.push(Pending::Fun(c.clone(), decl));
                        let k = k.clone();
                        c = k;
                    }
                    CodeView::Cases { cases } => {
                        let alts = map_mono_m(cases.alts(), |alt| match alt.view() {
                            AltView::Default { code: k } => {
                                Ok(alt_update_code(alt, self.visit_code(m, k)?))
                            }
                            AltView::Alt {
                                params, code: k, ..
                            } => self.with_params(params, |s| {
                                Ok(alt_update_code(alt, s.visit_code(m, k)?))
                            }),
                            _ => unreachable!("Specialize: an impure alternative"),
                        })?;
                        return Ok(code_update_alts(&c, alts));
                    }
                    CodeView::Unreach { .. } | CodeView::Jmp { .. } | CodeView::Return { .. } => {
                        return Ok(c.clone());
                    }
                    _ => unreachable!("Specialize: impure code"),
                }
            }
        })();
        self.undo(undo);
        let mut k = r?;
        while let Some(p) = pending.pop() {
            k = match p {
                Pending::Let(node, decl) => code_update_let(&node, decl, k),
                Pending::Fun(node, decl) => code_update_fun(&node, decl, k),
            };
        }
        Ok(k)
    }

    /// `specializeDecl`.
    fn specialize_decl(&mut self, m: &mut CompilerM<'_>, decl: &Decl) -> Res<(Decl, bool)> {
        let c_step = cls(&["Compiler", "specialize", "step"]);
        if tracing(m, &c_step) {
            let msg = crate::m!("Working ", decl.to_signature().name().clone());
            add_trace(m, &c_step, msg)?;
        }
        if crate::compiler::lcnf::basic_ports::entries::decl_is_template_like(
            m.inner_mut(),
            lean_types::lean::compiler::lcnf::basic::Purity::Pure,
            decl.clone(),
        )? {
            return Ok((decl.clone(), false));
        }
        self.changed = false;
        let value = self.with_params(decl.to_signature().params(), |s| {
            match decl.value().view() {
                DeclValueView::Code { code } => Ok(DeclValue::code(s.visit_code(m, code)?)),
                DeclValueView::Extern { .. } => Ok(decl.value().clone()),
            }
        })?;
        let changed = self.changed;
        let mut updated = decl.clone().with_value(value);
        if changed {
            updated = crate::compiler::lcnf::simp::decl_simp(
                m,
                updated,
                Config::mk(false, false, false, true),
            )?;
        }
        if tracing(m, &c_step) {
            let pp = crate::compiler::lcnf::pretty_printer::entries::pp_decl(
                m,
                lean_types::lean::compiler::lcnf::basic::Purity::Pure,
                updated.clone(),
            )?;
            let msg = crate::m!(
                "Result ",
                decl.to_signature().name().clone(),
                ": ",
                crate::core::rt::message::of_format(pp)
            );
            add_trace(m, &c_step, msg)?;
        }
        Ok((updated, changed))
    }

    /// `updateLocalSpecParamInfo`.
    fn update_local_spec_param_info(&mut self, m: &mut CompilerM<'_>) -> Res<()> {
        let decls: LArray<Decl> = self
            .processed_decls
            .iter()
            .chain(self.working_decls.iter())
            .cloned()
            .collect();
        let masks = &self.parent_masks;
        let mut auto = |name: &Name, spec_args: &lean_types::Option<LArray<Nat>>| {
            spec_args.get().is_some_and(|a| a.is_empty())
                || masks
                    .get(name)
                    .is_some_and(|mask| mask.iter().any(|b| b.get()))
        };
        let already: Vec<bool> = decls
            .iter()
            .map(|d| masks.contains_key(d.to_signature().name()))
            .collect();
        let infos = crate::compiler::lcnf::spec_info::compute_spec_entries_with(
            m,
            &decls,
            &mut auto,
            &|i| already[i],
        )?;
        for entry in infos.iter() {
            let Some(mask) = self.parent_masks.get(entry.decl_name()) else {
                continue;
            };
            // `mask.zipWith info`: as long as the shorter.
            let masked: LArray<SpecParamInfo> = mask
                .iter()
                .zip(entry.params_info().iter())
                .map(|(b, i)| {
                    if !b.get()
                        && (causes_spec(i)
                            || matches!(i.view(), SpecParamInfoView::FixedInst { .. }))
                    {
                        SpecParamInfo::other()
                    } else {
                        i.clone()
                    }
                })
                .collect();
            let lsp = std::mem::replace(&mut self.local_spec_param_info, HashMapExt::empty());
            self.local_spec_param_info = lsp.insert(entry.decl_name().clone(), masked);
        }
        let c_step = cls(&["Compiler", "specialize", "step"]);
        if tracing(m, &c_step) {
            // `localSpecParamInfo.toList`: the map's order.
            let pairs: Vec<(Name, LArray<SpecParamInfo>)> =
                self.local_spec_param_info
                    .fold(Vec::new(), |mut acc, k, v| {
                        acc.push((k.clone(), v.clone()));
                        acc
                    });
            let list = pairs.into_iter().rev().fold(List::nil(), |t, (n, infos)| {
                let pair = crate::m!(
                    crate::data::vocab::message::message_of_name(n),
                    ",",
                    crate::core::rt::message::of_format(<lean_types::init::data::format::basic::Format as lean_types::init::data::format::basic::FormatApi>::line()),
                    params_info_msg(&infos)
                );
                List::cons(crate::data::vocab::message::message_paren(pair), t)
            });
            let msg = crate::m!(
                "Info for next round: ",
                crate::core::rt::message::of_list(list)
            );
            add_trace(m, &c_step, msg)?;
        }
        Ok(())
    }

    /// `loop`.
    fn run_loop(&mut self, m: &mut CompilerM<'_>) -> Res<()> {
        let c_step = cls(&["Compiler", "specialize", "step"]);
        let mut round: usize = 0;
        loop {
            let targets = std::mem::take(&mut self.working_decls);
            let limit = match self.own_only {
                // (a question that Lean doesn't ask: the file's limit isn't for it)
                true => lean_obj::Nat::small(DEFAULT_ROUNDS),
                false => crate::compiler::lcnf::simp::config_options(m)
                    .max_rec_specialize()
                    .clone(),
            };
            if targets.is_empty() {
                if tracing(m, &c_step) {
                    let msg = crate::m!("Termination after ", round, " rounds");
                    add_trace(m, &c_step, msg)?;
                }
                let entries: Vec<(Name, LArray<SpecParamInfo>)> =
                    self.local_spec_param_info
                        .fold(Vec::new(), |mut acc, k, v| {
                            acc.push((k.clone(), v.clone()));
                            acc
                        });
                let c_info = cls(&["Compiler", "specialize", "info"]);
                for (name, infos) in entries {
                    if infos.iter().any(causes_spec) {
                        if tracing(m, &c_info) {
                            let msg = crate::m!(name.clone(), " ", params_info_msg(&infos));
                            add_trace(m, &c_info, msg)?;
                        }
                        let entry = SpecEntry::mk(name, infos, true);
                        // `modifyEnv fun env => specExtension.addEntry env entry` (`addEntry`'s
                        // defaults: the extension's async mode, no async declaration, no log).
                        use lean_types::lean::environment::{
                            EnvExtensionApi, PersistentEnvExtensionApi,
                        };
                        let ext = <lean_types::lean::environment::PersistentEnvExtension<
                            lean_obj::Obj,
                            SpecEntry,
                            lean_obj::Obj,
                        > as Value>::cast_ref(
                            crate::lean_globals::lean::compiler::lcnf::spec_info::SPEC_EXTENSION
                                .get(),
                        )
                        .clone();
                        let async_mode = ext.to_env_extension().async_mode().clone();
                        m.inner_mut().modify_env(|env| {
                            crate::env::typed::persistent_ext_add_entry(
                                ext,
                                env,
                                entry,
                                &async_mode,
                                Name::anonymous(),
                                lean_types::lean::environment::WriteLog::missing(),
                            )
                        });
                    }
                }
                return Ok(());
            }
            if Nat::small(round) > limit {
                let limit_n = limit.to_u64().map_or(usize::MAX, |n| n as usize);
                let msg = crate::m!(
                    "Exceeded recursive specialization limit (",
                    limit_n,
                    "), consider increasing it with `set_option compiler.maxRecSpecialize ",
                    limit_n,
                    "`"
                );
                return crate::compiler::lcnf::compiler_m::throw_error(m, msg);
            }
            if tracing(m, &c_step) {
                let msg = crate::m!("Round: ", round);
                add_trace(m, &c_step, msg)?;
            }
            for decl in targets {
                // `paramsToGroundVars`.
                let mut ground = FxHashSet::default();
                for p in decl.to_signature().params().iter() {
                    if crate::compiler::lcnf::types::entries::is_type_former_type(
                        p.r#type().clone(),
                    ) || crate::compiler::lcnf::types::entries::is_arrow_class_q(
                        m.inner_mut(),
                        p.r#type().clone(),
                    )?
                    .get()
                    .is_some()
                    {
                        ground.insert(FKey(p.fvar_id().clone()));
                    }
                }
                let saved_ground = std::mem::replace(&mut self.ground, ground);
                let saved_name =
                    std::mem::replace(&mut self.decl_name, decl.to_signature().name().clone());
                let r = self.specialize_decl(m, &decl);
                self.ground = saved_ground;
                self.decl_name = saved_name;
                let (new_decl, changed) = r?;
                if changed {
                    self.working_decls.push(new_decl);
                } else {
                    self.processed_decls.push(new_decl);
                }
            }
            self.update_local_spec_param_info(m)?;
            round += 1;
        }
    }
}

/// `specializeApp?`'s last steps with a new copy, which is saved in between if `save`.
fn finish(m: &mut CompilerM<'_>, d: Decl, save: bool) -> Res<Decl> {
    use crate::compiler::lcnf::phase_ext::decl_save_base;
    use crate::compiler::lcnf::simp::decl_simp;
    if save {
        decl_save_base(m.inner_mut(), d.clone())?;
    }
    let d = crate::compiler::lcnf::bind::entries::decl_eta_expand(m, d)?;
    if save {
        decl_save_base(m.inner_mut(), d.clone())?;
    }
    let d = decl_simp(m, d, Config::mk(false, false, false, true))?;
    decl_simp(m, d, Config::mk(true, true, true, true))
}

/// What there is for a call among the copies made so far.
enum Found {
    /// The copy that it takes.
    This(Name),
    /// Copies with its key, all of them for other calls.
    Others,
    Nothing,
}

impl Spec {
    /// spec 023 FR130: looks for the copy that the call `e` takes ([`copies`]). `key` is Lean's, `is_a_copy` says whether the function
    /// that's called is a copy itself, `decls` are what the call gives it from outside, `of_call` is all that the call says, and `make`
    /// begins a copy of its own.
    fn find_copy(
        &self,
        m: &mut CompilerM<'_>,
        e: &LetValue,
        key: &lean_types::lean::expr::Expr,
        is_a_copy: bool,
        decls: &[CodeDecl],
        of_call: &dyn Fn() -> lean_types::lean::expr::Expr,
        make: &dyn Fn(&mut CompilerM<'_>) -> Res<Decl>,
    ) -> Res<Found> {
        let mut found = Found::Nothing;
        if let Some(cached) = find_spec_cache_q(m.inner(), key) {
            // (this module's is right for each call with the key: else it's a `Kept`)
            let env = m.inner().env();
            let imported = crate::env::environment::module_idx_for(&env, &cached).is_some();
            if !imported || !self.own_only && self.is_right(m, e, key, is_a_copy, decls, &cached)? {
                return Ok(Found::This(cached));
            }
            found = Found::Others;
        }
        if find_spec_cache_q(m.inner(), &copies::some_with(key)).is_none() {
            return Ok(found);
        }
        let by_call = copies::by_call(key, &of_call());
        if let Some(cached) = find_spec_cache_q(m.inner(), &by_call) {
            return Ok(Found::This(cached));
        }
        let copy = asked(m, |m| make(m).and_then(|d| finish(m, d, false)))?;
        let by_copy = copy.map(|d| copies::by_copy(key, &copies::whole(&d)));
        let cached = by_copy.and_then(|by_copy| find_spec_cache_q(m.inner(), &by_copy));
        Ok(cached.map_or(Found::Others, Found::This))
    }

    /// Whether the copy `name`, another module's, is right for the call `e` with `key`, which gives it `decls` from outside. It is if its
    /// types follow from its values, those of the copies that it calls, too. Where they go beyond them, the function itself has to do so
    /// (`unsafeCast`), and not what the other module's call has given: the copies that are made for this call alone, whose types follow
    /// from the values, go beyond them in the same way. (Which parameters a copy of a copy was given isn't known: they're chosen anew in
    /// each round.)
    fn is_right(
        &self,
        m: &mut CompilerM<'_>,
        e: &LetValue,
        key: &lean_types::lean::expr::Expr,
        is_a_copy: bool,
        decls: &[CodeDecl],
        name: &Name,
    ) -> Res<bool> {
        use crate::compiler::lcnf::own_types::follow_from_their_values;
        if is_a_copy || copies::has_two_readings(m, key)? {
            return Ok(false);
        }
        let known = self.places.borrow().get(name).cloned();
        let theirs = match known {
            Some(theirs) => theirs,
            None => {
                let theirs = asked(m, |m| places_of(m, name, &[]))?;
                let theirs = theirs.flatten().map(Rc::new);
                self.places
                    .borrow_mut()
                    .insert(name.clone(), theirs.clone());
                theirs
            }
        };
        let Some(theirs) = theirs else {
            return Ok(false);
        };
        if theirs.is_empty() {
            return Ok(true);
        }
        if asked(m, |m| follow_from_their_values(m, decls))? != Some(true) {
            return Ok(false);
        }
        let ours = asked(m, |m| match self.own_copies(m, e)? {
            Some((name, made)) => places_of(m, &name, &made),
            None => Ok(None),
        })?;
        let ours = ours.flatten().unwrap_or_default();
        // (two places can read the same, one of the function's and one of the other call's: so how many there are counts)
        Ok(theirs
            .iter()
            .all(|(place, n)| ours.get(place).is_some_and(|m| n <= m)))
    }

    /// The copy that the call `e` gets where there's no other module's, with all that's made for the calls in it.
    fn own_copies(&self, m: &mut CompilerM<'_>, e: &LetValue) -> Res<Option<(Name, Vec<Decl>)>> {
        // (their names are nobody else's)
        let own = Name::str(self.decl_name.clone(), LString::new("_own"));
        let mut s = Spec {
            scope: self.scope.clone(),
            ground: self.ground.clone(),
            under_applied: self.under_applied.clone(),
            decl_name: own,
            processed_decls: Vec::new(),
            working_decls: Vec::new(),
            local_spec_param_info: self.local_spec_param_info.clone(),
            parent_masks: self.parent_masks.clone(),
            changed: false,
            own_only: true,
            places: RefCell::default(),
        };
        let call = s.specialize_app(m, e)?;
        s.update_local_spec_param_info(m)?;
        s.run_loop(m)?;
        let made = s.processed_decls;
        Ok(call.and_then(|call| match call.view() {
            LetValueView::Const { decl_name, .. } => Some((decl_name.clone(), made)),
            _ => None,
        }))
    }
}

/// With how many lists of types [`places_of`] looks at one copy. A function can call itself for a larger type each time, which never ends
/// (`parse : Args (α → β) → …` in `parse : Args β → …`). Without that they're one or two: so it is in Lean's library and in verso.
const MOST_TYPES: usize = 8;

/// How many variables there are in all the copies that [`places_of`] looks at: about 20 ms.
const MOST_VARIABLES: usize = 10_000;

/// The places in the copy `name` and in those that it calls where a type doesn't follow from the values. A copy with a parameter that's a
/// type is asked for each type that it's called with. Those that aren't in `made` are as they were saved; none if the code of one isn't
/// known here, or if that's too much ([`MOST_TYPES`], [`MOST_VARIABLES`]).
fn places_of(m: &mut CompilerM<'_>, name: &Name, made: &[Decl]) -> Res<Option<PlacesOf>> {
    let mut all = PlacesOf::default();
    let mut copies = vec![(name.clone(), Vec::new())];
    let mut at = 0;
    let mut types: FxHashMap<Name, usize> = FxHashMap::default();
    let mut variables = 0;
    while let Some((name, given)) = copies.get(at).cloned() {
        at += 1;
        let types = types.entry(name.clone()).or_default();
        *types += 1;
        if *types > MOST_TYPES {
            return Ok(None);
        }
        let made = made.iter().find(|d| *d.to_signature().name() == name);
        let d = match made {
            Some(d) => d.clone(),
            None => {
                let saved = crate::compiler::lcnf::phase_ext::get_base_decl(m.inner_mut(), name)?;
                let Some(d) = saved.get() else {
                    return Ok(None);
                };
                // (this declares its variables)
                let mut i = Internalize {
                    m: &mut *m,
                    pu: Purity::Pure,
                    subst: HashMapExt::empty(),
                    unique_idents: false,
                    renumber: None,
                };
                i.internalize_decl(d)?
            }
        };
        let w = copies::Writer::of(&d, given);
        variables += w.variables();
        if variables > MOST_VARIABLES {
            return Ok(None);
        }
        let places = crate::compiler::lcnf::own_types::places(m, &d, &w)?;
        for place in places {
            *all.entry(ExprKey(place)).or_default() += 1;
        }
        copies::called_by(&d, &w, &mut copies);
    }
    Ok(Some(all))
}

/// What the table has for a new copy with Lean's key `key`, `first` if there's no other with that. `made` is the copy, if no error came,
/// and `decls` are what its call has given it from outside.
fn entry_for(
    m: &mut CompilerM<'_>,
    key: lean_types::lean::expr::Expr,
    first: bool,
    is_a_copy: bool,
    decls: &[CodeDecl],
    made: Option<&Decl>,
    of_call: &dyn Fn() -> lean_types::lean::expr::Expr,
) -> Res<lean_types::lean::expr::Expr> {
    use crate::compiler::lcnf::own_types::follow_from_their_values;
    if first
        && !is_a_copy
        && !copies::has_two_readings(m, &key)?
        && asked(m, |m| follow_from_their_values(m, decls))? == Some(true)
    {
        return Ok(key);
    }
    let (call, copy) = (of_call(), made.map(copies::whole));
    let kept = Kept {
        key,
        first,
        call,
        copy,
    };
    Ok(kept.to_expr())
}

/// The answer to a question that Lean doesn't ask, so that nothing of it's left, and no error but an interrupt.
pub(crate) fn asked<T>(
    m: &mut CompilerM<'_>,
    f: impl FnOnce(&mut CompilerM<'_>) -> Res<T>,
) -> Res<Option<T>> {
    use lean_obj::except::LeanException as _;
    let answer = crate::compiler::lcnf::lctx_store::put_back(m, |m| beside_leans(m, f));
    match answer {
        Ok(answer) => Ok(Some(answer)),
        Err(e) if e.is_interrupt() => Err(e),
        Err(_) => Ok(None),
    }
}

/// `Lean.Compiler.LCNF.Specialize.main`.
#[lean_obj::lean_export(
    "_private.Lean.Compiler.LCNF.Specialize.0.Lean.Compiler.LCNF.Specialize.main",
    boxed
)]
pub fn specialize_main(m: &mut CompilerM<'_>, decls: LArray<Decl>) -> Res<LArray<Decl>> {
    crate::compiler::lcnf::spec_info::entries::save_spec_entries(m, decls.clone())?;
    let mut s = Spec {
        scope: FxHashSet::default(),
        ground: FxHashSet::default(),
        under_applied: FxHashSet::default(),
        decl_name: Name::anonymous(),
        processed_decls: Vec::new(),
        working_decls: decls.iter().cloned().collect(),
        local_spec_param_info: HashMapExt::empty(),
        parent_masks: FxHashMap::default(),
        changed: false,
        own_only: false,
        places: RefCell::default(),
    };
    s.run_loop(m)?;
    Ok(LArray::from_vec(s.processed_decls))
}

lean_obj::import! {
    /// `Specialize.main` as a closure over its exported entry (`specialize.run`).
    pub pap fn specialize_main_closure() -> lean_obj::closure::Closure = "l___private_Lean_Compiler_LCNF_Specialize_0__Lean_Compiler_LCNF_Specialize_main___boxed" / 6;
}

/// `specialize : Pass`: `Specialize.main`, from and to the base phase.
#[lean_obj::lean_export(
    "Lean.Compiler.LCNF.specialize",
    module = "Lean.Compiler.LCNF.Specialize"
)]
pub fn specialize() -> lean_types::lean::compiler::lcnf::pass_manager::Pass {
    use lean_types::init::prelude::Name;
    use lean_types::lean::compiler::lcnf::compiler_m::Phase;
    use lean_types::lean::compiler::lcnf::pass_manager::{Pass, PassApi};
    Pass::mk(
        lean_obj::Nat::small(0),
        Phase::Base,
        Phase::Base,
        false,
        Name::str(Name::anonymous(), lean_obj::LString::new("specialize")),
        lean_obj::Value::into_obj(specialize_main_closure()),
    )
}

// ---------------------------------------------------------------------------------------------
// The specialization cache's entry function (tactic-meta track: LCNF.Specialize handed over by
// kernel on Dec 10).

/// Entries of `Lean.Compiler.LCNF.Specialize`'s cache.
/// `instance : MonadScope SpecializeM` (Specialize.lean): main's generated instance constant
/// references this `getScope` continuation (`_lam_0`, `ReaderT.bind read`'s): `pure ctx.scope`
/// for the context `ctx` that `read` returned; the reader context and `StateRefT State
/// CompilerM`'s arguments are unused.
#[allow(clippy::too_many_arguments)]
#[lean_obj::lean_export(
    "_private.Lean.Compiler.LCNF.Specialize.0.Lean.Compiler.LCNF.Specialize.instMonadScopeSpecializeM._lam_0",
    world,
    boxed
)]
pub fn monad_scope_get_scope(
    ctx: &lean_obj::Obj,
    _reader_ctx: &lean_obj::Obj,
    _st: &lean_obj::Obj,
    _cctx: &lean_obj::Obj,
    _cst: &lean_obj::Obj,
    _core_ctx: &lean_obj::Obj,
    _core_st: &lean_obj::Obj,
) -> lean_obj::Obj {
    let scope = ctx.ctor().expect("Specialize.Context").field(0).clone();
    lean_obj::closure::est_out(Ok(scope))
}

/// `MonadScope SpecializeM`'s `withScope f x` (`_lam_1`): `withReader (fun ctx => { ctx with
/// scope := f ctx.scope }) x`.
#[allow(clippy::too_many_arguments)]
#[lean_obj::lean_export("_private.Lean.Compiler.LCNF.Specialize.0.Lean.Compiler.LCNF.Specialize.instMonadScopeSpecializeM._lam_1", erased = [0], world, boxed)]
pub fn monad_scope_with_scope(
    f: lean_obj::Obj,
    x: lean_obj::Obj,
    ctx: &lean_obj::Obj,
    st: &lean_obj::Obj,
    cctx: &lean_obj::Obj,
    cst: &lean_obj::Obj,
    core_ctx: &lean_obj::Obj,
    core_st: &lean_obj::Obj,
) -> lean_obj::Obj {
    use lean_obj::closure::Closure;
    let c = ctx.ctor().expect("Specialize.Context");
    let scope = Closure::from_obj(f).into_apply(vec![c.field(0).clone()]);
    let ctx2 = lean_obj::Obj::new_ctor(
        0,
        [
            scope,
            c.field(1).clone(),
            c.field(2).clone(),
            c.field(3).clone(),
        ],
        0,
    )
    .finish();
    Closure::from_obj(x).into_apply(vec![
        ctx2,
        st.clone(),
        cctx.clone(),
        cst.clone(),
        core_ctx.clone(),
        core_st.clone(),
        lean_obj::Obj::boxed(0),
    ])
}

pub mod cache_entries {
    use super::*;
    use lean_types::lean::compiler::lcnf::specialize::CacheEntry;
    use lean_types::lean::data::s_map::SMap;

    /// `addEntry cache e`: `cache.insert e.key e.declName` (the extension's `addEntryFn`); of a [`Kept`], by all that finds it.
    pub fn add_entry(
        cache: SMap<lean_types::lean::expr::Expr, Name>,
        e: CacheEntry,
    ) -> SMap<lean_types::lean::expr::Expr, Name> {
        use lean_types::lean::compiler::lcnf::specialize::CacheEntryApi as _;
        use slean_rt::containers::smap::SMapExt as _;
        match Kept::of(e.key()) {
            None => cache.insert(e.key().clone(), e.decl_name().clone()),
            Some(kept) => kept
                .found_by()
                .fold(cache, |c, key| c.insert(key, e.decl_name().clone())),
        }
    }
}

/// `cacheSpec key declName`: `modifyEnv fun env => specCacheExt.addEntry env { key, declName }`.
pub fn cache_spec(
    c: &mut lean_types::monad::CoreM<'_>,
    key: lean_types::lean::expr::Expr,
    decl_name: Name,
) {
    use crate::core::rt::core_m::CoreOps as _;
    use lean_types::lean::compiler::lcnf::specialize::{CacheEntry, CacheEntryApi as _};
    use lean_types::lean::environment::{
        EnvExtensionApi as _, PersistentEnvExtension, PersistentEnvExtensionApi as _,
    };
    let ext = PersistentEnvExtension::<lean_obj::Obj, lean_obj::Obj, lean_obj::Obj>::cast_ref(
        crate::lean_globals::lean::compiler::lcnf::specialize::SPEC_CACHE_EXT.get(),
    )
    .clone();
    let mode = ext.to_env_extension().async_mode().clone();
    let entry = CacheEntry::mk(key, decl_name).into_obj();
    c.modify_env(|env| {
        crate::env::environment::add_entry(
            ext,
            env,
            entry,
            &mode,
            Name::anonymous(),
            lean_types::lean::environment::WriteLog::missing(),
        )
    });
}

/// `findSpecCache? key`: `specCacheExt.getState (← getEnv) |>.find? key`.
pub fn find_spec_cache_q(
    c: &lean_types::monad::CoreM<'_>,
    key: &lean_types::lean::expr::Expr,
) -> Option<Name> {
    use crate::core::rt::core_m::CoreOps as _;
    use lean_types::lean::environment::{
        EnvExtensionApi as _, PersistentEnvExtension, PersistentEnvExtensionApi as _,
    };
    use slean_rt::containers::smap::SMapExt as _;
    type Cache = lean_types::lean::data::s_map::SMap<lean_types::lean::expr::Expr, Name>;
    let ext_obj = crate::lean_globals::lean::compiler::lcnf::specialize::SPEC_CACHE_EXT.get();
    let mode =
        PersistentEnvExtension::<lean_obj::Obj, lean_obj::Obj, lean_obj::Obj>::cast_ref(ext_obj)
            .to_env_extension()
            .async_mode()
            .clone();
    // `Inhabited Cache` (an empty `SMap`), only for an environment without the extension.
    let inh = lean_types::init::prelude::Inhabited::from_obj(Cache::empty().into_obj());
    let st: Cache = ::lean_obj::retype(crate::env::env_extension::simple_state_ref(
        inh,
        ext_obj,
        &c.env(),
        &mode,
        &Name::anonymous(),
    ));
    st.find(key).cloned()
}

/// `expandCodeDecls decls body`: `body` with `decls`' values substituted for their variables.
fn expand_code_decls(decls: &[CodeDecl], body: &LetValue) -> lean_types::lean::expr::Expr {
    use crate::compiler::lcnf::basic_ports::entries::{code_decl_fvar_id, let_value_to_expr};
    use lean_types::lean::compiler::lcnf::basic::{CodeDeclView, LetDeclApi as _, Purity};
    use lean_types::lean::expr::Expr;
    let pu = Purity::Pure;
    let xs: LArray<Expr> = decls
        .iter()
        .map(|d| Expr::fvar(code_decl_fvar_id(pu, d)))
        .collect();
    let values: Vec<Expr> = decls
        .iter()
        .map(|d| match d.view() {
            CodeDeclView::Let { decl } => let_value_to_expr(pu, decl.value().clone()),
            CodeDeclView::Fun { decl } | CodeDeclView::Jp { decl } => {
                crate::compiler::lcnf::to_expr::fun_decl_to_expr(decl, &LArray::new())
            }
            _ => unreachable!("a pure code declaration is a `let`, `fun` or `jp`"),
        })
        .collect();
    // `go i subst`
    let mut subst: Vec<Expr> = Vec::with_capacity(values.len());
    for (i, v) in values.iter().enumerate() {
        let v = slean_leanobj::abstract_::abstract_range(v, &Nat::from_u64(i as u64), &xs);
        let v = slean_leanobj::instantiate::instantiate_rev(&v, &LArray::from_vec(subst.clone()));
        subst.push(v);
    }
    let b = slean_leanobj::abstract_::abstract_(&let_value_to_expr(pu, body.clone()), &xs);
    slean_leanobj::instantiate::instantiate_rev(&b, &LArray::from_vec(subst))
}

/// `mkKey params decls body`: the specialization's key (the expanded body abstracted over
/// `params`, beta-reduced by `Meta.transform (usedLetOnly := true)`, its universe parameters
/// normalized) and the universe parameters it uses.
fn mk_key(
    m: &mut CompilerM<'_>,
    params: &LArray<Param>,
    decls: &[CodeDecl],
    body: &LetValue,
) -> Result<(lean_types::lean::expr::Expr, List<Name>), Exception> {
    use crate::meta::transform::{Step, meta_done};
    let body = expand_code_decls(decls, body);
    let key = crate::compiler::lcnf::to_expr::lambda_over_params(params, &body);
    let key = run_meta(m.inner_mut(), |mm| {
        // `if e.isHeadBetaTarget then return .visit e.headBeta else return .continue`
        let mut pre = |_: &mut lean_types::monad::MetaM<'_>, e: &lean_types::lean::expr::Expr| {
            Ok(
                if crate::data::vocab::expr2::is_head_beta_target(e, false) {
                    Step::Visit(crate::data::vocab::expr2::head_beta(&e))
                } else {
                    Step::Continue(None)
                },
            )
        };
        crate::meta::transform::transform(mm, &key, &mut pre, &mut meta_done, true, false)
    })?;
    let (key, us) = crate::compiler::lcnf::level::norm_level_params(&key);
    Ok((key, List::from_vec(us)))
}

/// Startup code of `Lean.Compiler.LCNF.Specialize`.
pub mod startup {
    /// `builtin_initialize registerTraceClass `Compiler.specialize (inherited := true);
    /// registerTraceClass `Compiler.specialize.candidate; registerTraceClass
    /// `Compiler.specialize.step`: its `initFn`.
    #[lean_obj::lean_export(
        "_private.Lean.Compiler.LCNF.Specialize.0.Lean.Compiler.LCNF.initFn._@.Lean.Compiler.LCNF.Specialize.4224660852._hygCtx._hyg.2",
        io,
        boxed
    )]
    pub fn init_fn_trace_classes() -> Result<(), lean_types::init::system::io_error::Error> {
        let r = || {
            crate::core::rt::names::hygienic_private_name(
                &["Lean", "Compiler", "LCNF", "Specialize"],
                &["Lean", "Compiler", "LCNF", "initFn"],
                4224660852,
                2,
            )
        };
        for (c, inherited) in [
            (&["Compiler", "specialize"][..], true),
            (&["Compiler", "specialize", "candidate"][..], false),
            (&["Compiler", "specialize", "step"][..], false),
        ] {
            crate::data::util::trace::register_trace_class(
                lean_obj::Shared::new(crate::core::rt::names::name(c)).into_inner(),
                inherited,
                r(),
            )?;
        }
        Ok(())
    }
}

/// `builtin_initialize specCacheExt : SimplePersistentEnvExtension CacheEntry Cache`: its
/// `initFn`, every descriptor function a Rust closure over [`cache_entries::add_entry`].
pub mod spec_cache_ext_startup {
    use super::*;
    use lean_types::lean::compiler::lcnf::specialize::CacheEntry;
    use lean_types::lean::data::s_map::SMap;
    use lean_types::lean::env_extension::SimplePersistentEnvExtensionDescrApi;
    use slean_rt::containers::smap::SMapExt as _;

    type Cache = SMap<lean_types::lean::expr::Expr, Name>;

    fn add_entry(s: Cache, e: &lean_obj::Obj) -> Cache {
        cache_entries::add_entry(s, CacheEntry::from_obj(e.clone()))
    }

    /// The copies that the modules of an import have, by their `entries`: `mkStateFromImportedEntries addEntry {} es`.
    fn made_of(entries: &LArray<LArray<lean_obj::Obj>>) -> lean_obj::Obj {
        use lean_types::lean::data::s_map::SMapApi as _;
        crate::env::pack_read::build_each(entries.iter());
        let all = entries.iter().flat_map(|its| its.iter());
        let made = all.fold(Cache::empty(), add_entry);
        made.map1().as_obj().clone()
    }

    /// These, once somebody asks for one.
    struct Imported(lean_obj::Shared<LArray<LArray<lean_obj::Obj>>>);

    impl Imported {
        /// The state of an import. It's made at once where a module's entries lie in a file of its own: a program may free that, and then nobody reads there any more (spec 003 FR17).
        fn state(entries: LArray<LArray<lean_obj::Obj>>) -> Cache {
            if !crate::env::pack_read::are_of_packs(&entries) {
                return Cache::over(made_of(&entries));
            }
            let its = Imported(lean_obj::Shared::new(entries));
            Cache::over(lean_obj::later::later(
                None,
                slean_base::sync::Arc::new(its),
                false,
            ))
        }
    }

    impl lean_obj::later::Later for Imported {
        fn make(&self) -> (usize, LArray<lean_obj::Obj>) {
            use slean_rt::containers::hash_map::raw;
            let map = made_of(self.0.get());
            (raw::size(&map), raw::bucket_array(&map).clone())
        }

        fn made_of(&self) -> Option<&lean_obj::Obj> {
            Some(self.0.get().as_obj())
        }
    }

    /// The extension's `initFn`.
    #[lean_obj::lean_export(
        "_private.Lean.Compiler.LCNF.Specialize.0.Lean.Compiler.LCNF.Specialize.initFn._@.Lean.Compiler.LCNF.Specialize.2768337261._hygCtx._hyg.2",
        io,
        boxed
    )]
    pub fn init_fn_spec_cache_ext()
    -> Result<lean_obj::Obj, lean_types::init::system::io_error::Error> {
        use lean_obj::Obj;
        use lean_obj::closure::Closure;
        use lean_types::lean::compiler::lcnf::specialize::CacheEntryApi as _;
        use lean_types::lean::environment::{
            AsyncMode, AsyncModeApi as _, OLeanEntries, OLeanEntriesApi as _,
        };
        // `addEntryFn := addEntry`
        let add_entry_fn = Closure::from_fn(2, |mut args| {
            let e = args.pop().expect("two arguments");
            let s = Cache::from_obj(args.pop().expect("two arguments"));
            add_entry(s, &e).into_obj()
        });
        // `addImportedFn := fun es => (mkStateFromImportedEntries addEntry {} es).switch`
        let add_imported_fn = crate::env::env_extension::hands_on(1, |mut args| {
            Imported::state(LArray::from_obj(args.pop().expect("one argument"))).into_obj()
        });
        // `toArrayFn := fun es => es.toArray`
        let to_array_fn = Closure::from_fn(1, |mut args| {
            let es = List::<Obj>::from_obj(args.pop().expect("one argument"));
            LArray::from_vec(es.iter().cloned().collect()).into_obj()
        });
        // `exportEntriesFnEx? := some fun _ _ entries => { exported := #[], server := #[],
        // «private» := entries.toArray }`
        let export_ex = Closure::from_fn(3, |mut args| {
            let es = List::<Obj>::from_obj(args.pop().expect("three arguments"));
            // (Lean's: the first copy with each key)
            let leans = |e: &Obj| {
                let entry = CacheEntry::cast_ref(e);
                match Kept::of(entry.key()) {
                    None => Some(e.clone()),
                    Some(kept) => kept
                        .first
                        .then(|| CacheEntry::mk(kept.key, entry.decl_name().clone()).into_obj()),
                }
            };
            let private = LArray::from_vec(es.iter().filter_map(leans).collect()).into_obj();
            OLeanEntries::<Obj>::mk(
                LArray::<Obj>::new().into_obj(),
                LArray::<Obj>::new().into_obj(),
                private,
            )
            .into_obj()
        });
        // `replay? := some <| SimplePersistentEnvExtension.replayOfFilter (!·.contains ·.key) addEntry`:
        // the new entries not already in the state, and the state with them added.
        let replay = Closure::from_fn(3, |mut args| {
            let s = Cache::from_obj(args.pop().expect("three arguments"));
            let _new_state = args.pop();
            let new_entries = List::<Obj>::from_obj(args.pop().expect("three arguments"));
            let kept: Vec<Obj> = new_entries
                .iter()
                .filter(|e| {
                    let key = CacheEntry::cast_ref(e).key();
                    let there = |key: &lean_types::lean::expr::Expr| s.find(key).is_some();
                    !match Kept::of(key) {
                        None => there(key),
                        Some(kept) => there(&copies::by_call(&kept.key, &kept.call)),
                    }
                })
                .cloned()
                .collect();
            let mut s2 = s;
            for e in &kept {
                s2 = add_entry(s2, e);
            }
            lean_types::Prod::<Obj, Obj>::new(List::from_vec(kept).into_obj(), s2.into_obj())
                .into_obj()
        });
        let name = {
            let m = ["_private", "Lean", "Compiler", "LCNF", "Specialize"]
                .iter()
                .fold(Name::anonymous(), |p, s| Name::str(p, LString::new(s)));
            ["Lean", "Compiler", "LCNF", "Specialize", "specCacheExt"]
                .iter()
                .fold(Name::num(m, Nat::small(0)), |p, s| {
                    Name::str(p, LString::new(s))
                })
        };
        let descr =
            lean_types::lean::env_extension::SimplePersistentEnvExtensionDescr::<Obj, Obj>::mk(
                name,
                add_entry_fn.into_obj(),
                add_imported_fn.into_obj(),
                to_array_fn.into_obj(),
                lean_types::Option::some(export_ex.into_obj()),
                AsyncMode::sync(),
                lean_types::Option::some(replay.into_obj()),
                false,
            );
        // `Inhabited Cache`: `{}`.
        ::lean_obj::retype_result(
            crate::env::env_extension::register_simple_persistent_env_extension(
                &lean_types::init::prelude::Inhabited::<Obj>::from_obj(Cache::empty().into_obj()),
                descr,
            ),
        )
    }
}

/// This module's closed constants (spec 016): compiled Rust, each computed once, on first
/// use, and kept persistent.
pub mod lean_consts {
    use lean_obj::cst::{boxed, ctor, obj};
    lean_obj::import! {
        fn f_l_instmonadeio_redarg() -> lean_obj::Obj = "l_instMonadEIO___redArg";
        fn f_l_statereft_x27_instmonad_redarg(a0: lean_obj::Obj) -> lean_obj::Obj = "l_StateRefT_x27_instMonad___redArg";
        pap fn p_l_lean_compiler_lcnf_instmonadcompilerm_lam_0_boxed_0() -> lean_obj::closure::Closure = "l_Lean_Compiler_LCNF_instMonadCompilerM___lam__0___boxed" / 7;
        pap fn p_l_lean_compiler_lcnf_instmonadcompilerm_lam_1_boxed_0() -> lean_obj::closure::Closure = "l_Lean_Compiler_LCNF_instMonadCompilerM___lam__1___boxed" / 9;
        pap fn p_l_lean_core_instmonadcorem_lam_0_boxed_0() -> lean_obj::closure::Closure = "l_Lean_Core_instMonadCoreM___lam__0___boxed" / 5;
        pap fn p_l_lean_core_instmonadcorem_lam_1_boxed_0() -> lean_obj::closure::Closure = "l_Lean_Core_instMonadCoreM___lam__1___boxed" / 7;
        pap fn p_l_private_lean_compiler_lcnf_specialize_0_lean_compiler_lcnf_specialize_instmonadscopespecializem_lam_0_boxed_0() -> lean_obj::closure::Closure = "l___private_Lean_Compiler_LCNF_Specialize_0__Lean_Compiler_LCNF_Specialize_instMonadScopeSpecializeM___lam__0___boxed" / 8;
        pap fn p_l_private_lean_compiler_lcnf_specialize_0_lean_compiler_lcnf_specialize_instmonadscopespecializem_lam_1_boxed_0() -> lean_obj::closure::Closure = "l___private_Lean_Compiler_LCNF_Specialize_0__Lean_Compiler_LCNF_Specialize_instMonadScopeSpecializeM___lam__1___boxed" / 10;
        pap fn p_l_readert_bind_boxed_7(a0: lean_obj::Obj, a1: lean_obj::Obj, a2: lean_obj::Obj, a3: lean_obj::Obj, a4: lean_obj::Obj, a5: lean_obj::Obj, a6: lean_obj::Obj) -> lean_obj::closure::Closure = "l_ReaderT_bind___boxed" / 8;
        pap fn p_l_readert_instapplicativeofmonad_redarg_lam_1_1(a0: lean_obj::Obj) -> lean_obj::closure::Closure = "l_ReaderT_instApplicativeOfMonad___redArg___lam__1" / 6;
        pap fn p_l_readert_instapplicativeofmonad_redarg_lam_3_1(a0: lean_obj::Obj) -> lean_obj::closure::Closure = "l_ReaderT_instApplicativeOfMonad___redArg___lam__3" / 6;
        pap fn p_l_readert_instapplicativeofmonad_redarg_lam_4_1(a0: lean_obj::Obj) -> lean_obj::closure::Closure = "l_ReaderT_instApplicativeOfMonad___redArg___lam__4" / 6;
        pap fn p_l_readert_instfunctorofmonad_redarg_lam_0_1(a0: lean_obj::Obj) -> lean_obj::closure::Closure = "l_ReaderT_instFunctorOfMonad___redArg___lam__0" / 6;
        pap fn p_l_readert_instfunctorofmonad_redarg_lam_1_1(a0: lean_obj::Obj) -> lean_obj::closure::Closure = "l_ReaderT_instFunctorOfMonad___redArg___lam__1" / 6;
        pap fn p_l_readert_read_boxed_3(a0: lean_obj::Obj, a1: lean_obj::Obj, a2: lean_obj::Obj) -> lean_obj::closure::Closure = "l_ReaderT_read___boxed" / 4;
    }
    lean_obj::lean_const! { #[lean_obj::lean_export("_private.Lean.Compiler.LCNF.Specialize.0.Lean.Compiler.LCNF.Specialize.instMonadScopeSpecializeM", module = "Lean.Compiler.LCNF.Specialize")] pub c_l_private_lean_compiler_lcnf_specialize_0_lean_compiler_lcnf_specialize_instmonadscopespecializem "_private.Lean.Compiler.LCNF.Specialize.0.Lean.Compiler.LCNF.Specialize.instMonadScopeSpecializeM" = {
        let v1903_x_1 = f_l_instmonadeio_redarg();
        let x_1 = f_l_statereft_x27_instmonad_redarg(v1903_x_1.clone());
        let x_2 = x_1.ctor().expect("a constructor object").field(0).clone();
        let x_3 = x_2.ctor().expect("a constructor object").field(0).clone();
        let x_4 = x_2.ctor().expect("a constructor object").field(2).clone();
        let x_5 = x_2.ctor().expect("a constructor object").field(3).clone();
        let x_6 = x_2.ctor().expect("a constructor object").field(4).clone();
        let x_7 = obj(p_l_lean_core_instmonadcorem_lam_0_boxed_0());
        let x_8 = obj(p_l_lean_core_instmonadcorem_lam_1_boxed_0());
        let x_9 = obj(p_l_readert_instfunctorofmonad_redarg_lam_0_1(x_3.clone()));
        let x_10 = obj(p_l_readert_instfunctorofmonad_redarg_lam_1_1(x_3.clone()));
        let x_11 = ctor(0, [x_9.clone(), x_10.clone()], 0).finish();
        let x_12 = obj(p_l_readert_instapplicativeofmonad_redarg_lam_1_1(x_6.clone()));
        let x_13 = obj(p_l_readert_instapplicativeofmonad_redarg_lam_3_1(x_5.clone()));
        let x_14 = obj(p_l_readert_instapplicativeofmonad_redarg_lam_4_1(x_4.clone()));
        let x_15 = ctor(0, [x_11.clone(), x_7.clone(), x_14.clone(), x_13.clone(), x_12.clone()], 0).finish();
        let x_16 = ctor(0, [x_15.clone(), x_8.clone()], 0).finish();
        let x_17 = f_l_statereft_x27_instmonad_redarg(x_16.clone());
        let x_18 = x_17.ctor().expect("a constructor object").field(0).clone();
        let _x_19 = boxed(0);
        let x_21 = x_18.ctor().expect("a constructor object").field(0).clone();
        let x_22 = x_18.ctor().expect("a constructor object").field(2).clone();
        let x_23 = x_18.ctor().expect("a constructor object").field(3).clone();
        let x_24 = x_18.ctor().expect("a constructor object").field(4).clone();
        let _x_25 = boxed(0);
        let x_27 = obj(p_l_private_lean_compiler_lcnf_specialize_0_lean_compiler_lcnf_specialize_instmonadscopespecializem_lam_0_boxed_0());
        let x_28 = obj(p_l_private_lean_compiler_lcnf_specialize_0_lean_compiler_lcnf_specialize_instmonadscopespecializem_lam_1_boxed_0());
        let x_29 = obj(p_l_lean_compiler_lcnf_instmonadcompilerm_lam_0_boxed_0());
        let x_30 = obj(p_l_lean_compiler_lcnf_instmonadcompilerm_lam_1_boxed_0());
        let x_31 = obj(p_l_readert_instfunctorofmonad_redarg_lam_0_1(x_21.clone()));
        let x_32 = obj(p_l_readert_instfunctorofmonad_redarg_lam_1_1(x_21.clone()));
        let x_33 = ctor(0, [x_31.clone(), x_32.clone()], 0).finish();
        let x_34 = obj(p_l_readert_instapplicativeofmonad_redarg_lam_1_1(x_24.clone()));
        let x_35 = obj(p_l_readert_instapplicativeofmonad_redarg_lam_3_1(x_23.clone()));
        let x_36 = obj(p_l_readert_instapplicativeofmonad_redarg_lam_4_1(x_22.clone()));
        let x_44 = ctor(0, [x_33.clone(), x_29.clone(), x_36.clone(), x_35.clone(), x_34.clone()], 0).finish();
        let x_37 = x_44.clone();
        let x_43 = ctor(0, [x_37.clone(), x_30.clone()], 0).finish();
        let x_38 = x_43.clone();
        let x_39 = f_l_statereft_x27_instmonad_redarg(x_38.clone());
        let x_40 = obj(p_l_readert_read_boxed_3(boxed(0), boxed(0), x_39.clone()));
        let x_41 = obj(p_l_readert_bind_boxed_7(boxed(0), boxed(0), x_39.clone(), boxed(0), boxed(0), x_40.clone(), x_27.clone()));
        ctor(0, [x_41.clone(), x_28.clone()], 0).finish()
    } }
}
