//! Port of `Lean.Compiler.LCNF.InferBorrow` (`src/Lean/Compiler/LCNF/InferBorrow.lean`): borrow
//! annotations of an SCC's parameters by dataflow (owned variables propagate). The `ParamMap`
//! crossing from `infer` to `apply` is Lean's (built with its compiled `insert`/`erase`, so its
//! iteration order is Lean's); the analysis' sets are Rust data (spec 023 FR71).

use crate::compiler::lcnf::impure::lcnf_m::{
    CompilerTrace, code_update_alts, code_update_cont, code_update_jp, expr_is_possible_ref,
    expr_is_scalar, fun_decl_update, get_binder_name, map_alts_code, param_update_borrow,
};
use crate::compiler::to_ir_type::name1;
use crate::compiler_ir::compiler::export_attr::is_export;
use lean_obj::{LArray, Obj, Value};
use lean_types::init::prelude::{Name, NameView};
use lean_types::lean::compiler::lcnf::basic::{
    Arg, ArgView, Code, CodeView, Decl, DeclApi, DeclValue, DeclValueView, FunDeclApi, LetValue,
    LetValueView, Param, ParamApi, SignatureApi,
};
use lean_types::lean::compiler::lcnf::infer_borrow::{Key, KeyApi, KeyView, ParamMap, ParamMapApi};
use lean_types::lean::exception::Exception;
use lean_types::lean::expr::FVarId;
use lean_types::monad::CompilerM;
use lean_types::prelude::*;
use rustc_hash::{FxHashMap as HashMap, FxHashSet as HashSet};

type Res<T> = Result<T, Exception>;

crate::static_name! {
    COMPILER_INFER_BORROW = "Compiler.inferBorrow";
}

/// `ParamMap.Key`, Rust side.
#[derive(Clone, PartialEq, Eq, Hash)]
enum RKey {
    Decl(Name),
    Jp(Name, FVarId),
}

impl RKey {
    fn to_lean(&self) -> Key {
        match self {
            RKey::Decl(n) => Key::decl(n.clone()),
            RKey::Jp(n, j) => Key::jp(n.clone(), j.clone()),
        }
    }
    fn of_lean(k: &Key) -> RKey {
        match k.view() {
            KeyView::Decl { name } => RKey::Decl(name.clone()),
            KeyView::Jp { name, jp_id } => RKey::Jp(name.clone(), jp_id.clone()),
            KeyView::_Phantom(..) => unreachable!(),
        }
    }
}

/// The `ParamMap`: Lean's object (kept only when an external caller asks for it or tracing needs
/// its initial fold order) and a Rust index of its entries (spec 023 FR71).
struct PMap {
    lean: Option<ParamMap>,
    index: HashMap<RKey, LArray<Param>>,
    annotated_borrows: HashSet<FVarId>,
}

impl PMap {
    fn insert(&mut self, k: RKey, ps: LArray<Param>) {
        if let Some(lean) = self.lean.take() {
            self.lean = Some(param_map_insert(lean, k.to_lean(), ps.clone()));
        }
        self.index.insert(k, ps);
    }
    fn erase(&mut self, k: &RKey) {
        if let Some(lean) = self.lean.take() {
            self.lean = Some(param_map_erase(lean, k.to_lean()));
        }
        self.index.remove(k);
    }
}

/// `Key`'s derived `BEq` and `Hashable` instances, as `Std.HashMap`'s operations receive them.
fn with_key_ops<T>(f: impl FnOnce(&slean_rt::containers::key::Instances<'_>) -> T) -> T {
    let beq = crate::lean_globals::lean::compiler::lcnf::infer_borrow::INST_B_EQ_KEY
        .get()
        .as_obj()
        .clone();
    let hash = crate::lean_globals::lean::compiler::lcnf::infer_borrow::INST_HASHABLE_KEY
        .get()
        .as_obj()
        .clone();
    f(&slean_rt::containers::key::Instances {
        beq: &beq,
        hash: &hash,
    })
}

/// `ParamMap.insert pm k ps` (private, `@[inline]`): `{ pm with map := pm.map.insert k ps }`. The
/// fields leave the structure first, as Lean's compiled code resets it: a structure nothing else
/// holds then leaves its map unique, and the insert updates it in place. Inserting into the map
/// while the structure still held it copied the whole bucket array per insert, quadratic in an
/// SCC's declarations (a 1,000-entry list literal makes 3,001 after `extractClosed`).
#[lean_obj::lean_export(
    "_private.Lean.Compiler.LCNF.InferBorrow.0.Lean.Compiler.LCNF.ParamMap.insert"
)]
pub fn param_map_insert(pm: ParamMap, k: Key, ps: LArray<Param>) -> ParamMap {
    let (map, annotated) = (pm.map().as_obj().clone(), pm.annotated_borrows().clone());
    drop(pm);
    let map = with_key_ops(|ops| {
        slean_rt::containers::hash_map::raw::insert(ops, map, k.into_obj(), ps.into_obj(), true)
    });
    ParamMap::mk(lean_obj::Lean::from_obj(map), annotated)
}

/// `ParamMap.erase pm k` (private, `@[inline]`): `{ pm with map := pm.map.erase k }`, in place as
/// [`param_map_insert`] is.
#[lean_obj::lean_export(
    "_private.Lean.Compiler.LCNF.InferBorrow.0.Lean.Compiler.LCNF.ParamMap.erase"
)]
pub fn param_map_erase(pm: ParamMap, k: Key) -> ParamMap {
    let (map, annotated) = (pm.map().as_obj().clone(), pm.annotated_borrows().clone());
    drop(pm);
    let map = with_key_ops(|ops| slean_rt::containers::hash_map::raw::erase(ops, map, k.as_obj()));
    ParamMap::mk(lean_obj::Lean::from_obj(map), annotated)
}

/// `mkInitParamMap.initParams`.
fn init_params(ps: &LArray<Param>) -> LArray<Param> {
    LArray::from_vec(
        ps.iter()
            .map(|p| p.clone().with_borrow(expr_is_possible_ref(p.r#type())))
            .collect(),
    )
}

/// `Lean.Compiler.LCNF.mkInitParamMap`.
fn mk_init_param_map(m: &mut CompilerM<'_>, decls: &LArray<Decl>, keep_lean: bool) -> PMap {
    let lean = keep_lean.then(|| {
        let empty: lean_types::lean_std::data::hash_map::basic::HashMap<Key, LArray<Param>> =
            lean_obj::Lean::from_obj(slean_rt::containers::hash_map::raw::empty(8));
        let empty_set: lean_types::lean_std::data::hash_set::basic::HashSet<FVarId> =
            slean_rt::containers::hash_set::HashSetExt::empty();
        ParamMap::mk(empty, empty_set)
    });
    let mut pm = PMap {
        lean,
        index: HashMap::default(),
        annotated_borrows: HashSet::default(),
    };
    for decl in decls.iter() {
        let DeclValueView::Code { code } = decl.value().view() else {
            continue;
        };
        let sig = decl.to_signature();
        let exported = is_export(
            crate::core::rt::core_m::CoreOps::env(m.inner()),
            sig.name().clone(),
        );
        let ps = if exported {
            LArray::from_vec(
                sig.params()
                    .iter()
                    .map(|p| p.clone().with_borrow(false))
                    .collect(),
            )
        } else {
            init_params(sig.params())
        };
        pm.insert(RKey::Decl(sig.name().clone()), ps);
        for p in sig.params().iter() {
            if p.borrow() {
                pm.annotated_borrows.insert(p.fvar_id().clone());
            }
        }
        init_go_code(&mut pm, sig.name(), code);
    }
    pm
}

/// `mkInitParamMap.goCode`.
fn init_go_code(pm: &mut PMap, decl_name: &Name, code: &Code) {
    let mut code = code;
    loop {
        match code.view() {
            CodeView::Jp { decl, k } => {
                pm.insert(
                    RKey::Jp(decl_name.clone(), decl.fvar_id().clone()),
                    init_params(decl.params()),
                );
                for p in decl.params().iter() {
                    if p.borrow() {
                        pm.annotated_borrows.insert(p.fvar_id().clone());
                    }
                }
                init_go_code(pm, decl_name, decl.value());
                code = k;
            }
            CodeView::Cases { cases } => {
                for alt in cases.view().alts.iter() {
                    init_go_code(
                        pm,
                        decl_name,
                        crate::compiler::lcnf::impure::emit_util::alt_code(alt),
                    );
                }
                return;
            }
            CodeView::Let { k, .. } | CodeView::Uset { k, .. } | CodeView::Sset { k, .. } => {
                code = k
            }
            _ => return,
        }
    }
}

/// `Lean.Compiler.LCNF.OwnReason`, borrowed so hitting an already-owned variable clones nothing.
#[derive(Clone, Copy)]
enum Reason<'a> {
    ResetReuse(&'a FVarId),
    ConstructorResult(&'a FVarId),
    ConstructorArg(&'a FVarId),
    ForwardProjectionProp(&'a FVarId),
    BackwardProjectionProp(&'a FVarId),
    FunctionCallResult(&'a FVarId),
    /// v4.37's `literalResult`: a literal allocated at run time (a string, or a `Nat` past `2^31 - 1`).
    LiteralResult(&'a FVarId),
    FunctionCallArg(&'a FVarId),
    FvarCall(&'a FVarId),
    PartialApplication(&'a FVarId),
    TailCallPreservation(&'a Name),
    JpArgPropagation(&'a FVarId),
    JpTailCallPreservation(&'a FVarId),
    OwnedAnnotation,
}

/// v4.37's `LitValue.isPossibleRef` (src/Lean/Compiler/LCNF/Basic.lean): a string, or a `Nat` past
/// `2^31 - 1` (`Nat.isPossibleRef`), which are allocated at run time.
fn lit_value_is_possible_ref(v: &lean_types::lean::compiler::lcnf::basic::LitValue) -> bool {
    use lean_types::lean::compiler::lcnf::basic::LitValueView;
    match v.view() {
        LitValueView::Str { .. } => true,
        LitValueView::Nat { val } => *val > lean_obj::Nat::from_u64((1 << 31) - 1),
        _ => false,
    }
}

/// `PP.run (PP.ppFVar fvarId)`: the binder name, else (`try .. catch _`) the variable's name.
fn pp_fvar(m: &mut CompilerM<'_>, f: &FVarId) -> Res<String> {
    let n = lean_obj::except::try_catch(m, |m| get_binder_name(m, f), |_, _| Ok(f.name().clone()))?;
    Ok(crate::compiler_ir::compiler::old::name_to_string(&n))
}

impl Reason<'_> {
    /// `OwnReason.toString`.
    fn to_string(&self, m: &mut CompilerM<'_>) -> Res<String> {
        use Reason::*;
        Ok(match self {
            ResetReuse(f) => format!("used in reset reuse {}", pp_fvar(m, f)?),
            ConstructorResult(f) => format!("result of ctor call {}", pp_fvar(m, f)?),
            ConstructorArg(f) => format!("argument to constructor call {}", pp_fvar(m, f)?),
            ForwardProjectionProp(f) => format!("fwd projection propagation {}", pp_fvar(m, f)?),
            BackwardProjectionProp(f) => format!("bkwd projection propagation {}", pp_fvar(m, f)?),
            FunctionCallResult(f) => format!("result of function call {}", pp_fvar(m, f)?),
            LiteralResult(f) => format!("allocated literal {}", pp_fvar(m, f)?),
            FunctionCallArg(f) => format!("owned function argument {}", pp_fvar(m, f)?),
            FvarCall(f) => format!("argument to closure call {}", pp_fvar(m, f)?),
            PartialApplication(f) => format!("argument to pap {}", pp_fvar(m, f)?),
            TailCallPreservation(n) => format!(
                "tail call preservation of {}",
                crate::compiler_ir::compiler::old::name_to_string(n)
            ),
            JpArgPropagation(f) => format!("backward propagation from JP {}", pp_fvar(m, f)?),
            JpTailCallPreservation(f) => format!("JP tail call preservation {}", pp_fvar(m, f)?),
            OwnedAnnotation => "Annotated as owned".to_string(),
        })
    }

    /// `OwnReason.isForced`.
    fn is_forced(&self) -> bool {
        use Reason::*;
        !matches!(
            self,
            ConstructorArg(_)
                | FunctionCallArg(_)
                | FvarCall(_)
                | PartialApplication(_)
                | JpArgPropagation(_)
                | ForwardProjectionProp(_)
                | BackwardProjectionProp(_)
        )
    }
}

/// `InferM`'s context and state.
struct Infer {
    decls: LArray<Decl>,
    curr_decl: Name,
    param_set: HashSet<FVarId>,
    param_stack: Vec<FVarId>,
    owned: HashSet<FVarId>,
    modified: bool,
    tracing: bool,
    pm: PMap,
}

fn is_array_fn(n: &Name, f: &str) -> bool {
    matches!(n.view(), NameView::Str { pre, str } if str.as_str() == f && name1(pre) == Some("Array"))
}

fn arg_at(args: &LArray<Arg>, i: usize) -> Option<&FVarId> {
    match args.get(i) {
        Some(a) => match a.view() {
            ArgView::Fvar { fvar_id } => Some(fvar_id),
            _ => None,
        },
        None => {
            let _ = crate::compiler_ir::array_get_bang_out_of_bounds(Arg::erased());
            None
        }
    }
}

impl Infer {
    /// `infer.ownFVar`.
    #[inline]
    fn own_fvar(&mut self, m: &mut CompilerM<'_>, f: &FVarId, reason: Reason<'_>) -> Res<()> {
        if self.owned.contains(f) {
            return Ok(());
        }
        self.own_fvar_core(m, f, reason)
    }

    #[cold]
    fn own_fvar_core(&mut self, m: &mut CompilerM<'_>, f: &FVarId, reason: Reason<'_>) -> Res<()> {
        let blocked = !reason.is_forced() && self.pm.annotated_borrows.contains(f);
        if self.tracing {
            let msg = if blocked {
                format!(
                    "user annotation blocked owning {}: {}",
                    pp_fvar(m, f)?,
                    reason.to_string(m)?
                )
            } else {
                format!("own {}: {}", pp_fvar(m, f)?, reason.to_string(m)?)
            };
            crate::core::rt::trace::add_trace(
                &mut CompilerTrace(m),
                COMPILER_INFER_BORROW.get(),
                crate::core::rt::message::of_str(&msg),
            )?;
        }
        if !blocked {
            self.owned.insert(f.clone());
            self.modified = true;
        }
        Ok(())
    }

    #[inline]
    fn own_arg(&mut self, m: &mut CompilerM<'_>, reason: Reason<'_>, a: &Arg) -> Res<()> {
        if let ArgView::Fvar { fvar_id } = a.view() {
            self.own_fvar(m, fvar_id, reason)?;
        }
        Ok(())
    }

    /// `infer.updateParamMap`.
    fn update_param_map(&mut self, k: RKey) {
        if self.pm.lean.is_some() {
            if let Some(ps) = self.pm.index.get(&k).cloned() {
                self.pm.erase(&k);
                let ps: Vec<Param> = ps
                    .iter()
                    .map(|p| {
                        if p.borrow() && self.owned.contains(p.fvar_id()) {
                            self.modified = true;
                            p.clone().with_borrow(false)
                        } else {
                            p.clone()
                        }
                    })
                    .collect();
                self.pm.insert(k, LArray::from_vec(ps));
            }
            return;
        }
        let Some(ps) = self.pm.index.get(&k) else {
            return;
        };
        if !ps
            .iter()
            .any(|p| p.borrow() && self.owned.contains(p.fvar_id()))
        {
            return;
        }
        self.modified = true;
        let updated: Vec<Param> = ps
            .iter()
            .map(|p| {
                if p.borrow() && self.owned.contains(p.fvar_id()) {
                    p.clone().with_borrow(false)
                } else {
                    p.clone()
                }
            })
            .collect();
        self.pm.index.insert(k, LArray::from_vec(updated));
    }

    /// `infer.getParamInfo`.
    fn get_param_info(&mut self, m: &mut CompilerM<'_>, k: &RKey) -> Res<LArray<Param>> {
        if let Some(ps) = self.pm.index.get(k) {
            return Ok(ps.clone());
        }
        let RKey::Decl(f) = k else {
            return Ok(LArray::new());
        };
        match crate::compiler::lcnf::phase_ext::get_impure_signature(m.inner_mut(), f.clone())?
            .get()
        {
            Some(sig) => Ok(sig.params().clone()),
            None => {
                let msg = crate::m!("Failed to find LCNF signature for ", f.clone());
                crate::core::rt::monad_env::throw_error(
                    &mut crate::compiler::lcnf::impure::lcnf_m::CompilerTrace(m),
                    msg,
                )
            }
        }
    }

    /// `infer.ownArgsUsingParams`.
    fn own_args_using_params(
        &mut self,
        m: &mut CompilerM<'_>,
        args: &LArray<Arg>,
        ps: &LArray<Param>,
        reason: Reason<'_>,
    ) -> Res<()> {
        for (i, a) in args.iter().enumerate() {
            if let Some(p) = ps.get(i) {
                if !(p.borrow() || expr_is_scalar(p.r#type())) {
                    self.own_arg(m, reason, a)?;
                }
            } else {
                let p = crate::compiler_ir::array_get_bang_out_of_bounds(Param::from_obj(
                    Obj::boxed(0),
                ));
                if !(p.borrow() || expr_is_scalar(p.r#type())) {
                    self.own_arg(m, reason, a)?;
                }
            }
        }
        Ok(())
    }

    /// `infer.ownParamsUsingArgs`.
    fn own_params_using_args(
        &mut self,
        m: &mut CompilerM<'_>,
        args: &LArray<Arg>,
        ps: &LArray<Param>,
        reason: Reason<'_>,
    ) -> Res<()> {
        for (i, a) in args.iter().enumerate() {
            let p_opt = ps.get(i);
            if p_opt.is_none() {
                let p = crate::compiler_ir::array_get_bang_out_of_bounds(Param::from_obj(
                    Obj::boxed(0),
                ));
                if let ArgView::Fvar { fvar_id } = a.view() {
                    if self.owned.contains(fvar_id) {
                        self.own_fvar(m, p.fvar_id(), reason)?;
                    }
                }
                continue;
            }
            if let ArgView::Fvar { fvar_id } = a.view() {
                if self.owned.contains(fvar_id) {
                    let p = p_opt.expect("checked above");
                    self.own_fvar(m, p.fvar_id(), reason)?;
                }
            }
        }
        Ok(())
    }

    /// `infer.ownArgsIfParam`.
    fn own_args_if_param(
        &mut self,
        m: &mut CompilerM<'_>,
        z: &FVarId,
        args: &LArray<Arg>,
    ) -> Res<()> {
        for a in args.iter() {
            if let ArgView::Fvar { fvar_id } = a.view() {
                if self.param_set.contains(fvar_id) {
                    self.own_fvar(m, fvar_id, Reason::ConstructorArg(z))?;
                }
            }
        }
        Ok(())
    }

    /// `infer.collectLetValue`.
    fn collect_let_value(&mut self, m: &mut CompilerM<'_>, z: &FVarId, v: &LetValue) -> Res<()> {
        match v.view() {
            LetValueView::Reset { var, .. } => {
                self.own_fvar(m, z, Reason::ResetReuse(z))?;
                self.own_fvar(m, var, Reason::ResetReuse(z))?;
            }
            LetValueView::Reuse { var, args, .. } => {
                self.own_fvar(m, z, Reason::ResetReuse(z))?;
                self.own_fvar(m, var, Reason::ResetReuse(z))?;
                self.own_args_if_param(m, z, args)?;
            }
            LetValueView::Oproj { var, .. } => {
                if self.owned.contains(var) {
                    self.own_fvar(m, z, Reason::ForwardProjectionProp(z))?;
                }
                if self.owned.contains(z) {
                    self.own_fvar(m, var, Reason::BackwardProjectionProp(z))?;
                }
            }
            LetValueView::Fap { r#fn, args }
                if is_array_fn(r#fn, "getInternal") || is_array_fn(r#fn, "uget") =>
            {
                if let Some(p) = arg_at(args, 1) {
                    if self.owned.contains(p) {
                        self.own_fvar(m, z, Reason::ForwardProjectionProp(z))?;
                    }
                }
            }
            LetValueView::Fap { r#fn, args } if is_array_fn(r#fn, "get!Internal") => {
                for i in [1, 2] {
                    if let Some(p) = arg_at(args, i) {
                        if self.owned.contains(p) {
                            self.own_fvar(m, z, Reason::ForwardProjectionProp(z))?;
                        }
                    }
                }
            }
            LetValueView::Fap { r#fn, args } => {
                if !args.is_empty() {
                    let ps = self.get_param_info(m, &RKey::Decl(r#fn.clone()))?;
                    self.own_fvar(m, z, Reason::FunctionCallResult(z))?;
                    self.own_args_using_params(m, args, &ps, Reason::FunctionCallArg(z))?;
                }
            }
            LetValueView::Ctor { i, args } => {
                let iv = i.view();
                if !(iv.size.is_zero() && iv.usize.is_zero() && iv.ssize.is_zero()) {
                    self.own_fvar(m, z, Reason::ConstructorResult(z))?;
                    self.own_args_if_param(m, z, args)?;
                }
            }
            LetValueView::Fvar { fvar_id, args } => {
                self.own_fvar(m, z, Reason::FunctionCallResult(z))?;
                self.own_fvar(m, fvar_id, Reason::FvarCall(z))?;
                for a in args.iter() {
                    self.own_arg(m, Reason::FvarCall(z), a)?;
                }
            }
            LetValueView::Pap { args, .. } => {
                self.own_fvar(m, z, Reason::FunctionCallResult(z))?;
                for a in args.iter() {
                    self.own_arg(m, Reason::PartialApplication(z), a)?;
                }
            }
            _ => {}
        }
        Ok(())
    }

    /// `infer.collectCode`.
    fn collect_code(&mut self, m: &mut CompilerM<'_>, code: &Code) -> Res<()> {
        match code.view() {
            CodeView::Jp { decl, k } => {
                let mark = self.with_params(decl.params());
                let r = self.collect_code(m, decl.value());
                self.drop_params(mark);
                r?;
                self.update_param_map(RKey::Jp(self.curr_decl.clone(), decl.fvar_id().clone()));
                self.collect_code(m, k)
            }
            CodeView::Let { decl, k } => {
                self.collect_code(m, k)?;
                self.collect_let_value(m, decl.fvar_id(), decl.value())?;
                // `preserveTailCall`.
                if let (LetValueView::Fap { r#fn, args }, CodeView::Return { fvar_id: ret }) =
                    (decl.value().view(), k.view())
                {
                    if &self.curr_decl == r#fn && decl.fvar_id() == ret {
                        let ps = self.get_param_info(m, &RKey::Decl(r#fn.clone()))?;
                        self.own_params_using_args(
                            m,
                            args,
                            &ps,
                            Reason::TailCallPreservation(r#fn),
                        )?;
                    }
                }
                Ok(())
            }
            CodeView::Jmp { fvar_id, args } => {
                let ps =
                    self.get_param_info(m, &RKey::Jp(self.curr_decl.clone(), fvar_id.clone()))?;
                self.own_args_using_params(m, args, &ps, Reason::JpArgPropagation(fvar_id))?;
                self.own_params_using_args(m, args, &ps, Reason::JpTailCallPreservation(fvar_id))
            }
            CodeView::Cases { cases } => {
                for alt in cases.view().alts.iter() {
                    self.collect_code(m, crate::compiler::lcnf::impure::emit_util::alt_code(alt))?;
                }
                Ok(())
            }
            CodeView::Uset { k, .. } | CodeView::Sset { k, .. } => self.collect_code(m, k),
            _ => Ok(()),
        }
    }

    /// `withParams` (the `MonadScope` of `InferM`): the parameters newly in scope, recorded on the
    /// reusable trail stack.
    #[inline]
    fn with_params(&mut self, ps: &LArray<Param>) -> usize {
        let mark = self.param_stack.len();
        for p in ps.iter() {
            let f = p.fvar_id();
            if self.param_set.insert(f.clone()) {
                self.param_stack.push(f.clone());
            }
        }
        mark
    }

    #[inline]
    fn drop_params(&mut self, mark: usize) {
        for f in self.param_stack.drain(mark..) {
            self.param_set.remove(&f);
        }
    }

    /// `infer.collectDecl`.
    fn collect_decl(&mut self, m: &mut CompilerM<'_>, decl: &Decl) -> Res<()> {
        let DeclValueView::Code { code } = decl.value().view() else {
            return Ok(());
        };
        let sig = decl.to_signature();
        let mark = self.with_params(sig.params());
        let saved = std::mem::replace(&mut self.curr_decl, sig.name().clone());
        let r = self.collect_code(m, code);
        if r.is_ok() {
            self.update_param_map(RKey::Decl(sig.name().clone()));
        }
        self.curr_decl = saved;
        self.drop_params(mark);
        r
    }
}

/// Core borrow inference returning `PMap` (with `pm.lean` populated only when `keep_lean` is true).
fn infer_core(m: &mut CompilerM<'_>, decls: LArray<Decl>, keep_lean: bool) -> Res<PMap> {
    let tracing =
        crate::core::rt::trace::is_tracing_enabled_for(m.inner(), COMPILER_INFER_BORROW.get());
    let keep_lean_init = keep_lean || tracing;
    let pm = mk_init_param_map(m, &decls, keep_lean_init);
    let mut s = Infer {
        decls,
        curr_decl: Name::anonymous(),
        param_set: HashSet::default(),
        param_stack: Vec::new(),
        owned: HashSet::default(),
        modified: false,
        tracing,
        pm,
    };
    // `go`: the parameters already owned by annotation, in Lean's map order when tracing or
    // keeping the Lean map.
    if let Some(lean) = &s.pm.lean {
        let entries: Vec<LArray<Param>> = slean_rt::containers::hash_map::raw::fold(
            lean.map().as_obj(),
            Vec::new(),
            |mut acc, _, v| {
                acc.push(LArray::<Param>::cast_ref(v).clone());
                acc
            },
        );
        for ps in entries {
            for p in ps.iter() {
                if !p.borrow() && expr_is_possible_ref(p.r#type()) {
                    s.own_fvar(m, p.fvar_id(), Reason::OwnedAnnotation)?;
                }
            }
        }
        if !keep_lean {
            // Lean map was only needed for initial trace order; drop it before the fixpoint.
            s.pm.lean = None;
        }
    } else {
        let entries: Vec<LArray<Param>> = s.pm.index.values().cloned().collect();
        for ps in entries {
            for p in ps.iter() {
                if !p.borrow() && expr_is_possible_ref(p.r#type()) {
                    s.own_fvar(m, p.fvar_id(), Reason::OwnedAnnotation)?;
                }
            }
        }
    }
    s.modified = false;
    loop {
        for d in s.decls.clone().iter() {
            s.collect_decl(m, d)?;
        }
        if !s.modified {
            break;
        }
        s.modified = false;
    }
    Ok(s.pm)
}

/// `Lean.Compiler.LCNF.infer`: the parameter map of the SCC `decls`.
#[lean_obj::lean_export(
    "_private.Lean.Compiler.LCNF.InferBorrow.0.Lean.Compiler.LCNF.infer",
    boxed
)]
pub fn infer(m: &mut CompilerM<'_>, decls: LArray<Decl>) -> Res<ParamMap> {
    Ok(infer_core(m, decls, true)?
        .lean
        .expect("infer_core(keep_lean=true) builds lean ParamMap"))
}

/// Apply inferred borrow annotations from a Rust index directly (spec 023 FR71).
fn apply_index(
    m: &mut CompilerM<'_>,
    decls: LArray<Decl>,
    index: &HashMap<RKey, LArray<Param>>,
) -> Res<LArray<Decl>> {
    let get = |k: &RKey| {
        index
            .get(k)
            .cloned()
            .unwrap_or_else(|| crate::compiler_ir::hash_map_get_bang_missing(LArray::new()))
    };
    let mut out = Vec::with_capacity(decls.len());
    for decl in decls.iter() {
        let DeclValueView::Code { code } = decl.value().view() else {
            out.push(decl.clone());
            continue;
        };
        let sig = decl.to_signature().clone();
        let code = apply_go(m, &get, sig.name(), code)?;
        let ps = update_params(m, sig.params(), &get(&RKey::Decl(sig.name().clone())));
        out.push(
            decl.clone()
                .with_value(DeclValue::code(code))
                .with_to_signature(sig.with_params(ps)),
        );
    }
    Ok(LArray::from_vec(out))
}

/// `Lean.Compiler.LCNF.apply`: the inferred borrow flags applied to the SCC.
#[lean_obj::lean_export(
    "_private.Lean.Compiler.LCNF.InferBorrow.0.Lean.Compiler.LCNF.apply",
    boxed
)]
pub fn apply(m: &mut CompilerM<'_>, decls: LArray<Decl>, map: ParamMap) -> Res<LArray<Decl>> {
    let index: HashMap<RKey, LArray<Param>> = slean_rt::containers::hash_map::raw::fold(
        map.map().as_obj(),
        HashMap::default(),
        |mut acc, k, v| {
            acc.insert(
                RKey::of_lean(Key::cast_ref(k)),
                LArray::<Param>::cast_ref(v).clone(),
            );
            acc
        },
    );
    apply_index(m, decls, &index)
}

/// `apply.updateParams` (zipped: the shorter length).
fn update_params(
    m: &mut CompilerM<'_>,
    ps: &LArray<Param>,
    borrows: &LArray<Param>,
) -> LArray<Param> {
    LArray::from_vec(
        ps.iter()
            .zip(borrows.iter())
            .map(|(p, b)| param_update_borrow(m, p, b.borrow()))
            .collect(),
    )
}

/// `apply.go`.
fn apply_go(
    m: &mut CompilerM<'_>,
    get: &impl Fn(&RKey) -> LArray<Param>,
    decl_name: &Name,
    code: &Code,
) -> Res<Code> {
    match code.view() {
        CodeView::Jp { decl, k } => {
            let ps = update_params(
                m,
                decl.params(),
                &get(&RKey::Jp(decl_name.clone(), decl.fvar_id().clone())),
            );
            let v = apply_go(m, get, decl_name, decl.value())?;
            let d = fun_decl_update(m, decl, decl.r#type().clone(), ps, v);
            let k = apply_go(m, get, decl_name, k)?;
            Ok(code_update_jp(code, d, k))
        }
        CodeView::Cases { cases } => {
            let alts = map_alts_code(m, cases.view().alts, |m, c| apply_go(m, get, decl_name, c))?;
            Ok(code_update_alts(code, alts))
        }
        CodeView::Let { k, .. } | CodeView::Uset { k, .. } | CodeView::Sset { k, .. } => {
            let k = apply_go(m, get, decl_name, k)?;
            Ok(code_update_cont(code, k))
        }
        _ => Ok(code.clone()),
    }
}

/// `builtin_initialize registerTraceClass `Compiler.inferBorrow (inherited := true)`: its `initFn`.
#[lean_obj::lean_export(
    "_private.Lean.Compiler.LCNF.InferBorrow.0.Lean.Compiler.LCNF.initFn._@.Lean.Compiler.LCNF.InferBorrow.419080822._hygCtx._hyg.2",
    io,
    boxed,
    types(ret = "()")
)]
pub fn init_fn() -> Result<lean_obj::Obj, lean_types::init::system::io_error::Error> {
    crate::core::rt::trace::register_trace_classes(
        &[("Compiler.inferBorrow", true)],
        crate::core::rt::names::hygienic_private_name(
            &["Lean", "Compiler", "LCNF", "InferBorrow"],
            &["Lean", "Compiler", "LCNF", "initFn"],
            419080822,
            2,
        ),
    )
}

/// `inferBorrow`'s `run decls` (`inferBorrow._lam_0`, the closed term's fixed `0` the `forM`
/// loop's start): `infer`, `apply`, then each declaration's `saveImpure`.
#[lean_obj::lean_export(
    "Lean.Compiler.LCNF.inferBorrow._lam_0",
    via = "Lean.Compiler.LCNF.CompilerM",
    boxed
)]
pub fn infer_borrow_lam_0(m: &mut CompilerM<'_>, start: &Obj, decls: Obj) -> Res<Obj> {
    let decls = LArray::<Decl>::from_obj(decls);
    let pm = infer_core(m, decls.clone(), false)?;
    let decls = apply_index(m, decls, &pm.index)?;
    let start = lean_obj::Nat::cast_ref(start).to_u64().unwrap_or(u64::MAX) as usize;
    for d in decls.iter().skip(start) {
        crate::compiler::lcnf::phase_ext::decl_save_impure(m.inner_mut(), d.clone())?;
    }
    Ok(decls.into_obj())
}

/// `instance : MonadScope InferM where getScope := return (← read).paramSet; withScope f mx :=
/// withReader (fun ctx => { ctx with paramSet := f ctx.paramSet }) mx`: the global, as the compiled
/// initializer builds it. `getScope` is `ReaderT.bind read _lam_0` over `InferM`'s base monad
/// `StateRefT'.instMonad instMonadCompilerM` (the closed term inlines `instMonadCompilerM`'s
/// construction; the global holds the same value), `withScope` the exported `_lam_1`.
#[lean_obj::lean_export(
    "_private.Lean.Compiler.LCNF.InferBorrow.0.Lean.Compiler.LCNF.instMonadScopeInferM",
    module = "Lean.Compiler.LCNF.InferBorrow"
)]
pub fn inst_monad_scope_infer_m() -> Obj {
    use lean_types::lean::compiler::lcnf::monad_scope::{MonadScope, MonadScopeApi as _};
    let e = || Obj::boxed(0);
    let base = state_ref_t_inst_monad(INST_MONAD_COMPILER_M.get().clone());
    let read = reader_t_read(e(), e(), base.clone());
    let get_scope = reader_t_bind(
        e(),
        e(),
        base,
        e(),
        e(),
        read.into_obj(),
        get_scope_k().into_obj(),
    );
    MonadScope::<Obj>::mk(get_scope.into_obj(), with_scope().into_obj()).into_obj()
}

/// `instMonadScopeInferM._lam_0 ctx`: `getScope`'s continuation, `pure ctx.paramSet` (the
/// `ReaderT`/`StateRefT` arguments after it unused).
#[lean_obj::lean_export(
    "_private.Lean.Compiler.LCNF.InferBorrow.0.Lean.Compiler.LCNF.instMonadScopeInferM._lam_0",
    world,
    boxed
)]
pub fn inst_monad_scope_infer_m_lam_0(
    ctx: &Obj,
    _r: &Obj,
    _s: &Obj,
    _cc: &Obj,
    _cs: &Obj,
    _c: &Obj,
    _st: &Obj,
) -> Obj {
    use lean_types::lean::compiler::lcnf::infer_borrow::{Ctx, CtxApi as _};
    lean_obj::closure::est_out(Ok(Ctx::cast_ref(ctx).param_set().clone().into_obj()))
}

/// `instMonadScopeInferM._lam_1 f mx`: `withScope f mx`, `mx` on the context with `paramSet := f
/// ctx.paramSet`.
#[allow(clippy::too_many_arguments)]
#[lean_obj::lean_export("_private.Lean.Compiler.LCNF.InferBorrow.0.Lean.Compiler.LCNF.instMonadScopeInferM._lam_1", erased = [0], world, boxed)]
pub fn inst_monad_scope_infer_m_lam_1(
    f: Obj,
    mx: Obj,
    ctx: &Obj,
    s: &Obj,
    cc: &Obj,
    cs: &Obj,
    c: &Obj,
    st: &Obj,
) -> Obj {
    use lean_types::lean::compiler::lcnf::infer_borrow::{Ctx, CtxApi as _};
    let c0 = Ctx::cast_ref(ctx);
    let ps = lean_obj::closure::Closure::cast_ref(&f).apply1(c0.param_set().clone().into_obj());
    let ctx2 = Ctx::mk(
        c0.decls().clone(),
        c0.curr_decl().clone(),
        lean_types::lean_std::data::tree_set::basic::TreeSet::from_obj(ps),
    );
    lean_obj::closure::Closure::cast_ref(&mx).apply(vec![
        ctx2.into_obj(),
        s.clone(),
        cc.clone(),
        cs.clone(),
        c.clone(),
        st.clone(),
        Obj::boxed(0),
    ])
}

lean_obj::global! {
    pub static INST_MONAD_COMPILER_M: Obj = "l_Lean_Compiler_LCNF_instMonadCompilerM";
}

lean_obj::import! {
    fn state_ref_t_inst_monad(m: Obj) -> Obj = "l_StateRefT_x27_instMonad___redArg";
    pap fn reader_t_read(rho: Obj, m: Obj, inst: Obj) -> lean_obj::closure::Closure = "l_ReaderT_read___boxed" / 4;
    pap fn reader_t_bind(rho: Obj, m: Obj, inst: Obj, a: Obj, b: Obj, x: Obj, f: Obj) -> lean_obj::closure::Closure = "l_ReaderT_bind___boxed" / 8;
    pap fn get_scope_k() -> lean_obj::closure::Closure = "l___private_Lean_Compiler_LCNF_InferBorrow_0__Lean_Compiler_LCNF_instMonadScopeInferM___lam__0___boxed" / 8;
    pap fn with_scope() -> lean_obj::closure::Closure = "l___private_Lean_Compiler_LCNF_InferBorrow_0__Lean_Compiler_LCNF_instMonadScopeInferM___lam__1___boxed" / 10;
}

/// This module's closed constants (spec 016): compiled Rust, each computed once, on first
/// use, and kept persistent.
pub mod lean_consts {
    use lean_obj::cst::{ctor, nat, obj, s};
    lean_obj::import! {
        fn f_l_lean_name_mkstr1(a0: lean_obj::Obj) -> lean_obj::Obj = "l_Lean_Name_mkStr1";
        pap fn p_l_lean_compiler_lcnf_inferborrow_lam_0_boxed_1(a0: lean_obj::Obj) -> lean_obj::closure::Closure = "l_Lean_Compiler_LCNF_inferBorrow___lam__0___boxed" / 7;
    }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Compiler.LCNF.inferBorrow", module = "Lean.Compiler.LCNF.InferBorrow")] pub c_l_lean_compiler_lcnf_inferborrow "Lean.Compiler.LCNF.inferBorrow" = {
        let v30_x_1 = nat(0);
        let v32_x_1 = obj(p_l_lean_compiler_lcnf_inferborrow_lam_0_boxed_1(v30_x_1.clone()));
        let v31_x_1 = s("inferBorrow");
        let v32_x_2 = f_l_lean_name_mkstr1(v31_x_1.clone());
        let v32_x_3 = 0u8;
        let v32_x_4 = 2u8;
        let v32_x_5 = nat(0);
        ctor(0, [v32_x_5.clone(), v32_x_2.clone(), v32_x_1.clone()], 3).u8(0, v32_x_4).u8(1, v32_x_4).u8(2, v32_x_3).finish()
    } }
}
