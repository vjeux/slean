//! Port of `Lean.Compiler.LCNF.FixedParams` (`src/Lean/Compiler/LCNF/FixedParams.lean`, Copyright
//! Lean FRO, Apache 2.0) on lean-obj's safe API: the fixed-parameter static analysis of a mutual
//! block (which parameters every recursive call passes through unchanged).

use crate::compiler::lcnf::basic::{FKey, alt_code};
use lean_obj::{LArray, Obj};
use lean_types::init::prelude::Name;
use lean_types::lean::compiler::lcnf::basic::{
    Arg, ArgView, CasesApi as _, Code, CodeView, Decl, DeclApi as _, DeclValueView, FunDecl,
    FunDeclApi as _, LetDeclApi as _, LetValueView, ParamApi as _, SignatureApi as _,
};
use lean_types::lean::expr::ExprView;
use lean_types::prelude::*;
use std::collections::{HashMap, HashSet};

/// `AbsValue`.
#[derive(Clone, PartialEq, Eq, Hash)]
enum AbsValue {
    Top,
    Erased,
    Val(usize),
}

struct Ctx<'a> {
    decls: &'a [Decl],
    main: &'a Decl,
    assignment: HashMap<FKey, AbsValue>,
}

struct St {
    visited: HashSet<(Vec<u8>, Vec<AbsValue>)>,
    fixed: Vec<bool>,
}

/// The analysis' interruption (`throw ()`).
struct Stop;

type R = Result<(), Stop>;

fn decl_name(d: &Decl) -> &Name {
    d.to_signature().name()
}

fn params_len(d: &Decl) -> usize {
    d.to_signature().params().len()
}

/// `evalFVar fvarId`.
fn eval_fvar(ctx: &Ctx<'_>, f: &lean_types::lean::expr::FVarId) -> AbsValue {
    ctx.assignment
        .get(&FKey(f.clone()))
        .cloned()
        .unwrap_or(AbsValue::Top)
}

/// `evalArg arg`.
fn eval_arg(ctx: &Ctx<'_>, a: &Arg) -> AbsValue {
    match a.view() {
        ArgView::Erased => AbsValue::Erased,
        ArgView::Type { expr, .. } => match expr.view() {
            ExprView::Fvar { fvar_id } => eval_fvar(ctx, fvar_id),
            _ => AbsValue::Top,
        },
        ArgView::Fvar { fvar_id } => eval_fvar(ctx, fvar_id),
    }
}

/// `mkAssignment decl values`.
fn mk_assignment(decl: &Decl, values: &[AbsValue]) -> HashMap<FKey, AbsValue> {
    let mut a = HashMap::new();
    for (p, v) in decl.to_signature().params().iter().zip(values) {
        a.insert(FKey(p.fvar_id().clone()), v.clone());
    }
    a
}

/// A hashable identity of a name for the `visited` set.
fn name_key(n: &Name) -> Vec<u8> {
    use lean_types::init::prelude::NameView;
    let mut out = Vec::new();
    let mut cur = n.clone();
    loop {
        let next = match cur.view() {
            NameView::Anonymous => break,
            NameView::Str { pre, str } => {
                out.push(b's');
                out.extend_from_slice(str.as_str().as_bytes());
                out.push(0);
                pre.clone()
            }
            NameView::Num { pre, i } => {
                out.push(b'n');
                out.extend_from_slice(format!("{i}").as_bytes());
                out.push(0);
                pre.clone()
            }
        };
        cur = next;
    }
    out
}

/// `isEquivalentFunDecl? decl`.
fn is_equivalent_fun_decl(ctx: &Ctx<'_>, decl: &FunDecl) -> Option<usize> {
    let CodeView::Let { decl: let_decl, k } = decl.value().view() else {
        return None;
    };
    let LetValueView::Fvar {
        fvar_id: fun_fvar_id,
        args,
    } = let_decl.value().view()
    else {
        return None;
    };
    let params = decl.params();
    if args.len() != params.len() {
        return None;
    }
    let CodeView::Return { fvar_id: ret } = k.view() else {
        return None;
    };
    if ret != let_decl.fvar_id() {
        return None;
    }
    let Some(AbsValue::Val(fun_idx)) = ctx.assignment.get(&FKey(fun_fvar_id.clone())).cloned()
    else {
        return None;
    };
    for (p, a) in params.iter().zip(args.iter()) {
        let is_param = matches!(a.view(), ArgView::Fvar { fvar_id } if fvar_id == p.fvar_id());
        if !is_param && !matches!(a.view(), ArgView::Erased) {
            return None;
        }
    }
    Some(fun_idx)
}

/// `evalCode code`.
fn eval_code(ctx: &mut Ctx<'_>, st: &mut St, code: &Code) -> R {
    match code.view() {
        CodeView::Let { decl, k } => {
            if let LetValueView::Const {
                decl_name, args, ..
            } = decl.value().view()
            {
                let args: Vec<Arg> = args.iter().cloned().collect();
                eval_app(ctx, st, decl_name, &args)?;
            }
            eval_code(ctx, st, k)
        }
        CodeView::Fun { decl, k, .. } => {
            if let Some(idx) = is_equivalent_fun_decl(ctx, decl) {
                let key = FKey(decl.fvar_id().clone());
                let saved = ctx.assignment.insert(key.clone(), AbsValue::Val(idx));
                let r = eval_code(ctx, st, k);
                match saved {
                    Some(v) => ctx.assignment.insert(key, v),
                    None => ctx.assignment.remove(&key),
                };
                r
            } else {
                eval_code(ctx, st, decl.value())?;
                eval_code(ctx, st, k)
            }
        }
        CodeView::Jp { decl, k } => {
            eval_code(ctx, st, decl.value())?;
            eval_code(ctx, st, k)
        }
        CodeView::Cases { cases } => {
            for alt in cases.alts().iter() {
                eval_code(ctx, st, alt_code(alt))?;
            }
            Ok(())
        }
        _ => Ok(()),
    }
}

/// `evalApp declName args`.
fn eval_app(ctx: &mut Ctx<'_>, st: &mut St, name: &Name, args: &[Arg]) -> R {
    let main = ctx.main;
    if name == decl_name(main) {
        for i in 0..params_len(main) {
            if i < args.len() {
                let val = eval_arg(ctx, &args[i]);
                if !(val == AbsValue::Val(i) || val == AbsValue::Erased) {
                    st.fixed[i] = false;
                }
            } else {
                st.fixed[i] = false;
            }
        }
        if !st.fixed.contains(&true) {
            return Err(Stop);
        }
    }
    let decls = ctx.decls;
    for decl in decls {
        if name == decl_name(decl) {
            let values: Vec<AbsValue> = (0..params_len(decl))
                .map(|i| {
                    if i < args.len() {
                        eval_arg(ctx, &args[i])
                    } else {
                        AbsValue::Top
                    }
                })
                .collect();
            let key = (name_key(name), values.clone());
            if !st.visited.contains(&key) {
                st.visited.insert(key);
                if let DeclValueView::Code { code } = decl.value().view() {
                    let assignment = mk_assignment(decl, &values);
                    let saved = std::mem::replace(&mut ctx.assignment, assignment);
                    let r = eval_code(ctx, st, code);
                    ctx.assignment = saved;
                    r?;
                }
            }
        }
    }
    Ok(())
}

/// `mkFixedParamsMap decls`: for each declaration, which of its parameters are fixed.
pub fn mk_fixed_params_map(decls: &[Decl]) -> Vec<(Name, Vec<bool>)> {
    let mut result = Vec::new();
    for decl in decls {
        let n = params_len(decl);
        let values: Vec<AbsValue> = (0..n).map(AbsValue::Val).collect();
        let fixed = vec![true; n];
        match decl.value().view() {
            DeclValueView::Code { code } => {
                let mut ctx = Ctx {
                    decls,
                    main: decl,
                    assignment: mk_assignment(decl, &values),
                };
                let mut st = St {
                    visited: HashSet::new(),
                    fixed,
                };
                let _ = eval_code(&mut ctx, &mut st, code);
                result.push((decl_name(decl).clone(), st.fixed));
            }
            DeclValueView::Extern { .. } => result.push((decl_name(decl).clone(), fixed)),
        }
    }
    result
}

/// Port entries of `Lean.Compiler.LCNF.FixedParams`.
pub mod entries {
    use super::*;
    use lean_types::lean_std::data::tree_map::basic::TreeMap;
    use slean_rt::containers::tree_map::TreeMapExt;

    /// `mkFixedParamsMap`: a `NameMap (Array Bool)`.
    #[lean_obj::lean_export("Lean.Compiler.LCNF.mkFixedParamsMap")]
    pub fn mk_fixed_params_map(decls: LArray<Decl>) -> Obj {
        let ds: Vec<Decl> = decls.iter().cloned().collect();
        let mut map = TreeMap::<Name, LArray<lean_types::Boxed<bool>>>::empty();
        for (n, fixed) in super::mk_fixed_params_map(&ds) {
            map = map.insert(
                slean_rt::containers::name::quick_cmp,
                n,
                LArray::from_vec(fixed.into_iter().map(lean_types::Boxed::new).collect()),
            );
        }
        map.into_obj()
    }
}

/// `FixedParams`' `FixParamM` functions at Lean's ABI (`ReaderT Context (EStateM Unit State)`):
/// each takes Lean's `Context` and `State` and returns the `EStateM.Result`, over the Lean
/// objects as `FixedParams.lean` writes them (the analysis' visited set keyed by Lean's
/// `Hashable (Name × Array AbsValue)`).
pub mod state_entries {
    use super::*;
    use lean_obj::Nat;
    use lean_obj::Value as _;
    use lean_types::init::prelude::{Result as EResult, ResultApi};
    use lean_types::lean::compiler::lcnf::fixed_params::{
        AbsValue as LAbs, AbsValueApi, AbsValueView, Context, ContextApi, State, StateApi,
    };
    use lean_types::lean::expr::FVarId;
    use lean_types::lean_std::data::tree_map::basic::TreeMap;
    use lean_types::{Boxed, BoxedApi, Prod, ProdApi};
    use slean_rt::containers::hash_map::raw as hraw;
    use slean_rt::containers::key::KeyOps;
    use slean_rt::containers::tree_map::TreeMapExt;

    type Assignment = TreeMap<FVarId, LAbs>;
    /// `throw ()`.
    struct Throw;
    type R<T> = std::result::Result<T, Throw>;

    fn fcmp(a: &FVarId, b: &FVarId) -> std::cmp::Ordering {
        use lean_types::lean::expr::FVarIdApi;
        slean_rt::containers::name::quick_cmp(a.name(), b.name())
    }

    fn assignment(ctx: &Context) -> &Assignment {
        Assignment::cast_ref(ctx.assignment())
    }

    fn abs_beq(a: &LAbs, b: &LAbs) -> bool {
        match (a.view(), b.view()) {
            (AbsValueView::Top, AbsValueView::Top)
            | (AbsValueView::Erased, AbsValueView::Erased) => true,
            (AbsValueView::Val { i }, AbsValueView::Val { i: j }) => i == j,
            _ => false,
        }
    }

    /// The derived `Hashable AbsValue`: `top ↦ 0`, `erased ↦ 1`, `val i ↦ mixHash 2 (hash i)`.
    fn abs_hash(a: &LAbs) -> u64 {
        match a.view() {
            AbsValueView::Top => 0,
            AbsValueView::Erased => 1,
            AbsValueView::Val { i } => {
                lean_types::hash_eq::mix_hash(2, slean_rt::containers::key::Key::key_hash(i))
            }
            _ => unreachable!(),
        }
    }

    /// `Hashable`/`BEq (Name × Array AbsValue)`: `mixHash (hash n) (vs.foldl (mixHash · <| hash ·) 7)`.
    struct VisitedKey;
    type VKey = Prod<Name, LArray<LAbs>>;

    impl KeyOps for VisitedKey {
        fn hash(&self, k: &Obj) -> u64 {
            let k = VKey::cast_ref(k);
            let h = k
                .snd()
                .iter()
                .fold(7u64, |h, v| lean_types::hash_eq::mix_hash(h, abs_hash(v)));
            lean_types::hash_eq::mix_hash(slean_rt::containers::key::Key::key_hash(k.fst()), h)
        }
        fn eq(&self, a: &Obj, b: &Obj) -> bool {
            let (a, b) = (VKey::cast_ref(a), VKey::cast_ref(b));
            slean_rt::containers::key::Key::key_eq(a.fst(), b.fst())
                && a.snd().len() == b.snd().len()
                && a.snd()
                    .iter()
                    .zip(b.snd().iter())
                    .all(|(x, y)| abs_beq(x, y))
        }
    }

    fn done<T>(r: R<T>, s: State, v: impl FnOnce(T) -> Obj) -> EResult<Obj, State, Obj> {
        match r {
            Ok(x) => EResult::ok(v(x), s),
            Err(Throw) => EResult::error(Obj::boxed(0), s),
        }
    }

    fn eval_fvar_r(ctx: &Context, f: &FVarId) -> LAbs {
        assignment(ctx)
            .get(fcmp, f)
            .cloned()
            .unwrap_or_else(LAbs::top)
    }

    fn eval_arg_r(ctx: &Context, a: &Arg) -> LAbs {
        match a.view() {
            ArgView::Erased => LAbs::erased(),
            ArgView::Type { expr, .. } => match expr.view() {
                ExprView::Fvar { fvar_id } => eval_fvar_r(ctx, fvar_id),
                _ => LAbs::top(),
            },
            ArgView::Fvar { fvar_id } => eval_fvar_r(ctx, fvar_id),
        }
    }

    fn set_fixed(s: &mut State, i: usize) {
        let st = std::mem::replace(s, State::mk(hraw_empty_set(), LArray::from_vec(vec![])));
        let fixed = st.fixed().clone();
        // `set!`: out of range leaves the array as it is.
        let fixed = if i < fixed.len() {
            fixed.set(i, Boxed::new(false))
        } else {
            fixed
        };
        *s = st.with_fixed(fixed);
    }

    fn hraw_empty_set() -> lean_types::lean_std::data::hash_set::basic::HashSet<VKey> {
        lean_types::lean_std::data::hash_set::basic::HashSet::from_obj(hraw::empty(8))
    }

    /// `mkAssignment decl values`.
    #[lean_obj::lean_export("Lean.Compiler.LCNF.FixedParams.mkAssignment", boxed)]
    pub fn mk_assignment(decl: &Decl, values: LArray<LAbs>) -> Obj {
        let mut a = Assignment::empty();
        for (p, v) in decl.to_signature().params().iter().zip(values.iter()) {
            a = a.insert(fcmp, p.fvar_id().clone(), v.clone());
        }
        a.into_obj()
    }

    fn eval_let_value_r(
        ctx: &Context,
        s: &mut State,
        e: &lean_types::lean::compiler::lcnf::basic::LetValue,
    ) -> R<()> {
        match e.view() {
            LetValueView::Const {
                decl_name, args, ..
            } => eval_app_r(ctx, s, decl_name, args),
            _ => Ok(()),
        }
    }

    fn is_equivalent_fun_decl_r(ctx: &Context, decl: &FunDecl) -> Option<Nat> {
        let CodeView::Let { decl: l, k } = decl.value().view() else {
            return None;
        };
        let LetValueView::Fvar {
            fvar_id: fun_fvar,
            args,
        } = l.value().view()
        else {
            return None;
        };
        if args.len() != decl.params().len() {
            return None;
        }
        let CodeView::Return { fvar_id: ret } = k.view() else {
            return None;
        };
        if !slean_rt::containers::key::Key::key_eq(ret, l.fvar_id()) {
            return None;
        }
        let v = assignment(ctx).get(fcmp, fun_fvar)?;
        let AbsValueView::Val { i: fun_idx } = v.view() else {
            return None;
        };
        for (i, param) in decl.params().iter().enumerate() {
            let arg = args.get(i).cloned().unwrap_or_else(|| {
                crate::compiler::panic_at(
                    Arg::erased(),
                    "Lean.Compiler.LCNF.FixedParams.isEquivalentFunDecl?",
                    "Lean.Compiler.LCNF.FixedParams",
                    0,
                    0,
                    "index out of bounds",
                )
            });
            if !::lean_types::lean::compiler::lcnf::basic::lean_compiler_lcnf_inst_beq_arg_beq::<
                crate::data::derive_rt::Rt,
                _,
            >(0, &arg, &Arg::fvar(param.fvar_id().clone()))
                && !::lean_types::lean::compiler::lcnf::basic::lean_compiler_lcnf_inst_beq_arg_beq::<
                    crate::data::derive_rt::Rt,
                    _,
                >(0, &arg, &Arg::erased())
            {
                return None;
            }
        }
        Some(fun_idx.clone())
    }

    fn with_assignment(ctx: &Context, a: Assignment) -> Context {
        Context::mk(ctx.decls().clone(), ctx.main().clone(), a.into_obj())
    }

    fn eval_code_r(ctx: &Context, s: &mut State, code: &Code) -> R<()> {
        match code.view() {
            CodeView::Let { decl, k } => {
                eval_let_value_r(ctx, s, decl.value())?;
                eval_code_r(ctx, s, k)
            }
            CodeView::Fun { decl, k } => {
                if let Some(idx) = is_equivalent_fun_decl_r(ctx, decl) {
                    let a = assignment(ctx).clone().insert(
                        fcmp,
                        decl.fvar_id().clone(),
                        LAbs::val(idx),
                    );
                    eval_code_r(&with_assignment(ctx, a), s, k)
                } else {
                    eval_code_r(ctx, s, decl.value())?;
                    eval_code_r(ctx, s, k)
                }
            }
            CodeView::Jp { decl, k } => {
                eval_code_r(ctx, s, decl.value())?;
                eval_code_r(ctx, s, k)
            }
            CodeView::Cases { cases } => {
                for alt in cases.alts().iter() {
                    eval_code_r(ctx, s, alt_code(alt))?;
                }
                Ok(())
            }
            _ => Ok(()),
        }
    }

    fn eval_app_r(ctx: &Context, s: &mut State, decl_name: &Name, args: &LArray<Arg>) -> R<()> {
        let main = ctx.main();
        if slean_rt::containers::key::Key::key_eq(decl_name, decl_name_of(main)) {
            for i in 0..params_len(main) {
                if i < args.len() {
                    let val = eval_arg_r(ctx, args.get(i).expect("i < args.size"));
                    let is_i = matches!(val.view(), AbsValueView::Val { i: j } if j.to_u64() == Some(i as u64));
                    if !(is_i || matches!(val.view(), AbsValueView::Erased)) {
                        set_fixed(s, i);
                    }
                } else {
                    set_fixed(s, i);
                }
            }
            if !s.fixed().iter().any(|b| b.get()) {
                return Err(Throw);
            }
        }
        for decl in ctx.decls().iter() {
            if slean_rt::containers::key::Key::key_eq(decl_name, decl_name_of(decl)) {
                let n = params_len(decl);
                let mut values = Vec::with_capacity(n);
                for i in 0..n {
                    values.push(if i < args.len() {
                        eval_arg_r(ctx, args.get(i).expect("i < args.size"))
                    } else {
                        LAbs::top()
                    });
                }
                let values = LArray::from_vec(values);
                let key = VKey::new(decl_name.clone(), values.clone());
                let visited = s.visited().clone();
                if hraw::find_entry(&VisitedKey, visited.as_obj(), key.as_obj()).is_none() {
                    let st =
                        std::mem::replace(s, State::mk(hraw_empty_set(), LArray::from_vec(vec![])));
                    let v = hraw::insert(
                        &VisitedKey,
                        st.visited().clone().into_obj(),
                        key.into_obj(),
                        Obj::boxed(0),
                        false,
                    );
                    *s = st.with_visited(
                        lean_types::lean_std::data::hash_set::basic::HashSet::from_obj(v),
                    );
                    if let DeclValueView::Code { code } = decl.value().view() {
                        let a = Assignment::from_obj(mk_assignment(decl, values));
                        eval_code_r(&with_assignment(ctx, a), s, code)?;
                    }
                }
            }
        }
        Ok(())
    }

    fn decl_name_of(d: &Decl) -> &Name {
        d.to_signature().name()
    }

    /// `abort`: every parameter not fixed, then `throw ()`.
    #[lean_obj::lean_export("Lean.Compiler.LCNF.FixedParams.abort", erased = [0], boxed, red_arg(x2))]
    pub fn abort(_ctx: &Context, s: State) -> EResult<Obj, State, Obj> {
        let n = s.fixed().len();
        let s = s.with_fixed(LArray::from_vec(
            (0..n).map(|_| Boxed::new(false)).collect(),
        ));
        EResult::error(Obj::boxed(0), s)
    }

    /// `evalFVar fvarId`.
    #[lean_obj::lean_export("Lean.Compiler.LCNF.FixedParams.evalFVar", boxed)]
    pub fn eval_fvar(f: &FVarId, ctx: &Context, s: State) -> EResult<Obj, State, LAbs> {
        EResult::ok(eval_fvar_r(ctx, f), s)
    }

    /// `evalArg arg`.
    #[lean_obj::lean_export("Lean.Compiler.LCNF.FixedParams.evalArg", boxed)]
    pub fn eval_arg(a: &Arg, ctx: &Context, s: State) -> EResult<Obj, State, LAbs> {
        EResult::ok(eval_arg_r(ctx, a), s)
    }

    /// `inMutualBlock declName`.
    #[lean_obj::lean_export("Lean.Compiler.LCNF.FixedParams.inMutualBlock", boxed)]
    pub fn in_mutual_block(n: &Name, ctx: &Context, s: State) -> EResult<Obj, State, Boxed<bool>> {
        EResult::ok(
            Boxed::new(
                ctx.decls()
                    .iter()
                    .any(|d| slean_rt::containers::key::Key::key_eq(decl_name_of(d), n)),
            ),
            s,
        )
    }

    /// `evalLetValue e`.
    #[lean_obj::lean_export("Lean.Compiler.LCNF.FixedParams.evalLetValue", boxed)]
    pub fn eval_let_value(
        e: lean_types::lean::compiler::lcnf::basic::LetValue,
        ctx: &Context,
        s: State,
    ) -> EResult<Obj, State, Obj> {
        let mut s = s;
        let r = eval_let_value_r(ctx, &mut s, &e);
        done(r, s, |()| Obj::boxed(0))
    }

    /// `isEquivalentFunDecl? decl`.
    #[lean_obj::lean_export("Lean.Compiler.LCNF.FixedParams.isEquivalentFunDecl?", boxed)]
    pub fn is_equivalent_fun_decl_q(
        decl: FunDecl,
        ctx: &Context,
        s: State,
    ) -> EResult<Obj, State, lean_types::Option<Nat>> {
        EResult::ok(
            lean_types::Option::from_option(is_equivalent_fun_decl_r(ctx, &decl)),
            s,
        )
    }

    /// `evalCode code`.
    #[lean_obj::lean_export("Lean.Compiler.LCNF.FixedParams.evalCode")]
    pub fn eval_code(code: Code, ctx: Context, s: State) -> EResult<Obj, State, Obj> {
        let mut s = s;
        let r = eval_code_r(&ctx, &mut s, &code);
        done(r, s, |()| Obj::boxed(0))
    }

    /// `evalApp declName args`.
    #[lean_obj::lean_export("Lean.Compiler.LCNF.FixedParams.evalApp", boxed)]
    pub fn eval_app(
        n: Name,
        args: &LArray<Arg>,
        ctx: &Context,
        s: State,
    ) -> EResult<Obj, State, Obj> {
        let mut s = s;
        let r = eval_app_r(ctx, &mut s, &n, args);
        done(r, s, |()| Obj::boxed(0))
    }

    /// `mkInitialValues numParams`.
    #[lean_obj::lean_export("Lean.Compiler.LCNF.FixedParams.mkInitialValues", boxed)]
    pub fn mk_initial_values(n: &Nat) -> LArray<LAbs> {
        let n = n.to_u64().unwrap_or(0);
        LArray::from_vec((0..n).map(|i| LAbs::val(Nat::from_u64(i))).collect())
    }
}

/// The compiled code of this module's derived instances that no derive writes (spec 002 FR17).
#[path = "fixed_params/derived.rs"]
pub mod derived;
