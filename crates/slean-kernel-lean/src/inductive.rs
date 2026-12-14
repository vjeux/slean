//! Inductive types over Lean objects (`kernel/inductive.h`, `kernel/inductive.cpp` of Lean
//! v4.36.0): `add_inductive` with nested and mutual inductives, and the recursor reduction the
//! type checker uses.

use crate::declaration::*;
use crate::environment::{
    Diagnostics, Environment, ScopedDiagnostics, check_no_loose_bvars, check_no_metavar_no_fvar,
    names_eq,
};
use crate::exception::{R, other};
use crate::expr::*;
use crate::instantiate::*;
use crate::level::*;
use crate::local_ctx::LocalCtx;
use crate::name::*;
use crate::nat::Nat;
use crate::obj::ObjExt as _;
use crate::obj::{Obj, list_head, list_is_nil, list_iter, list_length, list_of};
use crate::type_checker::TypeChecker;
use lean_obj::LeanLazy;

// `initialize_inductive`'s persistent objects (C++ builds them at initialization, outside any
// heartbeat budget; `LeanLazy` builds them on first use under a heartbeat save/restore).
static NESTED: LeanLazy<Obj> = LeanLazy::new(|| mk_name(&["_nested"]));
static IND_FRESH: LeanLazy<Obj> = LeanLazy::new(|| mk_name(&["_ind_fresh"]));
static NESTED_FRESH: LeanLazy<Obj> = LeanLazy::new(|| mk_name(&["_nested_fresh"]));
static NAT_ZERO: LeanLazy<Obj> =
    LeanLazy::new(|| mk_const(&mk_name(&["Nat", "zero"]), &Obj::nil()));
static NAT_SUCC: LeanLazy<Obj> =
    LeanLazy::new(|| mk_const(&mk_name(&["Nat", "succ"]), &Obj::nil()));
static STRING_MK: LeanLazy<Obj> =
    LeanLazy::new(|| mk_const(&mk_name(&["String", "ofList"]), &Obj::nil()));
/// `Char`, shared by `List.cons Char` and `List.nil Char` as in the C++.
static CHAR_TYPE: LeanLazy<Obj> = LeanLazy::new(|| mk_const(&mk_name(&["Char"]), &Obj::nil()));
static LIST_CONS_CHAR: LeanLazy<Obj> = LeanLazy::new(|| {
    mk_app(
        &mk_const(
            &mk_name(&["List", "cons"]),
            &list_of(&[mk_level_zero().clone()]),
        ),
        CHAR_TYPE.get(),
    )
});
static LIST_NIL_CHAR: LeanLazy<Obj> = LeanLazy::new(|| {
    mk_app(
        &mk_const(
            &mk_name(&["List", "nil"]),
            &list_of(&[mk_level_zero().clone()]),
        ),
        CHAR_TYPE.get(),
    )
});
static CHAR_OF_NAT: LeanLazy<Obj> =
    LeanLazy::new(|| mk_const(&mk_name(&["Char", "ofNat"]), &Obj::nil()));

/// `initialize_inductive`.
pub fn initialize_inductive() {
    for c in [
        &NESTED,
        &IND_FRESH,
        &NESTED_FRESH,
        &NAT_ZERO,
        &NAT_SUCC,
        &STRING_MK,
        &LIST_CONS_CHAR,
        &LIST_NIL_CHAR,
        &CHAR_OF_NAT,
    ] {
        c.get();
    }
}

/// `mk_rec_name`.
pub fn mk_rec_name(i: &Obj) -> Obj {
    let r = mk_name(&["rec"]);
    name_concat(i, &r)
}

/// `is_non_rec_structure`. (An unknown name is an error in C++ too: `env.get` throws; here
/// such a call only happens on names known to exist.)
pub fn is_non_rec_structure(env: &Environment, decl_name: &Obj) -> bool {
    let Ok(i) = env.get(decl_name) else {
        return false;
    };
    if !i.is_inductive() {
        return false;
    }
    let v = i.to_inductive_val();
    v.ind_ncnstrs() == 1 && v.ind_nindices() == 0 && !v.inductive_is_rec()
}

/// `is_constructor`.
pub fn is_constructor(env: &Environment, n: &Obj) -> bool {
    match env.find(n) {
        Some(info) => info.is_constructor(),
        None => false,
    }
}

/// `is_constructor_app`.
pub fn is_constructor_app(env: &Environment, e: &Obj) -> bool {
    let f = get_app_fn(e);
    is_const(f) && is_constructor(env, const_name(f))
}

fn get_first_cnstr(env: &Environment, d_name: &Obj) -> R<Option<Obj>> {
    let info = env.get(d_name)?;
    if !info.is_inductive() {
        return Ok(None);
    }
    let cnstrs = info.to_inductive_val().ind_cnstrs();
    if list_is_nil(cnstrs) {
        return Ok(None);
    }
    Ok(Some(list_head(cnstrs).clone()))
}

/// `mk_nullary_cnstr`.
pub fn mk_nullary_cnstr(env: &Environment, ty: &Obj, num_params: usize) -> R<Option<Obj>> {
    let mut args: Vec<Obj> = Vec::new();
    let d = get_app_args(ty, &mut args);
    if !is_const(d) {
        return Ok(None);
    }
    let Some(cnstr_name) = get_first_cnstr(env, const_name(d))? else {
        return Ok(None);
    };
    args.truncate(num_params);
    Ok(Some(mk_app_n(
        &mk_const(&cnstr_name, const_levels(d)),
        &args,
    )))
}

/// `expand_eta_struct`.
pub fn expand_eta_struct(env: &Environment, e_type: &Obj, e: &Obj) -> R<Obj> {
    let mut args: Vec<Obj> = Vec::new();
    let i = get_app_args(e_type, &mut args);
    if !is_const(i) {
        return Ok(e.clone());
    }
    let Some(ctor_name) = get_first_cnstr(env, const_name(i))? else {
        return Ok(e.clone());
    };
    let ctor_info = env.get(&ctor_name)?;
    let ctor_val = ctor_info.to_constructor_val();
    args.truncate(ctor_val.ctor_nparams());
    let mut result = mk_app_n(&mk_const(&ctor_name, const_levels(i)), &args);
    for k in 0..ctor_val.ctor_nfields() {
        let p = mk_proj(const_name(i), &Nat::from_u64(k as u64), e);
        result = mk_app(&result, &p);
    }
    Ok(result)
}

/// `get_rec_rule_for`.
fn get_rec_rule_for(rec_val: Val<'_>, major: &Obj) -> Option<Obj> {
    let f = get_app_fn(major);
    if !is_const(f) {
        return None;
    }
    list_iter(rec_val.rec_rules())
        .find(|r| name_eq(rule_cnstr(r), const_name(f)))
        .cloned()
}

/// `nat_lit_to_constructor`.
pub fn nat_lit_to_constructor(e: &Obj) -> Obj {
    let v = lit_value_nat(lit_value(e));
    if Nat::view(v).is_zero() {
        return NAT_ZERO.get().clone();
    }
    let one = Nat::from_u64(1);
    let p = Nat::sub(v, &one);
    mk_app(NAT_SUCC.get(), &mk_lit(&mk_literal_nat(p)))
}

/// `string_lit_to_constructor`.
pub fn string_lit_to_constructor(e: &Obj) -> Obj {
    let s = crate::obj::string_to_str(lit_value_string(lit_value(e)));
    let cs: Vec<u32> = s.chars().map(|c| c as u32).collect();
    let mut r = LIST_NIL_CHAR.get().clone();
    let mut i = cs.len();
    while i > 0 {
        i -= 1;
        let n = Nat::from_u64(u64::from(cs[i]));
        let c = mk_app(CHAR_OF_NAT.get(), &mk_lit(&mk_literal_nat(n)));
        r = mk_app_n(LIST_CONS_CHAR.get(), &[c, r]);
    }
    mk_app(STRING_MK.get(), &r)
}

fn to_cnstr_when_k(
    tc: &mut TypeChecker<'_>,
    rval: Val<'_>,
    e: &Obj,
    cheap_rec: bool,
    cheap_proj: bool,
) -> R<Obj> {
    let t = tc.infer(e)?;
    let app_type = tc.whnf_major(&t, cheap_rec, cheap_proj)?;
    drop(t);
    let app_type_i = get_app_fn(&app_type);
    if !is_const(app_type_i) || !name_eq(const_name(app_type_i), rval.rec_major_induct()) {
        return Ok(e.clone());
    }
    if has_expr_mvar(&app_type) {
        let mut args: Vec<Obj> = Vec::new();
        get_app_args(&app_type, &mut args);
        for a in &args[rval.rec_nparams().min(args.len())..] {
            if has_expr_mvar(a) {
                return Ok(e.clone());
            }
        }
    }
    let env = tc.env().clone();
    let Some(new_cnstr_app) = mk_nullary_cnstr(&env, &app_type, rval.rec_nparams())? else {
        return Ok(e.clone());
    };
    let new_type = tc.infer(&new_cnstr_app)?;
    if !tc.is_def_eq(&app_type, &new_type)? {
        return Ok(e.clone());
    }
    Ok(new_cnstr_app)
}

fn to_cnstr_when_structure(
    tc: &mut TypeChecker<'_>,
    rec_val: Val<'_>,
    e: &Obj,
    cheap_rec: bool,
    cheap_proj: bool,
) -> R<Obj> {
    let induct_name = rec_val.rec_major_induct();
    let env = tc.env().clone();
    if !is_non_rec_structure(&env, induct_name) || is_constructor_app(&env, e) {
        return Ok(e.clone());
    }
    let t = tc.infer(e)?;
    let e_type = tc.whnf_major(&t, cheap_rec, cheap_proj)?;
    drop(t);
    if !is_const_named(get_app_fn(&e_type), induct_name) {
        return Ok(e.clone());
    }
    if crate::V4_37 {
        // v4.37 does not eta-expand for a recursor that does not eliminate into all universes:
        // one with as many universe parameters as the first inductive type of its mutual block
        // (the major's own type can be a nested auxiliary type with as many as the recursor).
        let first = tc.get_const(list_head(rec_val.rec_all()))?;
        if list_length(rec_val.get_lparams()) == list_length(first.get_lparams()) {
            return Ok(e.clone());
        }
    } else if tc.is_prop(&e_type)? {
        return Ok(e.clone());
    }
    expand_eta_struct(&env, &e_type, e)
}

/// `inductive_reduce_rec`.
pub fn inductive_reduce_rec(
    tc: &mut TypeChecker<'_>,
    e: &Obj,
    cheap_rec: bool,
    cheap_proj: bool,
) -> R<Option<Obj>> {
    let rec_fn = get_app_fn(e);
    if !is_const(rec_fn) {
        return Ok(None);
    }
    let Some(rec_info) = tc.find_const(const_name(rec_fn)) else {
        return Ok(None);
    };
    if !rec_info.is_recursor() {
        return Ok(None);
    }
    let mut rec_args: Args = Args::new();
    get_app_args(e, &mut rec_args);
    let rec_val = rec_info.to_recursor_val();
    let major_idx = rec_val.rec_major_idx();
    if major_idx >= rec_args.len() {
        return Ok(None);
    }
    let mut major = rec_args[major_idx].clone();
    if rec_val.rec_is_k() {
        major = to_cnstr_when_k(tc, rec_val, &major, cheap_rec, cheap_proj)?;
    }
    // v4.37 leaves a proof major as it is (no `whnf`).
    let reduce_major = if crate::V4_37 {
        let mt = tc.infer(&major)?;
        !tc.is_prop(&mt)?
    } else {
        true
    };
    if reduce_major {
        major = tc.whnf_major(&major, cheap_rec, cheap_proj)?;
    }
    if is_nat_lit(&major) {
        major = nat_lit_to_constructor(&major);
    } else if is_string_lit(&major) {
        let c = string_lit_to_constructor(&major);
        major = tc.whnf_major(&c, cheap_rec, cheap_proj)?;
    } else {
        major = to_cnstr_when_structure(tc, rec_val, &major, cheap_rec, cheap_proj)?;
    }
    let Some(rule) = get_rec_rule_for(rec_val, &major) else {
        return Ok(None);
    };
    let mut major_args: Args = Args::new();
    get_app_args(&major, &mut major_args);
    if rule_nfields(&rule) > major_args.len() {
        return Ok(None);
    }
    if list_length(const_levels(rec_fn)) != list_length(rec_info.get_lparams()) {
        return Ok(None);
    }
    let mut rhs = instantiate_lparams(
        rule_rhs(&rule),
        rec_info.get_lparams(),
        const_levels(rec_fn),
    );
    let k = rec_val.rec_nparams() + rec_val.rec_nmotives() + rec_val.rec_nminors();
    rhs = mk_app_n(&rhs, &rec_args[..k]);
    let nparams = major_args.len() - rule_nfields(&rule);
    rhs = mk_app_n(&rhs, &major_args[nparams..nparams + rule_nfields(&rule)]);
    if rec_args.len() > major_idx + 1 {
        rhs = mk_app_n(&rhs, &rec_args[major_idx + 1..]);
    }
    Ok(Some(rhs))
}

/// `check_uniform_ind_occs`.
fn check_uniform_ind_occs(env: &Environment, d: &Obj) -> R<()> {
    let np = ind_decl_nparams(d);
    if !np.is_scalar() {
        return Err(other(
            env,
            "invalid inductive datatype, number of parameters is too big",
        ));
    }
    let nparams = lean_nat_small(np);
    let lvls = lparams_to_levels(ind_decl_lparams(d));
    let ind_names: Vec<Obj> = list_iter(ind_decl_types(d))
        .map(|t| ind_type_name(t).clone())
        .collect();
    for ind_type in list_iter(ind_decl_types(d)) {
        for cnstr in list_iter(ind_type_cnstrs(ind_type)) {
            let mut err: Option<Obj> = None;
            for_each_offset(constructor_type(cnstr), &mut |t, offset| {
                if err.is_some() {
                    return false;
                }
                let mut args: Vec<Obj> = Vec::new();
                let f = get_app_args(t, &mut args);
                if !is_const(f) || !ind_names.iter().any(|n| name_eq(n, const_name(f))) {
                    return true;
                }
                if args.len() > nparams {
                    return true;
                }
                let mut ok = args.len() == nparams
                    && offset as usize >= nparams
                    && levels_eq(const_levels(f), &lvls);
                let mut i = 0;
                while ok && i < nparams {
                    ok = is_bvar_idx(&args[i], offset - 1 - i as u32);
                    i += 1;
                }
                if !ok {
                    err = Some(const_name(f).clone());
                }
                false
            });
            if let Some(n) = err {
                return Err(other(
                    env,
                    &format!(
                        "invalid occurrence of datatype '{}' being declared: it must be applied to the parameters and universe levels of the mutual declaration",
                        name_to_string(&n)
                    ),
                ));
            }
        }
    }
    Ok(())
}

fn lean_nat_small(o: &Obj) -> usize {
    Nat::view(o).get_small_value()
}

/// `levels` equality (`operator==` on `list_ref<level>`).
pub fn levels_eq(a: &Obj, b: &Obj) -> bool {
    let (mut a, mut b) = (a, b);
    loop {
        match (list_is_nil(a), list_is_nil(b)) {
            (true, true) => return true,
            (false, false) => {
                if !level_eq(list_head(a), list_head(b)) {
                    return false;
                }
                a = crate::obj::list_tail(a);
                b = crate::obj::list_tail(b);
            }
            _ => return false,
        }
    }
}

/// `rec_info`.
struct RecInfo {
    c: Obj,
    minors: Vec<Obj>,
    indices: Vec<Obj>,
    major: Obj,
}

/// `add_inductive_fn`.
struct AddInductiveFn<'d> {
    env: Environment,
    ngen: NameGenerator,
    diag: Option<&'d mut Diagnostics>,
    lctx: LocalCtx,
    lparams: Obj,
    nparams: usize,
    is_unsafe: bool,
    ind_types: Vec<Obj>,
    nindices: Vec<usize>,
    result_level: Obj,
    levels: Obj,
    is_not_zero: bool,
    params: Vec<Obj>,
    ind_cnsts: Vec<Obj>,
    elim_level: Obj,
    k_target: bool,
    nnested: usize,
    rec_infos: Vec<RecInfo>,
}

impl<'d> AddInductiveFn<'d> {
    fn new(
        env: &Environment,
        diag: Option<&'d mut Diagnostics>,
        decl: &Obj,
        nnested: usize,
    ) -> R<Self> {
        let np = ind_decl_nparams(decl);
        let lparams = ind_decl_lparams(decl).clone();
        let is_unsafe = decl_is_unsafe(decl);
        if !np.is_scalar() {
            return Err(other(
                env,
                "invalid inductive datatype, number of parameters is too big",
            ));
        }
        Ok(AddInductiveFn {
            env: env.clone(),
            ngen: NameGenerator::new(IND_FRESH.get()),
            diag,
            lctx: LocalCtx::new(),
            lparams,
            nparams: lean_nat_small(np),
            is_unsafe,
            ind_types: list_iter(ind_decl_types(decl)).cloned().collect(),
            nindices: Vec::new(),
            result_level: mk_level_zero().clone(),
            levels: Obj::nil(),
            is_not_zero: false,
            params: Vec::new(),
            ind_cnsts: Vec::new(),
            elim_level: mk_level_zero().clone(),
            k_target: false,
            nnested,
            rec_infos: Vec::new(),
        })
    }

    fn safety(&self) -> DefinitionSafety {
        if self.is_unsafe {
            DefinitionSafety::Unsafe
        } else {
            DefinitionSafety::Safe
        }
    }

    /// `tc()`: a fresh type checker over the current environment and local context.
    fn tc(&mut self) -> TypeChecker<'_> {
        let ds = self.safety();
        TypeChecker::new(&self.env, &self.lctx, self.diag.as_deref_mut(), ds)
    }

    fn get_param_type(&self, i: usize) -> R<Obj> {
        Ok(self
            .lctx
            .get_local_decl(fvar_name(&self.params[i]))?
            .get_type()
            .clone())
    }

    fn mk_local_decl(&mut self, n: &Obj, t: &Obj, bi: BinderInfo) -> Obj {
        let ct = consume_type_annotations(t);
        self.lctx.mk_local_decl(&mut self.ngen, n, &ct, bi)
    }

    fn mk_local_decl_for(&mut self, t: &Obj) -> Obj {
        let ct = consume_type_annotations(binding_domain(t));
        self.lctx
            .mk_local_decl(&mut self.ngen, binding_name(t), &ct, binding_info(t))
    }

    fn whnf(&mut self, t: &Obj) -> R<Obj> {
        self.tc().whnf(t)
    }
    fn infer_type(&mut self, t: &Obj) -> R<Obj> {
        self.tc().infer(t)
    }
    fn is_def_eq(&mut self, a: &Obj, b: &Obj) -> R<bool> {
        self.tc().is_def_eq(a, b)
    }
    fn mk_pi(&self, fvars: &[Obj], e: &Obj) -> Obj {
        self.lctx.mk_pi(fvars, e, false)
    }
    fn mk_lambda(&self, fvars: &[Obj], e: &Obj) -> Obj {
        self.lctx.mk_lambda(fvars, e, false)
    }

    fn check_inductive_types(&mut self) -> R<()> {
        self.levels = lparams_to_levels(&self.lparams);
        let mut first = true;
        for ind_type in self.ind_types.clone() {
            let mut ty = ind_type_type(&ind_type).clone();
            self.env.check_name_pub(ind_type_name(&ind_type))?;
            self.env
                .check_name_pub(&mk_rec_name(ind_type_name(&ind_type)))?;
            check_no_metavar_no_fvar(&self.env, ind_type_name(&ind_type), &ty)?;
            let lps = self.lparams.clone();
            self.tc().check(&ty, &lps)?;
            self.nindices.push(0);
            let mut i = 0;
            ty = self.whnf(&ty)?;
            while is_pi(&ty) {
                if i < self.nparams {
                    if first {
                        let param = self.mk_local_decl_for(&ty);
                        self.params.push(param.clone());
                        ty = instantiate1(binding_body(&ty), &param);
                    } else {
                        let pt = self.get_param_type(i)?;
                        if !self.is_def_eq(binding_domain(&ty), &pt)? {
                            return Err(other(
                                &self.env,
                                "parameters of all inductive datatypes must match",
                            ));
                        }
                        drop(pt);
                        ty = instantiate1(binding_body(&ty), &self.params[i].clone());
                    }
                    i += 1;
                } else {
                    let local = self.mk_local_decl_for(&ty);
                    ty = instantiate1(binding_body(&ty), &local);
                    *self.nindices.last_mut().expect("pushed") += 1;
                }
                ty = self.whnf(&ty)?;
            }
            if i != self.nparams {
                return Err(other(
                    &self.env,
                    "number of parameters mismatch in inductive datatype declaration",
                ));
            }
            ty = {
                let mut tc = self.tc();
                tc.ensure_sort(&ty, &ty)?
            };
            if first {
                self.result_level = sort_level(&ty).clone();
                self.is_not_zero = is_not_zero(&self.result_level);
            } else if !is_equivalent(sort_level(&ty), &self.result_level) {
                return Err(other(
                    &self.env,
                    "mutually inductive types must live in the same universe",
                ));
            }
            self.ind_cnsts
                .push(mk_const(ind_type_name(&ind_type), &self.levels));
            first = false;
        }
        Ok(())
    }

    fn is_rec(&self) -> bool {
        for ind_type in &self.ind_types {
            for cnstr in list_iter(ind_type_cnstrs(ind_type)) {
                let mut t = constructor_type(cnstr).clone();
                while is_pi(&t) {
                    let found = find_offset(binding_domain(&t), &mut |e, _| {
                        is_const(e)
                            && self
                                .ind_cnsts
                                .iter()
                                .any(|i| name_eq(const_name(i), const_name(e)))
                    });
                    if found.is_some() {
                        return true;
                    }
                    t = binding_body(&t).clone();
                }
            }
        }
        false
    }

    fn is_ind_occ(&self, e: &Obj) -> bool {
        is_const(e)
            && self
                .ind_cnsts
                .iter()
                .any(|c| name_eq(const_name(e), const_name(c)))
    }

    fn has_ind_occ(&self, t: &Obj) -> bool {
        find_offset(t, &mut |e, _| self.is_ind_occ(e)).is_some()
    }

    fn is_reflexive(&mut self) -> bool {
        for idx in 0..self.ind_types.len() {
            let ind_type = self.ind_types[idx].clone();
            for cnstr in list_iter(ind_type_cnstrs(&ind_type)) {
                let mut t = constructor_type(cnstr).clone();
                while is_pi(&t) {
                    let arg_type = binding_domain(&t).clone();
                    if is_pi(&arg_type) && self.has_ind_occ(&arg_type) {
                        return true;
                    }
                    let local = self.mk_local_decl_for(&t);
                    t = instantiate1(binding_body(&t), &local);
                }
            }
        }
        false
    }

    fn get_all_inductive_names(&self) -> Obj {
        let names: Vec<Obj> = self
            .ind_types
            .iter()
            .map(|t| ind_type_name(t).clone())
            .collect();
        list_of(&names)
    }

    fn declare_inductive_types(&mut self) -> R<()> {
        let rec = self.is_rec();
        let reflexive = self.is_reflexive();
        let all = self.get_all_inductive_names();
        for idx in 0..self.ind_types.len() {
            let ind_type = self.ind_types[idx].clone();
            let n = ind_type_name(&ind_type);
            let cnstr_names: Vec<Obj> = list_iter(ind_type_cnstrs(&ind_type))
                .map(|c| constructor_name(c).clone())
                .collect();
            self.env.check_name_pub(n)?;
            let v = mk_inductive_val(
                n,
                &self.lparams,
                ind_type_type(&ind_type),
                self.nparams,
                self.nindices[idx],
                &all,
                &list_of(&cnstr_names),
                self.nnested,
                rec,
                self.is_unsafe,
                reflexive,
            );
            self.env.add_core(&ConstantInfo::of_inductive_val(&v));
        }
        Ok(())
    }

    fn is_valid_ind_app_idx(&self, t: &Obj, i: usize) -> bool {
        let mut args: Vec<Obj> = Vec::new();
        let ifn = get_app_args(t, &mut args).clone();
        if !is_equal(&ifn, &self.ind_cnsts[i]) || args.len() != self.nparams + self.nindices[i] {
            return false;
        }
        for k in 0..self.nparams {
            if !is_equal(&self.params[k], &args[k]) {
                return false;
            }
        }
        for a in &args[self.nparams..] {
            if self.has_ind_occ(a) {
                return false;
            }
        }
        true
    }

    fn is_valid_ind_app(&self, t: &Obj) -> Option<usize> {
        (0..self.ind_types.len()).find(|&i| self.is_valid_ind_app_idx(t, i))
    }

    fn is_rec_argument(&mut self, t: &Obj) -> R<Option<usize>> {
        let mut t = self.whnf(t)?;
        while is_pi(&t) {
            let local = self.mk_local_decl_for(&t);
            let b = instantiate1(binding_body(&t), &local);
            t = self.whnf(&b)?;
        }
        Ok(self.is_valid_ind_app(&t))
    }

    fn check_positivity(&mut self, t: &Obj, cnstr_name: &Obj, arg_idx: usize) -> R<()> {
        let t = self.whnf(t)?;
        if !self.has_ind_occ(&t) {
            // nonrecursive argument
        } else if is_pi(&t) {
            if self.has_ind_occ(binding_domain(&t)) {
                return Err(other(
                    &self.env,
                    &format!(
                        "arg #{} of '{}' has a non positive occurrence of the datatypes being declared",
                        arg_idx + 1,
                        name_to_string(cnstr_name)
                    ),
                ));
            }
            let local = self.mk_local_decl_for(&t);
            let b = instantiate1(binding_body(&t), &local);
            self.check_positivity(&b, cnstr_name, arg_idx)?;
        } else if self.is_valid_ind_app(&t).is_some() {
            // recursive argument
        } else {
            return Err(other(
                &self.env,
                &format!(
                    "arg #{} of '{}' contains a non valid occurrence of the datatypes being declared",
                    arg_idx + 1,
                    name_to_string(cnstr_name)
                ),
            ));
        }
        Ok(())
    }

    fn check_constructors(&mut self) -> R<()> {
        for idx in 0..self.ind_types.len() {
            let ind_type = self.ind_types[idx].clone();
            let mut found_cnstrs: Vec<Obj> = Vec::new();
            for cnstr in list_iter(ind_type_cnstrs(&ind_type)) {
                let n = constructor_name(cnstr);
                if found_cnstrs.iter().any(|f| name_eq(f, n)) {
                    return Err(other(
                        &self.env,
                        &format!("duplicate constructor name '{}'", name_to_string(n)),
                    ));
                }
                found_cnstrs.push(n.clone());
                let mut t = constructor_type(cnstr).clone();
                self.env.check_name_pub(n)?;
                check_no_metavar_no_fvar(&self.env, n, &t)?;
                let lps = self.lparams.clone();
                self.tc().check(&t, &lps)?;
                let mut i = 0;
                while is_pi(&t) {
                    if i < self.nparams {
                        let pt = self.get_param_type(i)?;
                        if !self.is_def_eq(binding_domain(&t), &pt)? {
                            return Err(other(
                                &self.env,
                                &format!(
                                    "arg #{} of '{}' does not match inductive datatypes parameters'",
                                    i + 1,
                                    name_to_string(n)
                                ),
                            ));
                        }
                        drop(pt);
                        let p = self.params[i].clone();
                        t = instantiate1(binding_body(&t), &p);
                    } else {
                        let s = self.tc().ensure_type(binding_domain(&t))?;
                        if !(is_geq(&self.result_level, sort_level(&s))
                            || normalizes_to_zero(&self.result_level))
                        {
                            return Err(other(
                                &self.env,
                                &format!(
                                    "universe level of type_of(arg #{}) of '{}' is too big for the corresponding inductive datatype",
                                    i + 1,
                                    name_to_string(n)
                                ),
                            ));
                        }
                        drop(s);
                        if !self.is_unsafe {
                            let d = binding_domain(&t).clone();
                            self.check_positivity(&d, n, i)?;
                        }
                        let local = self.mk_local_decl_for(&t);
                        t = instantiate1(binding_body(&t), &local);
                    }
                    i += 1;
                }
                if !self.is_valid_ind_app_idx(&t, idx) {
                    return Err(other(
                        &self.env,
                        &format!("invalid return type for '{}'", name_to_string(n)),
                    ));
                }
            }
        }
        Ok(())
    }

    fn declare_constructors(&mut self) -> R<()> {
        for idx in 0..self.ind_types.len() {
            let ind_type = self.ind_types[idx].clone();
            let mut cidx = 0;
            for cnstr in list_iter(ind_type_cnstrs(&ind_type)) {
                let n = constructor_name(cnstr);
                let t = constructor_type(cnstr);
                let mut arity = 0;
                let mut it = t.clone();
                while is_pi(&it) {
                    it = binding_body(&it).clone();
                    arity += 1;
                }
                let nfields = arity - self.nparams;
                self.env.check_name_pub(n)?;
                let v = mk_constructor_val(
                    n,
                    &self.lparams,
                    t,
                    ind_type_name(&ind_type),
                    cidx,
                    self.nparams,
                    nfields,
                    self.is_unsafe,
                );
                self.env.add_core(&ConstantInfo::of_constructor_val(&v));
                cidx += 1;
            }
        }
        Ok(())
    }

    fn elim_only_at_universe_zero(&mut self) -> R<bool> {
        if self.is_not_zero {
            return Ok(false);
        }
        if self.ind_types.len() > 1 {
            return Ok(true);
        }
        let num_intros = list_length(ind_type_cnstrs(&self.ind_types[0]));
        if num_intros > 1 {
            return Ok(true);
        }
        if num_intros == 0 {
            return Ok(false);
        }
        let cnstr = list_head(ind_type_cnstrs(&self.ind_types[0])).clone();
        let mut ty = constructor_type(&cnstr).clone();
        let mut i = 0;
        let mut to_check: Vec<Obj> = Vec::new();
        while is_pi(&ty) {
            let fvar = self.mk_local_decl_for(&ty);
            if i >= self.nparams {
                let s = self.tc().ensure_type(binding_domain(&ty))?;
                if !normalizes_to_zero(sort_level(&s)) {
                    to_check.push(fvar.clone());
                }
            }
            ty = instantiate1(binding_body(&ty), &fvar);
            i += 1;
        }
        let mut result_args: Vec<Obj> = Vec::new();
        get_app_args(&ty, &mut result_args);
        for arg in &to_check {
            if !result_args.iter().any(|r| is_equal(r, arg)) {
                return Ok(true);
            }
        }
        Ok(false)
    }

    fn init_elim_level(&mut self) -> R<()> {
        if self.elim_only_at_universe_zero()? {
            self.elim_level = mk_level_zero().clone();
        } else {
            let mut u = mk_name(&["u"]);
            let mut i = 1;
            while list_iter(&self.lparams).any(|p| name_eq(p, &u)) {
                u = name_append_after_idx(&mk_name(&["u"]), i);
                i += 1;
            }
            self.elim_level = mk_univ_param(&u);
        }
        Ok(())
    }

    fn init_k_target(&mut self) {
        self.k_target = self.ind_types.len() == 1
            && normalizes_to_zero(&self.result_level)
            && list_length(ind_type_cnstrs(&self.ind_types[0])) == 1;
        if !self.k_target {
            return;
        }
        let mut it = constructor_type(list_head(ind_type_cnstrs(&self.ind_types[0]))).clone();
        let mut i = 0;
        while is_pi(&it) {
            if i < self.nparams {
                it = binding_body(&it).clone();
            } else {
                self.k_target = false;
                break;
            }
            i += 1;
        }
    }

    fn get_i_indices(&self, t: &Obj, indices: &mut Vec<Obj>) -> usize {
        let r = self
            .is_valid_ind_app(t)
            .expect("valid inductive application");
        let mut all_args: Vec<Obj> = Vec::new();
        get_app_args(t, &mut all_args);
        for a in &all_args[self.nparams..] {
            indices.push(a.clone());
        }
        r
    }

    fn mk_rec_infos(&mut self) -> R<()> {
        let mut d_idx = 0;
        for ind_type in self.ind_types.clone() {
            let mut info = RecInfo {
                c: Obj::nil(),
                minors: Vec::new(),
                indices: Vec::new(),
                major: Obj::nil(),
            };
            let mut t = ind_type_type(&ind_type).clone();
            let mut i = 0;
            t = self.whnf(&t)?;
            while is_pi(&t) {
                if i < self.nparams {
                    let p = self.params[i].clone();
                    t = instantiate1(binding_body(&t), &p);
                } else {
                    let idx = self.mk_local_decl_for(&t);
                    info.indices.push(idx.clone());
                    t = instantiate1(binding_body(&t), &idx);
                }
                i += 1;
                t = self.whnf(&t)?;
            }
            let major_ty = mk_app_n(
                &mk_app_n(&self.ind_cnsts[d_idx], &self.params),
                &info.indices,
            );
            info.major = self.mk_local_decl(&mk_name(&["t"]), &major_ty, BinderInfo::Default);
            drop(major_ty);
            let mut c_ty = mk_sort(&self.elim_level);
            c_ty = self.mk_pi(std::slice::from_ref(&info.major), &c_ty);
            c_ty = self.mk_pi(&info.indices, &c_ty);
            let mut c_name = mk_name(&["motive"]);
            if self.ind_types.len() > 1 {
                c_name = name_append_after_idx(&c_name.clone(), (d_idx + 1) as u32);
            }
            info.c = self.mk_local_decl(&c_name, &c_ty, BinderInfo::Default);
            self.rec_infos.push(info);
            d_idx += 1;
        }
        d_idx = 0;
        for ind_type in self.ind_types.clone() {
            let ind_type_name_v = ind_type_name(&ind_type).clone();
            for cnstr in list_iter(ind_type_cnstrs(&ind_type)) {
                let mut b_u: Vec<Obj> = Vec::new();
                let mut u: Vec<Obj> = Vec::new();
                let mut v: Vec<Obj> = Vec::new();
                let cnstr_name = constructor_name(cnstr).clone();
                let mut t = constructor_type(cnstr).clone();
                let mut i = 0;
                while is_pi(&t) {
                    if i < self.nparams {
                        let p = self.params[i].clone();
                        t = instantiate1(binding_body(&t), &p);
                    } else {
                        let l = self.mk_local_decl_for(&t);
                        b_u.push(l.clone());
                        let d = binding_domain(&t).clone();
                        if self.is_rec_argument(&d)?.is_some() {
                            u.push(l.clone());
                        }
                        t = instantiate1(binding_body(&t), &l);
                    }
                    i += 1;
                }
                let mut it_indices: Vec<Obj> = Vec::new();
                let it_idx = self.get_i_indices(&t, &mut it_indices);
                let mut c_app = mk_app_n(&self.rec_infos[it_idx].c, &it_indices);
                let intro_app = mk_app_n(
                    &mk_app_n(&mk_const(&cnstr_name, &self.levels), &self.params),
                    &b_u,
                );
                c_app = mk_app(&c_app, &intro_app);
                for u_i in u.iter() {
                    let u_i = u_i.clone();
                    let ty = self.infer_type(&u_i)?;
                    let mut u_i_ty = self.whnf(&ty)?;
                    drop(ty);
                    let mut xs: Vec<Obj> = Vec::new();
                    while is_pi(&u_i_ty) {
                        let x = self.mk_local_decl_for(&u_i_ty);
                        xs.push(x.clone());
                        let b = instantiate1(binding_body(&u_i_ty), &x);
                        u_i_ty = self.whnf(&b)?;
                    }
                    let mut it_indices: Vec<Obj> = Vec::new();
                    let it_idx = self.get_i_indices(&u_i_ty, &mut it_indices);
                    let mut c_app2 = mk_app_n(&self.rec_infos[it_idx].c, &it_indices);
                    let u_app = mk_app_n(&u_i, &xs);
                    c_app2 = mk_app(&c_app2, &u_app);
                    let v_i_ty = self.mk_pi(&xs, &c_app2);
                    let u_i_decl = self.lctx.get_local_decl(fvar_name(&u_i))?;
                    let ih_name = name_append_after_str(u_i_decl.get_user_name(), "_ih");
                    let v_i = self.mk_local_decl(&ih_name, &v_i_ty, BinderInfo::Default);
                    v.push(v_i);
                }
                let inner = self.mk_pi(&v, &c_app);
                let minor_ty = self.mk_pi(&b_u, &inner);
                let minor_name = name_replace_prefix(&cnstr_name, &ind_type_name_v, &Obj::nil());
                let minor = self.mk_local_decl(&minor_name, &minor_ty, BinderInfo::Default);
                self.rec_infos[d_idx].minors.push(minor);
            }
            d_idx += 1;
        }
        Ok(())
    }

    fn get_rec_levels(&self) -> Obj {
        if is_param(&self.elim_level) {
            crate::obj::list_cons(&self.elim_level, &self.levels)
        } else {
            self.levels.clone()
        }
    }

    fn get_rec_lparams(&self) -> Obj {
        if is_param(&self.elim_level) {
            crate::obj::list_cons(param_id(&self.elim_level), &self.lparams)
        } else {
            self.lparams.clone()
        }
    }

    fn collect_cs(&self) -> Vec<Obj> {
        self.rec_infos
            .iter()
            .take(self.ind_types.len())
            .map(|r| r.c.clone())
            .collect()
    }

    fn collect_minor_premises(&self) -> Vec<Obj> {
        let mut ms = Vec::new();
        for r in self.rec_infos.iter().take(self.ind_types.len()) {
            ms.extend(r.minors.iter().cloned());
        }
        ms
    }

    fn mk_rec_rules(
        &mut self,
        d_idx: usize,
        cs: &[Obj],
        minors: &[Obj],
        minor_idx: &mut usize,
    ) -> R<Obj> {
        let d = self.ind_types[d_idx].clone();
        let lvls = self.get_rec_levels();
        let mut rules: Vec<Obj> = Vec::new();
        for cnstr in list_iter(ind_type_cnstrs(&d)) {
            let mut b_u: Vec<Obj> = Vec::new();
            let mut u: Vec<Obj> = Vec::new();
            let mut t = constructor_type(cnstr).clone();
            let mut i = 0;
            while is_pi(&t) {
                if i < self.nparams {
                    let p = self.params[i].clone();
                    t = instantiate1(binding_body(&t), &p);
                } else {
                    let l = self.mk_local_decl_for(&t);
                    b_u.push(l.clone());
                    let dom = binding_domain(&t).clone();
                    if self.is_rec_argument(&dom)?.is_some() {
                        u.push(l.clone());
                    }
                    t = instantiate1(binding_body(&t), &l);
                }
                i += 1;
            }
            let mut v: Vec<Obj> = Vec::new();
            for u_i in u.iter() {
                let u_i = u_i.clone();
                let ty = self.infer_type(&u_i)?;
                let mut u_i_ty = self.whnf(&ty)?;
                drop(ty);
                let mut xs: Vec<Obj> = Vec::new();
                while is_pi(&u_i_ty) {
                    let x = self.mk_local_decl_for(&u_i_ty);
                    xs.push(x.clone());
                    let b = instantiate1(binding_body(&u_i_ty), &x);
                    u_i_ty = self.whnf(&b)?;
                }
                let mut it_indices: Vec<Obj> = Vec::new();
                let it_idx = self.get_i_indices(&u_i_ty, &mut it_indices);
                let rec_name = mk_rec_name(ind_type_name(&self.ind_types[it_idx]));
                let mut rec_app = mk_const(&rec_name, &lvls);
                let a1 = mk_app_n(&rec_app, &self.params);
                let a2 = mk_app_n(&a1, cs);
                let a3 = mk_app_n(&a2, minors);
                let a4 = mk_app_n(&a3, &it_indices);
                let ux = mk_app_n(&u_i, &xs);
                rec_app = mk_app(&a4, &ux);
                v.push(self.mk_lambda(&xs, &rec_app));
            }
            let e_app = mk_app_n(&mk_app_n(&minors[*minor_idx], &b_u), &v);
            let l1 = self.mk_lambda(&b_u, &e_app);
            let l2 = self.mk_lambda(minors, &l1);
            let l3 = self.mk_lambda(cs, &l2);
            let comp_rhs = self.mk_lambda(&self.params, &l3);
            rules.push(mk_recursor_rule(
                constructor_name(cnstr),
                b_u.len(),
                &comp_rhs,
            ));
            *minor_idx += 1;
        }
        Ok(list_of(&rules))
    }

    fn declare_recursors(&mut self) -> R<()> {
        let cs = self.collect_cs();
        let minors = self.collect_minor_premises();
        let nminors = minors.len();
        let nmotives = cs.len();
        let all = self.get_all_inductive_names();
        let mut minor_idx = 0;
        for d_idx in 0..self.ind_types.len() {
            let (c, indices, major) = {
                let info = &self.rec_infos[d_idx];
                (info.c.clone(), info.indices.clone(), info.major.clone())
            };
            let c_app = mk_app(&mk_app_n(&c, &indices), &major);
            let mut rec_ty = self.mk_pi(std::slice::from_ref(&major), &c_app);
            rec_ty = self.mk_pi(&indices, &rec_ty);
            rec_ty = self.mk_pi(&minors, &rec_ty);
            rec_ty = self.mk_pi(&cs, &rec_ty);
            rec_ty = self.mk_pi(&self.params, &rec_ty);
            rec_ty = infer_implicit(&rec_ty, true);
            let rules = self.mk_rec_rules(d_idx, &cs, &minors, &mut minor_idx)?;
            let rec_name = mk_rec_name(ind_type_name(&self.ind_types[d_idx]));
            let rec_lparams = self.get_rec_lparams();
            self.env.check_name_pub(&rec_name)?;
            let v = mk_recursor_val(
                &rec_name,
                &rec_lparams,
                &rec_ty,
                &all,
                self.nparams,
                self.nindices[d_idx],
                nmotives,
                nminors,
                &rules,
                self.k_target,
                self.is_unsafe,
            );
            self.env.add_core(&ConstantInfo::of_recursor_val(&v));
        }
        Ok(())
    }

    fn check_recursors(&mut self) -> R<()> {
        let cs = self.collect_cs();
        let minors = self.collect_minor_premises();
        for d_idx in 0..self.ind_types.len() {
            let rec_name = mk_rec_name(ind_type_name(&self.ind_types[d_idx]));
            let rec_ci = self.env.get(&rec_name)?;
            let rlp = self.get_rec_lparams();
            self.tc().check(rec_ci.get_type(), &rlp)?;
            drop(rlp);
            let rec_pre = mk_app_n(
                &mk_app_n(
                    &mk_app_n(&mk_const(&rec_name, &self.get_rec_levels()), &self.params),
                    &cs,
                ),
                &minors,
            );
            let d = self.ind_types[d_idx].clone();
            for cnstr in list_iter(ind_type_cnstrs(&d)) {
                let mut b_u: Vec<Obj> = Vec::new();
                let mut t = constructor_type(cnstr).clone();
                let mut i = 0;
                while is_pi(&t) {
                    if i < self.nparams {
                        let p = self.params[i].clone();
                        t = instantiate1(binding_body(&t), &p);
                    } else {
                        let l = self.mk_local_decl_for(&t);
                        b_u.push(l.clone());
                        t = instantiate1(binding_body(&t), &l);
                    }
                    i += 1;
                }
                let mut it_indices: Vec<Obj> = Vec::new();
                self.get_i_indices(&t, &mut it_indices);
                let intro_app = mk_app_n(
                    &mk_app_n(
                        &mk_const(constructor_name(cnstr), &self.levels),
                        &self.params,
                    ),
                    &b_u,
                );
                let lhs = mk_app(&mk_app_n(&rec_pre, &it_indices), &intro_app);
                let env = self.env.clone();
                let mut tcheck = self.tc();
                let expected = tcheck.infer(&lhs)?;
                let reduct = tcheck.whnf(&lhs)?;
                let actual = tcheck.infer(&reduct)?;
                if !tcheck.is_def_eq(&actual, &expected)? {
                    return Err(other(
                        &env,
                        &format!(
                            "generated recursor computation rule for '{}' is not type-preserving",
                            name_to_string(constructor_name(cnstr))
                        ),
                    ));
                }
            }
        }
        Ok(())
    }

    fn run(mut self) -> R<Environment> {
        self.env
            .check_duplicated_univ_params_pub(&self.lparams.clone())?;
        self.check_inductive_types()?;
        self.declare_inductive_types()?;
        self.check_constructors()?;
        self.declare_constructors()?;
        self.init_elim_level()?;
        self.init_k_target();
        self.mk_rec_infos()?;
        self.declare_recursors()?;
        self.check_recursors()?;
        Ok(self.env)
    }
}

/// `name_map<expr>` as an rb-map ordered by `quick_cmp` (its `for_each` order).
struct NameMap<T> {
    entries: Vec<(Obj, T)>,
}

impl<T> NameMap<T> {
    fn new() -> Self {
        NameMap {
            entries: Vec::new(),
        }
    }
    fn insert(&mut self, k: Obj, v: T) {
        match self
            .entries
            .binary_search_by(|(e, _)| name_quick_cmp(e, &k))
        {
            Ok(i) => self.entries[i] = (k, v),
            Err(i) => self.entries.insert(i, (k, v)),
        }
    }
    fn find(&self, k: &Obj) -> Option<&T> {
        self.entries
            .binary_search_by(|(e, _)| name_quick_cmp(e, k))
            .ok()
            .map(|i| &self.entries[i].1)
    }
    fn len(&self) -> usize {
        self.entries.len()
    }
}

/// `elim_nested_inductive_result`.
struct ElimNestedResult {
    ngen: NameGenerator,
    params: Vec<Obj>,
    params_lctx: LocalCtx,
    aux2nested: NameMap<Obj>,
    aux_decl: Obj,
}

impl ElimNestedResult {
    fn get_nested_if_aux_constructor(&self, aux_env: &Environment, c: &Obj) -> Option<(Obj, Obj)> {
        let info = aux_env.find(c)?;
        if !info.is_constructor() {
            return None;
        }
        let aux_i_name = info.to_constructor_val().ctor_induct().clone();
        let nested = self.aux2nested.find(&aux_i_name)?;
        Some((nested.clone(), aux_i_name))
    }

    fn restore_constructor_name(&self, aux_env: &Environment, cnstr_name: &Obj) -> R<Obj> {
        let Some(p) = self.get_nested_if_aux_constructor(aux_env, cnstr_name) else {
            return Err(other(
                aux_env,
                &format!(
                    "failed to restore nested inductive types, '{}' is not a constructor of an auxiliary type",
                    name_to_string(cnstr_name)
                ),
            ));
        };
        let i = get_app_fn(&p.0);
        if !is_const(i) {
            return Err(other(
                aux_env,
                "failed to restore nested inductive types, nested occurrence is not an inductive type application",
            ));
        }
        Ok(name_replace_prefix(cnstr_name, &p.1, const_name(i)))
    }

    fn restore_nested(
        &mut self,
        e: &Obj,
        aux_env: &Environment,
        aux_rec_name_map: Option<&NameMap<Obj>>,
    ) -> R<Obj> {
        let mut lctx = LocalCtx::new();
        let mut as_: Vec<Obj> = Vec::new();
        let pi = is_pi(e);
        let mut e = e.clone();
        for _ in 0..self.params.len() {
            if !is_pi(&e) && !is_lambda(&e) {
                return Err(other(
                    aux_env,
                    "failed to restore nested inductive types, fewer binders than parameters",
                ));
            }
            let fv = lctx.mk_local_decl(
                &mut self.ngen,
                binding_name(&e),
                binding_domain(&e),
                binding_info(&e),
            );
            as_.push(fv);
            e = instantiate1(binding_body(&e), as_.last().expect("pushed"));
        }
        let mut err: Option<Box<crate::exception::KernelError>> = None;
        let params = self.params.clone();
        let e2 = replace_offset(&e, &mut |t, _| {
            if err.is_some() {
                return Some(t.clone());
            }
            if is_const(t)
                && let Some(map) = aux_rec_name_map
                && let Some(rec_name) = map.find(const_name(t))
            {
                return Some(mk_const(rec_name, const_levels(t)));
            }
            let f = get_app_fn(t);
            if is_const(f) {
                if let Some(nested) = self.aux2nested.find(const_name(f)) {
                    let mut args: Vec<Obj> = Vec::new();
                    get_app_args(t, &mut args);
                    if args.len() < params.len() {
                        err = Some(other(
                            aux_env,
                            "failed to restore nested inductive types, auxiliary type is not applied to all parameters",
                        ));
                        return Some(t.clone());
                    }
                    let new_t =
                        instantiate_rev(&abstract_range(nested, params.len(), &params), &as_);
                    return Some(mk_app_n(&new_t, &args[params.len()..]));
                }
                if let Some((nested, aux_i_name)) =
                    self.get_nested_if_aux_constructor(aux_env, const_name(f))
                {
                    let mut args: Vec<Obj> = Vec::new();
                    get_app_args(t, &mut args);
                    if args.len() < params.len() {
                        err = Some(other(
                            aux_env,
                            "failed to restore nested inductive types, auxiliary constructor is not applied to all parameters",
                        ));
                        return Some(t.clone());
                    }
                    let new_nested =
                        instantiate_rev(&abstract_range(&nested, params.len(), &params), &as_);
                    let mut i_args: Vec<Obj> = Vec::new();
                    let i = get_app_args(&new_nested, &mut i_args).clone();
                    if !is_const(&i) {
                        err = Some(other(
                            aux_env,
                            "failed to restore nested inductive types, nested occurrence is not an inductive type application",
                        ));
                        return Some(t.clone());
                    }
                    let new_fn_name =
                        name_replace_prefix(const_name(f), &aux_i_name, const_name(&i));
                    let new_fn = mk_const(&new_fn_name, const_levels(&i));
                    let new_t = mk_app_n(&mk_app_n(&new_fn, &i_args), &args[params.len()..]);
                    return Some(new_t);
                }
            }
            None
        });
        if let Some(e) = err {
            return Err(e);
        }
        Ok(if pi {
            lctx.mk_pi(&as_, &e2, false)
        } else {
            lctx.mk_lambda(&as_, &e2, false)
        })
    }
}

/// `elim_nested_inductive_fn`.
struct ElimNestedFn<'a> {
    env: &'a Environment,
    d: &'a Obj,
    ngen: NameGenerator,
    params_lctx: LocalCtx,
    params: Vec<Obj>,
    nested_aux: Vec<(Obj, Obj)>,
    lvls: Obj,
    new_types: Vec<Obj>,
    next_idx: u32,
}

impl<'a> ElimNestedFn<'a> {
    fn new(env: &'a Environment, d: &'a Obj) -> Self {
        ElimNestedFn {
            env,
            d,
            ngen: NameGenerator::new(NESTED_FRESH.get()),
            params_lctx: LocalCtx::new(),
            params: Vec::new(),
            nested_aux: Vec::new(),
            lvls: lparams_to_levels(ind_decl_lparams(d)),
            new_types: Vec::new(),
            next_idx: 1,
        }
    }

    fn mk_unique_name(&mut self, n: &Obj) -> Obj {
        loop {
            let r = name_append_after_idx(n, self.next_idx);
            self.next_idx += 1;
            if self.env.find(&r).is_none() {
                return r;
            }
        }
    }

    fn ill_formed(&self) -> Box<crate::exception::KernelError> {
        other(
            self.env,
            "invalid nested inductive datatype, ill-formed declaration",
        )
    }

    fn replace_params(&self, e: &Obj, as_: &[Obj]) -> Obj {
        instantiate_rev(&abstract_range(e, as_.len(), as_), &self.params)
    }

    fn is_nested_inductive_app(&self, e: &Obj) -> R<Option<ConstantInfo>> {
        if !is_app(e) {
            return Ok(None);
        }
        let f = get_app_fn(e);
        if !is_const(f) {
            return Ok(None);
        }
        let Some(info) = self.env.find(const_name(f)) else {
            return Ok(None);
        };
        if !info.is_inductive() {
            return Ok(None);
        }
        let mut args: Vec<Obj> = Vec::new();
        get_app_args(e, &mut args);
        let nparams = info.to_inductive_val().ind_nparams();
        if nparams > args.len() {
            return Ok(None);
        }
        let mut is_nested = false;
        let mut loose_bvars = false;
        for a in &args[..nparams] {
            if has_loose_bvars(a) {
                loose_bvars = true;
            }
            let found = find_offset(a, &mut |t, _| {
                is_const(t)
                    && self
                        .new_types
                        .iter()
                        .any(|it| name_eq(const_name(t), ind_type_name(it)))
            });
            if found.is_some() {
                is_nested = true;
            }
        }
        if !is_nested {
            return Ok(None);
        }
        if loose_bvars {
            return Err(other(
                self.env,
                &format!(
                    "invalid nested inductive datatype '{}', nested inductive datatypes parameters cannot contain local variables.",
                    name_to_string(const_name(f))
                ),
            ));
        }
        Ok(Some(info))
    }

    fn instantiate_pi_params(&self, e: &Obj, nparams: usize, params: &[Obj]) -> R<Obj> {
        let mut e = e.clone();
        for _ in 0..nparams {
            if !is_pi(&e) {
                return Err(self.ill_formed());
            }
            e = binding_body(&e).clone();
        }
        Ok(instantiate_rev(&e, &params[..nparams]))
    }

    fn replace_if_nested(&mut self, lctx: &LocalCtx, as_: &[Obj], e: &Obj) -> R<Option<Obj>> {
        let Some(i_info) = self.is_nested_inductive_app(e)? else {
            return Ok(None);
        };
        let i_val = i_info.to_inductive_val();
        let mut args: Vec<Obj> = Vec::new();
        let f = get_app_args(e, &mut args);
        let i_name = const_name(f);
        let i_lvls = const_levels(f);
        let i_nparams = i_val.ind_nparams();
        let ias = mk_app_n(f, &args[..i_nparams]);
        let mut aux_i_name: Option<Obj> = None;
        let iparams = self.replace_params(&ias, as_);
        for (p0, p1) in &self.nested_aux {
            if is_equal(p0, &iparams) {
                aux_i_name = Some(p1.clone());
                break;
            }
        }
        if let Some(n) = aux_i_name {
            let mut aux_i = mk_const(&n, &self.lvls);
            aux_i = mk_app_n(&aux_i, as_);
            return Ok(Some(mk_app_n(&aux_i, &args[i_nparams..])));
        }
        let mut result: Option<Obj> = None;
        for j_name in list_iter(i_val.ind_all()) {
            let j_info = self.env.get(j_name)?;
            let j = mk_const(j_name, i_lvls);
            let jas = mk_app_n(&j, &args[..i_nparams]);
            let aux_j_name = {
                let nn = name_concat(NESTED.get(), j_name);
                self.mk_unique_name(&nn)
            };
            let mut aux_j_type =
                instantiate_lparams(j_info.get_type(), j_info.get_lparams(), i_lvls);
            aux_j_type = self.instantiate_pi_params(&aux_j_type, i_nparams, &args)?;
            aux_j_type = lctx.mk_pi(as_, &aux_j_type, false);
            let rp = self.replace_params(&jas, as_);
            self.nested_aux.push((rp, aux_j_name.clone()));
            if name_eq(j_name, i_name) {
                let mut aux_i = mk_const(&aux_j_name, &self.lvls);
                aux_i = mk_app_n(&aux_i, as_);
                result = Some(mk_app_n(&aux_i, &args[i_nparams..]));
            }
            let mut aux_j_constructors: Vec<Obj> = Vec::new();
            for j_cnstr_name in list_iter(j_info.to_inductive_val().ind_cnstrs()) {
                let j_cnstr_info = self.env.get(j_cnstr_name)?;
                let aux_j_cnstr_name = name_replace_prefix(j_cnstr_name, j_name, &aux_j_name);
                let mut t = instantiate_lparams(
                    j_cnstr_info.get_type(),
                    j_cnstr_info.get_lparams(),
                    i_lvls,
                );
                t = self.instantiate_pi_params(&t, i_nparams, &args)?;
                t = lctx.mk_pi(as_, &t, false);
                aux_j_constructors.push(Obj::mk_cnstr(0, &[&aux_j_cnstr_name, &t]));
            }
            let cs = list_of(&aux_j_constructors);
            self.new_types
                .push(Obj::mk_cnstr(0, &[&aux_j_name, &aux_j_type, &cs]));
        }
        Ok(result)
    }

    fn replace_all_nested(&mut self, lctx: &LocalCtx, as_: &[Obj], e: &Obj) -> R<Obj> {
        let mut err: Option<Box<crate::exception::KernelError>> = None;
        let r = replace_offset(e, &mut |t, _| {
            if err.is_some() {
                return Some(t.clone());
            }
            match self.replace_if_nested(lctx, as_, t) {
                Ok(r) => r,
                Err(e) => {
                    err = Some(e);
                    Some(t.clone())
                }
            }
        });
        match err {
            Some(e) => Err(e),
            None => Ok(r),
        }
    }

    fn get_params(
        &mut self,
        ty: &Obj,
        nparams: usize,
        lctx: &mut LocalCtx,
        params: &mut Vec<Obj>,
    ) -> R<Obj> {
        let mut ty = ty.clone();
        for _ in 0..nparams {
            if !is_pi(&ty) {
                return Err(other(
                    self.env,
                    "invalid inductive datatype declaration, incorrect number of parameters",
                ));
            }
            let fv = lctx.mk_local_decl(
                &mut self.ngen,
                binding_name(&ty),
                binding_domain(&ty),
                binding_info(&ty),
            );
            params.push(fv);
            ty = instantiate1(binding_body(&ty), params.last().expect("pushed"));
        }
        Ok(ty)
    }

    fn run(mut self) -> R<ElimNestedResult> {
        let ind_d = self.d;
        let np = ind_decl_nparams(ind_d);
        if !np.is_scalar() {
            return Err(self.ill_formed());
        }
        let d_nparams = lean_nat_small(np);
        self.new_types = list_iter(ind_decl_types(ind_d)).cloned().collect();
        if self.new_types.is_empty() {
            return Err(other(
                self.env,
                "invalid empty (mutual) inductive datatype declaration, it must contain at least one inductive type.",
            ));
        }
        let t0 = ind_type_type(&self.new_types[0]).clone();
        let mut lctx0 = std::mem::take(&mut self.params_lctx);
        let mut params0 = std::mem::take(&mut self.params);
        let r = self.get_params(&t0, d_nparams, &mut lctx0, &mut params0);
        self.params_lctx = lctx0;
        self.params = params0;
        r?;
        let mut qhead = 0;
        while qhead < self.new_types.len() {
            let ind_type = self.new_types[qhead].clone();
            let mut new_cnstrs: Vec<Obj> = Vec::new();
            for cnstr in list_iter(ind_type_cnstrs(&ind_type)) {
                let cnstr = cnstr.clone();
                let mut cnstr_type = constructor_type(&cnstr).clone();
                let mut lctx = LocalCtx::new();
                let mut as_: Vec<Obj> = Vec::new();
                cnstr_type = self.get_params(&cnstr_type, d_nparams, &mut lctx, &mut as_)?;
                let mut new_cnstr_type = self.replace_all_nested(&lctx, &as_, &cnstr_type)?;
                new_cnstr_type = lctx.mk_pi(&as_, &new_cnstr_type, false);
                new_cnstrs.push(Obj::mk_cnstr(
                    0,
                    &[constructor_name(&cnstr), &new_cnstr_type],
                ));
            }
            let cs = list_of(&new_cnstrs);
            self.new_types[qhead] = Obj::mk_cnstr(
                0,
                &[ind_type_name(&ind_type), ind_type_type(&ind_type), &cs],
            );
            qhead += 1;
        }
        let aux_decl = mk_inductive_decl(
            ind_decl_lparams(ind_d),
            np,
            &list_of(&self.new_types),
            decl_is_unsafe(ind_d),
        );
        let mut aux2nested = NameMap::new();
        for (e, n) in &self.nested_aux {
            aux2nested.insert(n.clone(), e.clone());
        }
        Ok(ElimNestedResult {
            ngen: self.ngen,
            params: self.params,
            params_lctx: self.params_lctx,
            aux2nested,
            aux_decl,
        })
    }
}

lean_obj::import! {
    fn lean_mk_inductive_decl(lparams: Obj, nparams: Obj, types: Obj, unsafe_: u8) -> Obj =
        "lean_mk_inductive_decl";
}

/// `mk_inductive_decl`.
fn mk_inductive_decl(lparams: &Obj, nparams: &Obj, types: &Obj, is_unsafe: bool) -> Obj {
    lean_mk_inductive_decl(
        lparams.clone(),
        nparams.clone(),
        types.clone(),
        u8::from(is_unsafe),
    )
}

fn mk_aux_rec_name_map(aux_env: &Environment, d: &Obj) -> R<(Obj, NameMap<Obj>)> {
    let ntypes = list_length(ind_decl_types(d));
    let main_type = list_head(ind_decl_types(d));
    let main_name = ind_type_name(main_type);
    let main_info = aux_env.get(main_name)?;
    let all_names = main_info.to_inductive_val().ind_all().clone();
    let mut old_rec_names: Vec<Obj> = Vec::new();
    let mut rec_map = NameMap::new();
    let mut next_idx = 1;
    for (i, ind_name) in list_iter(&all_names).enumerate() {
        if i >= ntypes {
            old_rec_names.push(mk_rec_name(ind_name));
            let new_rec_name = name_append_after_idx(&mk_rec_name(main_name), next_idx);
            next_idx += 1;
            rec_map.insert(old_rec_names.last().expect("pushed").clone(), new_rec_name);
        }
    }
    // `names(old_rec_names)`: a Lean list, as the C++ returns.
    Ok((list_of(&old_rec_names), rec_map))
}

fn check_no_nested_aux(env: &Environment, n: &Obj, e: &Obj) -> R<()> {
    let nested = NESTED.get();
    let found = find_offset(e, &mut |e, _| {
        (is_const(e) && name_is_prefix_of(nested, const_name(e)))
            || (is_proj(e) && name_is_prefix_of(nested, proj_sname(e)))
    });
    if found.is_some() {
        return Err(other(
            env,
            &format!(
                "invalid declaration '{}', it uses the reserved prefix '{}'",
                name_to_string(n),
                name_to_string(nested)
            ),
        ));
    }
    Ok(())
}

/// `environment::add_inductive`.
pub fn add_inductive(env: &Environment, d: &Obj) -> R<Environment> {
    for ind_type in list_iter(ind_decl_types(d)) {
        check_no_metavar_no_fvar(env, ind_type_name(ind_type), ind_type_type(ind_type))?;
        if crate::V4_37 {
            check_no_loose_bvars(env, ind_type_type(ind_type))?;
        }
        check_no_nested_aux(env, ind_type_name(ind_type), ind_type_type(ind_type))?;
        for cnstr in list_iter(ind_type_cnstrs(ind_type)) {
            check_no_metavar_no_fvar(env, constructor_name(cnstr), constructor_type(cnstr))?;
            if crate::V4_37 {
                check_no_loose_bvars(env, constructor_type(cnstr))?;
            }
            check_no_nested_aux(env, constructor_name(cnstr), constructor_type(cnstr))?;
        }
    }
    check_uniform_ind_occs(env, d)?;
    let mut res = ElimNestedFn::new(env, d).run()?;
    let nnested = res.aux2nested.len();
    let mut diag = ScopedDiagnostics::new(env, true);
    let aux_env = AddInductiveFn::new(env, diag.get(), &res.aux_decl, nnested)?.run()?;
    if nnested == 0 {
        return Ok(diag.update(aux_env));
    }
    let all_ind_names = {
        let names: Vec<Obj> = list_iter(ind_decl_types(d))
            .map(|t| ind_type_name(t).clone())
            .collect();
        list_of(&names)
    };
    let (aux_rec_names, aux_rec_name_map) = mk_aux_rec_name_map(&aux_env, d)?;
    let mut new_env = env.clone();
    let mut new_rec_names: Vec<Obj> = Vec::new();
    let mut process_rec =
        |new_env: &mut Environment, res: &mut ElimNestedResult, rec_name: &Obj| -> R<()> {
            let new_rec_name = match aux_rec_name_map.find(rec_name) {
                Some(n) => n.clone(),
                None => rec_name.clone(),
            };
            let rec_info = aux_env.get(rec_name)?;
            let new_rec_type =
                res.restore_nested(rec_info.get_type(), &aux_env, Some(&aux_rec_name_map))?;
            let rec_val = rec_info.to_recursor_val();
            let mut new_rules: Vec<Obj> = Vec::new();
            for rule in list_iter(rec_val.rec_rules()) {
                let new_rhs =
                    res.restore_nested(rule_rhs(rule), &aux_env, Some(&aux_rec_name_map))?;
                let cnstr_name = rule_cnstr(rule).clone();
                let mut new_cnstr_name = cnstr_name.clone();
                if !name_eq(&new_rec_name, rec_name) {
                    new_cnstr_name = res.restore_constructor_name(&aux_env, &cnstr_name)?;
                }
                new_rules.push(mk_recursor_rule(
                    &new_cnstr_name,
                    rule_nfields(rule),
                    &new_rhs,
                ));
            }
            new_env.check_name_pub(&new_rec_name)?;
            let v = mk_recursor_val(
                &new_rec_name,
                rec_info.get_lparams(),
                &new_rec_type,
                &all_ind_names,
                rec_val.rec_nparams(),
                rec_val.rec_nindices(),
                rec_val.rec_nmotives(),
                rec_val.rec_nminors(),
                &list_of(&new_rules),
                rec_val.rec_is_k(),
                rec_val.recursor_is_unsafe(),
            );
            new_env.add_core(&ConstantInfo::of_recursor_val(&v));
            new_rec_names.push(new_rec_name);
            Ok(())
        };
    for ind_type in list_iter(ind_decl_types(d)) {
        let ind_info = aux_env.get(ind_type_name(ind_type))?;
        let ind_val = ind_info.to_inductive_val();
        new_env.check_name_pub(ind_info.get_name())?;
        let v = mk_inductive_val(
            ind_info.get_name(),
            ind_info.get_lparams(),
            ind_info.get_type(),
            ind_val.ind_nparams(),
            ind_val.ind_nindices(),
            &all_ind_names,
            ind_val.ind_cnstrs(),
            ind_val.ind_nnested(),
            ind_val.inductive_is_rec(),
            ind_val.inductive_is_unsafe(),
            ind_val.inductive_is_reflexive(),
        );
        new_env.add_core(&ConstantInfo::of_inductive_val(&v));
        for cnstr_name in list_iter(ind_val.ind_cnstrs()) {
            let cnstr_info = aux_env.get(cnstr_name)?;
            let cnstr_val = cnstr_info.to_constructor_val();
            let new_type = res.restore_nested(cnstr_info.get_type(), &aux_env, None)?;
            new_env.check_name_pub(cnstr_info.get_name())?;
            let v = mk_constructor_val(
                cnstr_info.get_name(),
                cnstr_info.get_lparams(),
                &new_type,
                cnstr_val.ctor_induct(),
                cnstr_val.ctor_cidx(),
                cnstr_val.ctor_nparams(),
                cnstr_val.ctor_nfields(),
                cnstr_val.constructor_is_unsafe(),
            );
            new_env.add_core(&ConstantInfo::of_constructor_val(&v));
        }
        process_rec(
            &mut new_env,
            &mut res,
            &mk_rec_name(ind_type_name(ind_type)),
        )?;
    }
    for aux_rec in list_iter(&aux_rec_names) {
        process_rec(&mut new_env, &mut res, aux_rec)?;
    }
    drop(process_rec);
    let ds = if decl_is_unsafe(d) {
        DefinitionSafety::Unsafe
    } else {
        DefinitionSafety::Safe
    };
    {
        let params_lctx = res.params_lctx.clone();
        let mut tc = TypeChecker::new(&new_env, &params_lctx, diag.get(), ds);
        for (_, nested) in &res.aux2nested.entries {
            tc.check(nested, ind_decl_lparams(d))?;
        }
    }
    {
        let mut tc = TypeChecker::new_empty(&new_env, diag.get(), ds);
        for ind_type in list_iter(ind_decl_types(d)) {
            for cnstr in list_iter(ind_type_cnstrs(ind_type)) {
                let ci = new_env.get(constructor_name(cnstr))?;
                tc.check(ci.get_type(), ind_decl_lparams(d))?;
            }
        }
        for rec_name in &new_rec_names {
            let rec_info = new_env.get(rec_name)?;
            tc.check(rec_info.get_type(), rec_info.get_lparams())?;
            for rule in list_iter(rec_info.to_recursor_val().rec_rules()) {
                tc.check(rule_rhs(rule), rec_info.get_lparams())?;
            }
        }
    }
    Ok(diag.update(new_env))
}

/// `names` equality, re-exported for `add_mutual`.
pub fn lparams_eq(a: &Obj, b: &Obj) -> bool {
    names_eq(a, b)
}
