//! Port of `Lean/Elab/DeclNameGen.lean`: the base names generated for anonymous instances.

use lean_obj::LString;
use lean_types::Option as LOption;
use lean_types::init::prelude::{Name, NameApi, NameView};
use lean_types::lean::exception::Exception;
use lean_types::lean::expr::{Expr, ExprView};
use lean_types::lean::level::LevelView;
use lean_types::monad::MetaM;
use lean_types::prelude::*;
use std::collections::HashSet;

type Result<T> = core::result::Result<T, Exception>;

/// `MkNameState`: the expressions already named and the constants the name mentions.
#[derive(Default)]
struct MkNameState {
    seen: HashSet<Expr>,
    /// A `NameSet`: only membership and a fold whose order does not matter are used.
    consts: Vec<Name>,
}

impl MkNameState {
    fn insert_const(&mut self, n: Name) {
        if !self
            .consts
            .iter()
            .any(|c| lean_types::externs::init::prelude::name_beq(c, &n))
        {
            self.consts.push(n);
        }
    }
}

/// `String.capitalize`: the first character upper-cased (`Char.toUpper`, ASCII only).
fn capitalize(s: &str) -> String {
    let mut cs = s.chars();
    match cs.next() {
        Some(c) => c.to_ascii_uppercase().to_string() + cs.as_str(),
        None => String::new(),
    }
}

/// `String.decapitalize`: the first character lower-cased (`Char.toLower`, ASCII only).
fn decapitalize(s: &str) -> String {
    let mut cs = s.chars();
    match cs.next() {
        Some(c) => c.to_ascii_lowercase().to_string() + cs.as_str(),
        None => String::new(),
    }
}

/// `mkBaseNameCore.visit e omitTopForall`: `""` for an expression already named.
fn core_visit(st: &mut MkNameState, e: &Expr, omit_top_forall: bool) -> String {
    if st.seen.contains(e) {
        return String::new();
    }
    let s = core_visit_prime(st, e, omit_top_forall);
    st.seen.insert(e.clone());
    s
}

/// `mkBaseNameCore.visit' e omitTopForall`.
fn core_visit_prime(st: &mut MkNameState, e: &Expr, omit_top_forall: bool) -> String {
    match e.view() {
        ExprView::Const { decl_name, .. } => {
            st.insert_const(decl_name.clone());
            match slean_init::core_data::init::prelude::name_erase_macro_scopes(decl_name).view() {
                NameView::Str { str, .. } => capitalize(str.as_str()),
                _ => String::new(),
            }
        }
        ExprView::App { r#fn, arg } => {
            let (f, x) = (r#fn.clone(), arg.clone());
            let a = core_visit(st, &f, false);
            a + &core_visit(st, &x, false)
        }
        ExprView::ForallE {
            binder_type, body, ..
        } => {
            let (ty, body) = (binder_type.clone(), body.clone());
            let sty = core_visit(st, &ty, false);
            if omit_top_forall && sty.is_empty() {
                core_visit(st, &body, true)
            } else {
                "Forall".to_string() + &sty + &core_visit(st, &body, false)
            }
        }
        ExprView::Sort { u } => match u.view() {
            LevelView::Zero => "Prop".to_string(),
            LevelView::Succ { .. } => "Type".to_string(),
            _ => "Sort".to_string(),
        },
        _ => String::new(),
    }
}

/// `mkBaseNameAux.visit e`: the top-level foralls named with `Of`.
fn aux_visit(st: &mut MkNameState, e: &Expr) -> (Vec<String>, String) {
    match e.view() {
        ExprView::ForallE {
            binder_type, body, ..
        } => {
            let (ty, body) = (binder_type.clone(), body.clone());
            let (mut foralls, sb) = aux_visit(st, &body);
            let s = core_visit(st, &ty, true);
            if s.is_empty() {
                (foralls, sb)
            } else {
                foralls.insert(0, "Of".to_string() + &s);
                (foralls, sb)
            }
        }
        _ => (Vec::new(), core_visit(st, e, false)),
    }
}

/// `mkBaseNameAux e`.
fn mk_base_name_aux(st: &mut MkNameState, e: &Expr) -> String {
    let (foralls, sb) = aux_visit(st, e);
    sb + &foralls.concat()
}

/// `visitNamespace ns`: every prefix of `ns` that is a constant counts as already seen.
fn visit_namespace(m: &mut MetaM<'_>, st: &mut MkNameState, ns: Name) {
    use lean_types::lean::core_m::StateApi as _;
    let mut ns = ns;
    loop {
        let next = match ns.view() {
            NameView::Anonymous => return,
            NameView::Num { pre, .. } => pre.clone(),
            NameView::Str { pre, .. } => {
                let pre = pre.clone();
                let env = m.inner().with_state(|s| s.env().clone());
                if crate::env::environment::contains(env, ns.clone(), true) {
                    st.seen.insert(Expr::r#const(
                        ns.clone(),
                        lean_types::List::from_vec(vec![]),
                    ));
                    st.insert_const(ns.clone());
                }
                pre
            }
        };
        ns = next;
    }
}

/// `mkBaseName e`: the base name of the winnowed type, seeded with the current namespace.
fn mk_base_name(m: &mut MetaM<'_>, st: &mut MkNameState, e: Expr) -> Result<String> {
    use lean_types::lean::core_m::{ColdApi as _, ContextApi as _};
    let e = ::lean_obj::retype(crate::elab::app::instantiate_mvars_meta_spec(m, e)?);
    let ns = m.inner().ctx().to_cold().curr_namespace().clone();
    visit_namespace(m, st, ns);
    let e = winnow_expr(m, e)?;
    Ok(mk_base_name_aux(st, &e))
}

/// `moduleToSuffix mod`: `Lean.Elab.DefView` becomes `_lean_elab_defView`.
#[lean_obj::lean_export(
    "_private.Lean.Elab.DeclNameGen.0.Lean.Elab.Command.NameGen.moduleToSuffix"
)]
pub fn module_to_suffix(n: Name) -> LString {
    fn go(n: &Name, out: &mut String) {
        match n.view() {
            NameView::Anonymous => {}
            NameView::Num { pre, .. } => go(pre, out),
            NameView::Str { pre, str } => {
                go(pre, out);
                out.push('_');
                out.push_str(&decapitalize(str.as_str()));
            }
        }
    }
    let mut out = String::new();
    go(&n, &mut out);
    LString::new(&out)
}

/// Whether `e` mentions a constant whose name has macro scopes.
fn has_macro_scoped_const(e: &Expr) -> bool {
    match e.view() {
        ExprView::Const { decl_name, .. } => {
            slean_init::core_data::init::prelude::name_has_macro_scopes(decl_name)
        }
        ExprView::App { r#fn, arg } => has_macro_scoped_const(r#fn) || has_macro_scoped_const(arg),
        ExprView::Lam {
            binder_type, body, ..
        }
        | ExprView::ForallE {
            binder_type, body, ..
        } => has_macro_scoped_const(binder_type) || has_macro_scoped_const(body),
        ExprView::LetE {
            r#type,
            value,
            body,
            ..
        } => {
            has_macro_scoped_const(r#type)
                || has_macro_scoped_const(value)
                || has_macro_scoped_const(body)
        }
        ExprView::Mdata { expr, .. } => has_macro_scoped_const(expr),
        ExprView::Proj { r#struct, .. } => has_macro_scoped_const(r#struct),
        _ => false,
    }
}

/// `NameGen.mkBaseNameWithSuffix pre type`: an informative base name for a term of type `type`,
/// suffixed with the project's module name unless it mentions a declaration of this module or
/// project (fresh macro scopes when the type mentions a macro-scoped constant).
#[lean_obj::lean_export("Lean.Elab.Command.NameGen.mkBaseNameWithSuffix", boxed)]
pub fn mk_base_name_with_suffix(m: &mut MetaM<'_>, pre: LString, ty: Expr) -> Result<Name> {
    use lean_types::OptionApi;
    use lean_types::lean::core_m::StateApi as _;
    let mut st = MkNameState::default();
    let name = mk_base_name(m, &mut st, ty.clone())?;
    let name = pre.as_str().to_string() + &name;
    let env = m.inner().with_state(|s| s.env().clone());
    let project = slean_init::core_data::init::meta::defs::name_get_root(
        &crate::env::environment::main_module(&env),
    );
    let mut modules: Vec<LOption<Name>> = Vec::with_capacity(st.consts.len());
    for c in &st.consts {
        modules.push(crate::elab::info_tree::util::find_module_of(m, c.clone())?);
    }
    let is_module_local = modules.iter().any(|md| md.get().is_none());
    let is_project_local = is_module_local
        || modules.iter().any(|md| match md.get() {
            Some(md) => lean_types::externs::init::prelude::name_beq(
                &slean_init::core_data::init::meta::defs::name_get_root(md),
                &project,
            ),
            None => false,
        });
    let s = if !is_project_local {
        name + module_to_suffix(project.clone()).as_str()
    } else {
        name
    };
    let name = Name::str(Name::anonymous(), LString::new(&s));
    if has_macro_scoped_const(&ty) {
        crate::env::core_m_ops::mk_fresh_user_name(m.inner_mut(), name)
    } else {
        Ok(name)
    }
}

/// `getParentProjArg e`: the structure projected by `e` when `e` is a full application of a
/// projection to a parent structure (a subobject field).
#[lean_obj::lean_export("_private.Lean.Elab.DeclNameGen.0.Lean.Elab.Command.NameGen.getParentProjArg", boxed, red_arg(x0 borrowed, x4 borrowed, void), red_arg_boxed)]
pub fn get_parent_proj_arg(m: &mut MetaM<'_>, e: &Expr) -> Result<LOption<Expr>> {
    let e = e.clone();
    use lean_types::OptionApi;
    use lean_types::lean::core_m::StateApi as _;
    use lean_types::lean::declaration::{ConstantInfoView, ConstructorValApi};
    use lean_types::lean::proj_fns::ProjectionFunctionInfoApi;
    let head = crate::data::vocab::expr::get_app_fn(&e);
    let ExprView::Const { decl_name: c, .. } = head.view() else {
        return Ok(LOption::none());
    };
    let NameView::Str { str: field, .. } = c.view() else {
        return Ok(LOption::none());
    };
    let field = field.clone();
    let env = m.inner().with_state(|s| s.env().clone());
    let Some(info) = crate::core::proj_fns::get_projection_fn_info_q(env.clone(), c.clone())
        .get()
        .cloned()
    else {
        return Ok(LOption::none());
    };
    let num_args = crate::data::vocab::expr::get_app_num_args(&e).to_u64();
    if num_args != info.num_params().to_u64().map(|n| n + 1) {
        return Ok(LOption::none());
    }
    let found = crate::env::environment::find_q(env.clone(), info.ctor_name().clone(), false);
    let Some(ci) = found.get().cloned() else {
        return Ok(LOption::none());
    };
    let ConstantInfoView::CtorInfo { val: c_val } = ci.view() else {
        return Ok(LOption::none());
    };
    let induct = c_val.induct().clone();
    if crate::env::structure::is_subobject_field_q(
        env,
        induct,
        slean_init::core_data::init::prelude::name_mk_simple(field),
    )
    .get()
    .is_none()
    {
        return Ok(LOption::none());
    }
    Ok(LOption::some(crate::data::vocab::expr::app_arg_bang(&e)))
}

/// An expression up to `Expr`'s `BEq` (`eqv`) and `Hashable` instances (a `HashMap Expr _` key).
struct ExprKey(Expr);
impl PartialEq for ExprKey {
    fn eq(&self, o: &Self) -> bool {
        slean_leanobj::expr_eq::expr_eqv(&self.0, &o.0)
    }
}
impl Eq for ExprKey {}
impl std::hash::Hash for ExprKey {
    fn hash<H: std::hash::Hasher>(&self, h: &mut H) {
        h.write_u64(lean_types::expr_data::ExprDataApi::hash(&self.0));
    }
}

/// `winnowExpr e`: `e` with universes and the arguments that do not matter for naming removed
/// (proofs and unmentionable subterms become `.bvar 0`; the result may have loose fvars).
#[lean_obj::lean_export(
    "_private.Lean.Elab.DeclNameGen.0.Lean.Elab.Command.NameGen.winnowExpr",
    boxed
)]
pub fn winnow_expr(m: &mut MetaM<'_>, e: Expr) -> Result<Expr> {
    let mut cache = std::collections::HashMap::new();
    winnow_visit(m, &mut cache, &e)
}

/// `winnowExpr.visit e` (`checkCache` over the `MonadCacheT Expr Expr` cache).
fn winnow_visit(
    m: &mut MetaM<'_>,
    cache: &mut std::collections::HashMap<ExprKey, Expr>,
    e: &Expr,
) -> Result<Expr> {
    if let Some(r) = cache.get(&ExprKey(e.clone())) {
        return Ok(r.clone());
    }
    let r = winnow_visit_core(m, cache, e)?;
    cache.insert(ExprKey(e.clone()), r.clone());
    Ok(r)
}

fn winnow_visit_core(
    m: &mut MetaM<'_>,
    cache: &mut std::collections::HashMap<ExprKey, Expr>,
    e: &Expr,
) -> Result<Expr> {
    use lean_types::OptionApi;
    use lean_types::lean::expr::BinderInfo;
    let bvar0 = || crate::data::vocab::expr::mk_bvar(lean_obj::Nat::from_u64(0));
    if crate::meta::infer_type::exports::is_proof(m, e.clone())? {
        return Ok(bvar0());
    }
    match e.view() {
        ExprView::App { .. } => {
            if let Some(e2) = get_parent_proj_arg(m, &e.clone())?.get().cloned() {
                return winnow_visit(m, cache, &e2);
            }
            let f = crate::data::vocab::expr::get_app_fn(e);
            let args = crate::data::vocab::expr::get_app_args(e.clone());
            let mut fty = crate::meta::infer_type::exports::infer_type_imp(m, f.clone())?;
            let mut j: u64 = 0;
            let mut e2 = winnow_visit(m, cache, &f)?;
            for (i, arg) in args.iter().enumerate() {
                if !matches!(fty.view(), ExprView::ForallE { .. }) {
                    let inst = slean_leanobj::instantiate::instantiate_rev_range(
                        &fty,
                        &lean_obj::Nat::from_u64(j),
                        &lean_obj::Nat::from_u64(i as u64),
                        &args,
                    );
                    fty = crate::elab::port_util::whnf_all(m, inst)?;
                    j = i as u64;
                }
                let ExprView::ForallE {
                    body, binder_info, ..
                } = fty.view()
                else {
                    return crate::elab::port_util::throw_error(
                        m,
                        crate::elab::port_util::text("failed"),
                    );
                };
                let (body, bi) = (body.clone(), binder_info);
                fty = body;
                let relevant = bi == BinderInfo::Default
                    || (!matches!(arg.view(), ExprView::Sort { .. })
                        && crate::meta::infer_type::exports::is_type_former(m, arg.clone())?);
                if relevant && !crate::meta::infer_type::exports::is_proof(m, arg.clone())? {
                    let a = winnow_visit(m, cache, arg)?;
                    e2 = crate::data::vocab::expr::mk_app(e2, a);
                }
            }
            Ok(e2)
        }
        ExprView::ForallE {
            binder_name,
            binder_type,
            body,
            binder_info,
        } => {
            let (n, ty, body, bi) = (
                binder_name.clone(),
                binder_type.clone(),
                body.clone(),
                binder_info,
            );
            let (ctx, arg) =
                crate::elab::port_util::local_decl_ctx(m, n.clone(), bi as u8, ty.clone(), 0)?;
            m.with_ctx(&ctx, |m| {
                let ty2 = if crate::data::vocab::expr::has_loose_bvars(&body) {
                    bvar0()
                } else {
                    winnow_visit(m, cache, &ty)?
                };
                let b = winnow_visit(
                    m,
                    cache,
                    &slean_leanobj::instantiate::instantiate1(&body, &arg),
                )?;
                Ok(crate::data::vocab::expr::mk_forall(
                    n,
                    lean_types::lean::expr::BinderInfo::from_repr(bi as u8),
                    ty2,
                    b,
                ))
            })
        }
        ExprView::Lam {
            binder_name,
            binder_type,
            body,
            binder_info,
        } => {
            if let Some(e2) = crate::data::vocab::expr2::eta_expanded_strict_q(e.clone())
                .get()
                .cloned()
            {
                return winnow_visit(m, cache, &e2);
            }
            let (n, ty, body, bi) = (
                binder_name.clone(),
                binder_type.clone(),
                body.clone(),
                binder_info,
            );
            let (ctx, arg) = crate::elab::port_util::local_decl_ctx(m, n, bi as u8, ty, 0)?;
            m.with_ctx(&ctx, |m| {
                winnow_visit(
                    m,
                    cache,
                    &slean_leanobj::instantiate::instantiate1(&body, &arg),
                )
            })
        }
        ExprView::LetE { value, body, .. } => {
            let b = slean_leanobj::instantiate::instantiate1(body, value);
            winnow_visit(m, cache, &b)
        }
        ExprView::Sort { u } => {
            let l = match u.view() {
                LevelView::Zero => crate::lean_globals::lean::level::LEVEL_ZERO.get().clone(),
                LevelView::Succ { .. } => crate::lean_globals::lean::level::LEVEL_ONE.get().clone(),
                _ => crate::data::vocab::level::mk_level_param(Name::str(
                    Name::anonymous(),
                    LString::new("u"),
                )),
            };
            Ok(crate::data::vocab::expr::mk_sort(l))
        }
        ExprView::Const { decl_name, .. } => Ok(crate::data::vocab::expr::mk_const(
            decl_name.clone(),
            lean_types::ListApi::from_vec(Vec::new()),
        )),
        ExprView::Mdata { expr, .. } => {
            let x = expr.clone();
            winnow_visit(m, cache, &x)
        }
        _ => Ok(bvar0()),
    }
}

/// `NameGen.mkBaseNameWithSuffix' pre binders type`: `mkBaseNameWithSuffix` on the elaborated
/// binders and type (a fresh `pre` when they do not elaborate), made unused (`mkUnusedBaseName`).
#[lean_obj::lean_export("Lean.Elab.Command.NameGen.mkBaseNameWithSuffix'", boxed)]
pub fn mk_base_name_with_suffix_prime(
    m: &mut lean_types::monad::TermM<'_>,
    pre: LString,
    binders: lean_obj::LArray<lean_types::init::prelude::Syntax>,
    ty: lean_types::init::prelude::Syntax,
) -> Result<Name> {
    use lean_obj::Value;
    use lean_types::lean::elab::term::term_elab_m::ContextApi as _;
    use lean_types::monad::TermFamily;
    let (pre2, ty2) = (pre.clone(), ty.clone());
    let attempt = (|| -> Result<Name> {
        let (body, _scope_body) =
            crate::elab::scoped::scoped_monadic_fn::<TermFamily>(0, move |m, _| {
                let (pre3, ty3) = (pre2.clone(), ty2.clone());
                let (k, _scope_k) =
                    crate::elab::scoped::scoped_monadic_fn::<TermFamily>(1, move |m, args| {
                        let binds = lean_obj::LArray::<Expr>::from_obj(
                            args.into_iter().next().expect("the binders"),
                        );
                        let ctx = m.ctx().clone().with_err_to_sorry(false);
                        let (pre4, ty4) = (pre3.clone(), ty3.clone());
                        m.with_ctx(&ctx, move |m| {
                            let t = crate::elab::term::term_elab_m::elab_type(m, ty4)?;
                            let fty = crate::meta::binding::exports::mk_forall_fvars(
                                m.inner_mut(),
                                &binds,
                                t,
                                false,
                                true,
                                true,
                                lean_types::lean::expr::BinderInfo::Implicit,
                            )?;
                            mk_base_name_with_suffix(m.inner_mut(), pre4, fty)
                        })
                        .map(|n| n.into_obj())
                        .map_err(|e| e.into_obj())
                    });
                crate::elab::binders::elab_binders(m, binders.clone(), k.into_obj())
                    .map(|n| n.into_obj())
                    .map_err(|e| e.into_obj())
            });
        ::lean_obj::retype_result(crate::elab::term::term_elab_m::with_auto_bound_implicit(
            m,
            body.into_obj(),
        ))
    })();
    let name = match attempt {
        Ok(n) => n,
        Err(ex) => {
            if crate::env::exception::is_interrupt(&ex)
                || crate::env::core_m::is_runtime(ex.clone())
            {
                return Err(ex);
            }
            let base = slean_init::core_data::init::prelude::name_mk_simple(pre);
            crate::env::core_m_ops::mk_fresh_user_name(m.inner_mut().inner_mut(), base)?
        }
    };
    let (action, _scope_action) = crate::elab::scoped::scoped_fn(2, move |args| {
        let mut it = args.into_iter();
        let ctx = lean_types::init::prelude::Context::from_obj(it.next().expect("macro context"));
        let st = lean_types::init::prelude::State::from_obj(it.next().expect("macro state"));
        crate::elab::util::mk_unused_base_name(name.clone(), &ctx, st).into_obj()
    });
    let r = crate::elab::util::lift_macro_m(m, &action.into_obj())?;
    Ok(Name::from_obj(r))
}

/// `mkInstanceName binders type`: an instance name from the binders and type, the command state
/// restored afterwards (`try runTermElabM ... finally set savedState`).
#[lean_obj::lean_export("Lean.Elab.Command.mkInstanceName", boxed)]
pub fn mk_instance_name(
    m: &mut lean_types::monad::CommandM<'_>,
    binders: lean_obj::LArray<lean_types::init::prelude::Syntax>,
    ty: lean_types::init::prelude::Syntax,
) -> Result<Name> {
    use lean_obj::Value;
    let saved = m.with_state(|s| s.clone());
    let (k, _scope_k) = crate::elab::scoped::scoped_monadic_fn::<lean_types::monad::TermFamily>(
        1,
        move |m, _vars| {
            mk_base_name_with_suffix_prime(m, LString::new("inst"), binders.clone(), ty.clone())
                .map(|n| n.into_obj())
                .map_err(|e| e.into_obj())
        },
    );
    let r = crate::elab::command::run_term_elab_m_as::<Name>(m, k.into_obj());
    m.state().set(saved);
    r
}

/// `hasNameCollision env declName additionalConstants` (`Lean/Elab/Util.lean`, Lean v4.38.0-rc2):
/// `declName`, its private version or its user name is declared (in the private scope) or in
/// `additional`.
pub fn has_name_collision(
    env: &lean_types::lean::environment::LeanEnvironment,
    decl_name: &Name,
    additional: &dyn Fn(&Name) -> bool,
) -> bool {
    let env = crate::env::environment::set_exporting(env.clone(), false);
    let p = |n: &Name| crate::env::environment::contains_name(&env, n, false) || additional(n);
    p(decl_name)
        || p(&crate::core::modifiers::mk_private_name(
            &env,
            decl_name.clone(),
        ))
        || crate::core::private_name::private_to_user_name_q(decl_name.clone())
            .get()
            .is_some_and(p)
}

/// `findUnusedName name avoid` (`Lean/Elab/Util.lean`): `name`, else the first `name_i` (`i ≥ 1`,
/// `appendIndexAfter`) that `avoid` accepts; unlike `mkUnusedBaseName`, without the current
/// namespace.
pub fn find_unused_name(
    env: &lean_types::lean::environment::LeanEnvironment,
    name: Name,
    avoid: &dyn Fn(&lean_types::lean::environment::LeanEnvironment, &Name) -> bool,
) -> Name {
    if !avoid(env, &name) {
        return name;
    }
    let mut idx = 1usize;
    loop {
        let n = slean_init::core_data::init::meta::defs::name_append_index_after(
            name.clone(),
            lean_obj::Nat::small(idx),
        );
        if !avoid(env, &n) {
            return n;
        }
        idx += 1;
    }
}

/// `mkInstanceNameOfType type avoid`: the fully qualified name of an instance generated by meta
/// code with type `type`: `mkBaseNameWithSuffix "inst" type` in the current namespace, made unused
/// with `avoid` (`findUnusedName`), and private when `type` refers to a private constant.
pub fn mk_instance_name_of_type(
    m: &mut lean_types::monad::TermM<'_>,
    ty: &Expr,
    avoid: &dyn Fn(&lean_types::lean::environment::LeanEnvironment, &Name) -> bool,
) -> Result<Name> {
    use lean_types::lean::core_m::{ColdApi as _, ContextApi as _};
    let base = mk_base_name_with_suffix(m.inner_mut(), LString::new("inst"), ty.clone())?;
    let ns = m.inner().inner().ctx().to_cold().curr_namespace().clone();
    let env = crate::meta::basic::MetaOps::env(m.inner_mut());
    let name = slean_init::core_data::init::prelude::name_append(ns, base);
    let refers_private = {
        let p = lean_obj::closure::Closure::from_fn_local(1, |a| {
            let e = <Expr as lean_obj::Value>::from_obj(a[0].clone());
            let private = matches!(e.view(), ExprView::Const { decl_name, .. }
                if crate::core::private_name::is_private_name(decl_name));
            lean_obj::Obj::boxed(private as usize)
        });
        crate::data::util::find_expr::find_q(&lean_obj::Value::into_obj(p), ty)
            .get()
            .is_some()
    };
    // Lean v4.38.0-rc2: the name is made private before an unused one is looked for.
    let name = if refers_private {
        crate::core::modifiers::mk_private_name(&env, name)
    } else {
        name
    };
    Ok(find_unused_name(&env, name, avoid))
}

/// `mkInstanceNameOfType type avoid` for a compiled `avoid : Environment → Name → Bool`.
#[lean_obj::lean_export("Lean.Elab.Command.mkInstanceNameOfType", boxed)]
pub fn mk_instance_name_of_type_entry(
    m: &mut lean_types::monad::MetaM<'_>,
    ty: Expr,
    avoid: lean_obj::Obj,
) -> Result<Name> {
    use lean_obj::Value;
    let avoid = lean_obj::closure::Closure::from_obj(avoid);
    let term_ctx = crate::elab::port_util::default_term_context();
    let term_st = crate::lean_globals::lean::elab::term::term_elab_m::INST_INHABITED_STATE_DEFAULT
        .get()
        .clone();
    use lean_obj::monad::MonadHandle as _;
    let (r, _) = lean_obj::monad::Layer::run(&term_ctx, term_st, m.reborrow(), |tm| {
        mk_instance_name_of_type(&mut tm.reborrow(), &ty, &|env, n| {
            lean_obj::Obj::unbox(&avoid.apply2(env.clone().into_obj(), n.clone().into_obj()))
                == Some(1)
        })
    });
    r
}

// ----- `mkBaseNameCore` over `MkNameM` (`StateRefT MkNameState MetaM`, lean-types'
// `DeclMkNameM`): the state's `seen` (`ExprSet`) and `consts` (`NameSet`, ordered by
// `Name.quickCmp`) updated as Lean updates them

type MkNameH<'a> = lean_types::monad::DeclMkNameM<'a>;

/// `mkBaseNameCore.visit e omitTopForall`: `""` for an expression already seen, else its name,
/// the expression then seen.
fn lean_core_visit(h: &mut MkNameH<'_>, e: &Expr, omit_top_forall: bool) -> String {
    use lean_types::lean::elab::decl_name_gen::MkNameStateApi as _;
    use slean_rt::containers::HashSetExt;
    if h.get_state().seen().contains(e) {
        return String::new();
    }
    let s = lean_core_visit_prime(h, e, omit_top_forall);
    let e = e.clone();
    h.state().update(|st| {
        let seen = st.seen().clone().insert(e);
        st.with_seen(seen)
    });
    s
}

/// `mkBaseNameCore.visit' e omitTopForall`.
fn lean_core_visit_prime(h: &mut MkNameH<'_>, e: &Expr, omit_top_forall: bool) -> String {
    use lean_types::lean::elab::decl_name_gen::MkNameStateApi as _;
    use slean_rt::containers::TreeSetExt;
    match e.view() {
        ExprView::Const { decl_name, .. } => {
            let n = decl_name.clone();
            h.state().update(|st| {
                let consts = st.consts().clone().insert(
                    |a: &Name, b: &Name| slean_rt::containers::name::quick_cmp(a, b),
                    n,
                );
                st.with_consts(consts)
            });
            match slean_init::core_data::init::prelude::name_erase_macro_scopes(decl_name).view() {
                NameView::Str { str, .. } => capitalize(str.as_str()),
                _ => String::new(),
            }
        }
        ExprView::App { r#fn, arg } => {
            let (f, x) = (r#fn.clone(), arg.clone());
            let a = lean_core_visit(h, &f, false);
            a + &lean_core_visit(h, &x, false)
        }
        ExprView::ForallE {
            binder_type, body, ..
        } => {
            let (ty, body) = (binder_type.clone(), body.clone());
            let sty = lean_core_visit(h, &ty, false);
            if omit_top_forall && sty.is_empty() {
                lean_core_visit(h, &body, true)
            } else {
                "Forall".to_string() + &sty + &lean_core_visit(h, &body, false)
            }
        }
        ExprView::Sort { u } => match u.view() {
            LevelView::Zero => "Prop".to_string(),
            LevelView::Succ { .. } => "Type".to_string(),
            _ => "Sort".to_string(),
        },
        _ => String::new(),
    }
}

/// Port entries of `mkBaseNameCore` and its `visit`/`visit'`.
pub mod mk_base_name_core_entries {
    use super::*;

    /// `mkBaseNameCore e omitTopForall`.
    #[lean_obj::lean_export("_private.Lean.Elab.DeclNameGen.0.Lean.Elab.Command.NameGen.mkBaseNameCore", monad = DeclMkNameM, boxed)]
    pub fn mk_base_name_core(
        h: &mut MkNameH<'_>,
        e: Expr,
        omit_top_forall: bool,
    ) -> Result<LString> {
        Ok(LString::new(&lean_core_visit(h, &e, omit_top_forall)))
    }
    /// `mkBaseNameCore.visit e omitTopForall`.
    #[lean_obj::lean_export("_private.Lean.Elab.DeclNameGen.0.Lean.Elab.Command.NameGen.mkBaseNameCore.visit", monad = DeclMkNameM, boxed)]
    pub fn visit(h: &mut MkNameH<'_>, e: Expr, omit_top_forall: bool) -> Result<LString> {
        Ok(LString::new(&lean_core_visit(h, &e, omit_top_forall)))
    }
    /// `mkBaseNameCore.visit' e omitTopForall`.
    #[lean_obj::lean_export("_private.Lean.Elab.DeclNameGen.0.Lean.Elab.Command.NameGen.mkBaseNameCore.visit'", monad = DeclMkNameM, boxed)]
    pub fn visit_prime(h: &mut MkNameH<'_>, e: Expr, omit_top_forall: bool) -> Result<LString> {
        Ok(LString::new(&lean_core_visit_prime(h, &e, omit_top_forall)))
    }
}
