//! Port of Lean v4.37.0's `src/Lean/Meta/Tactic/Simp/Attr.lean` (Copyright Microsoft
//! Corporation, Apache 2.0) on SAFETY.md's safe API: `addDeclToUnfold`, what `@[simp]` on a
//! definition adds to a simp set (its equation lemmas and the declarations to unfold), and the
//! attribute registration (`mkSimpAttr`, an automation attribute).

#![forbid(unsafe_code)]

use crate::core::rt::views::*;
use crate::m;
use crate::meta::basic::MetaOps;
use lean_obj::{LArray, Nat};
use lean_types::lean::environment::ConstantKind;
use lean_types::lean::meta::tactic::simp::simp_theorems::SimpEntry;
use lean_types::monad::MetaM;

type R<T> = crate::meta::imports::MetaResult<T>;

/// `ext.add entry attrKind` in `MetaM` (`ScopedEnvExtension.add`; `modifyEnv` resets the caches).
pub(crate) fn ext_add(m: &mut MetaM<'_>, ext: &lean_obj::Obj, entry: SimpEntry, attr_kind: u8) {
    ext_add_entry(m, ext, entry, attr_kind)
}

/// `ext.add entry attrKind` for any scoped extension and entry type: a global, local or scoped
/// (current namespace) entry.
pub(crate) fn ext_add_entry<E: lean_obj::Value>(
    m: &mut MetaM<'_>,
    ext: &lean_obj::Obj,
    entry: E,
    attr_kind: u8,
) {
    use lean_types::lean::scoped_env_extension::ScopedEnvExtension;
    let ext: ScopedEnvExtension<lean_obj::Obj, E, lean_obj::Obj> =
        ScopedEnvExtension::from_obj(ext.clone());
    match attr_kind {
        0 => crate::meta::imports::meta_modify_env(m, |env| {
            crate::env::scoped_env_extension::add_entry(ext, env, entry)
        }),
        1 => crate::meta::imports::meta_modify_env(m, |env| {
            crate::env::scoped_env_extension::add_local_entry(ext, env, entry)
        }),
        _ => {
            use lean_types::lean::core_m::{ColdApi as _, ContextApi as _};
            let ns = m.inner().ctx().to_cold().curr_namespace().clone();
            crate::meta::imports::meta_modify_env(m, |env| {
                crate::env::scoped_env_extension::add_scoped_entry(ext, env, ns, entry)
            })
        }
    }
}

/// `addDeclToUnfold ext declName post inv prio attrKind`.
pub fn add_decl_to_unfold(
    m: &mut MetaM<'_>,
    ext: &lean_obj::Obj,
    decl_name: &Name,
    post: bool,
    inv: bool,
    prio: &Nat,
    attr_kind: u8,
) -> R<bool> {
    let kind =
        crate::core::original_const_kind::get_original_const_kind_q(m.env(), decl_name.clone());
    if !matches!(kind.get().map(|k| k.get()), Some(ConstantKind::Defn)) {
        return Ok(false);
    }
    if inv {
        let msg = m!(
            "Invalid `←` modifier: `",
            crate::data::vocab::message_format::of_const_name_port(decl_name.clone(), false),
            "` is a declaration name to be unfolded"
        );
        let note = crate::data::vocab::message::message_note(m!(
            "The simplifier will automatically unfold definitions marked with the `[simp]` attribute, but it will not \"refold\" them"
        ));
        return crate::meta::imports::throw_error_meta(m, m!(msg, note));
    }
    if crate::simp::simp_theorems::exports::ignore_equations(m.core_mut(), decl_name.clone())? {
        ext_add(m, ext, SimpEntry::to_unfold(decl_name.clone()), attr_kind);
    } else if let Some(eqns) = crate::meta::eqns::exports::get_eqns_for_q(m, decl_name.clone())?
        .get()
        .cloned()
    {
        for eqn in eqns.iter() {
            crate::simp::simp_theorems::meta_add_simp_theorem(
                m,
                ext,
                eqn,
                post,
                false,
                attr_kind,
                prio.clone(),
            )?;
        }
        ext_add(
            m,
            ext,
            SimpEntry::to_unfold_thms(decl_name.clone(), eqns.clone()),
            attr_kind,
        );
        if crate::simp::simp_theorems::exports::unfold_even_with_eqns(
            m.core_mut(),
            decl_name.clone(),
        )? {
            ext_add(m, ext, SimpEntry::to_unfold(decl_name.clone()), attr_kind);
        }
    } else {
        ext_add(m, ext, SimpEntry::to_unfold(decl_name.clone()), attr_kind);
    }
    Ok(true)
}

/// The compiled entries.
/// `getSimpTheorems`.
pub fn get_simp_theorems(
    m: &mut crate::core::rt::core_m::CoreM<'_>,
) -> crate::core::rt::core_m::CoreResult<
    lean_types::lean::meta::tactic::simp::simp_theorems::SimpTheorems,
> {
    use crate::core::rt::core_m::CoreOps as _;
    Ok(crate::simp::simp_theorems::simp_extension_state(
        crate::lean_globals::lean::meta::tactic::simp::attr::SIMP_EXTENSION.get(),
        m.env(),
    ))
}

/// `getSEvalTheorems`.
pub fn get_s_eval_theorems(
    m: &mut crate::core::rt::core_m::CoreM<'_>,
) -> crate::core::rt::core_m::CoreResult<
    lean_types::lean::meta::tactic::simp::simp_theorems::SimpTheorems,
> {
    use crate::core::rt::core_m::CoreOps as _;
    Ok(crate::simp::simp_theorems::simp_extension_state(
        crate::lean_globals::lean::meta::tactic::simp::attr::SEVAL_SIMP_EXTENSION.get(),
        m.env(),
    ))
}

/// `Simp.Context.mkDefault`.
pub fn context_mk_default(
    m: &mut MetaM<'_>,
) -> crate::meta::imports::MetaResult<lean_types::lean::meta::tactic::simp::types::Context> {
    let thms = get_simp_theorems(m.core_mut())?;
    let congr =
        crate::simp::simp_congr_theorems::exports::get_simp_congr_theorems_core(m.core_mut())?;
    let config = slean_init::lean_globals::init::meta_types::INST_INHABITED_CONFIG_DEFAULT
        .get()
        .clone();
    crate::simp::types::exports::mk_context(
        m,
        config,
        LArray::from_vec(vec![thms]),
        congr,
        crate::lean_globals::lean::data::options::EMPTY
            .get()
            .clone(),
    )
}

pub mod exports {

    use crate::core::rt::core_m::CoreM;

    crate::static_name! {
        N_SIMP_POST = "Lean.Parser.Tactic.simpPost";
    }

    lean_obj::import! {
        // mkSimpAttr's automation guard, add/erase functions and the erase's state replacement.
        pap fn guard_pap(c: lean_obj::Obj) -> lean_obj::closure::Closure =
            "l_Lean_Meta_mkSimpAttr___lam__0___boxed" / 7;
        pap fn add_pap(attr_name: lean_obj::Obj, leaf: lean_obj::Obj, ext: lean_obj::Obj) -> lean_obj::closure::Closure =
            "l_Lean_Meta_mkSimpAttr___lam__1___boxed" / 9;
        pap fn erase_pap(attr_name: lean_obj::Obj, ext: lean_obj::Obj, default: lean_obj::Obj) -> lean_obj::closure::Closure =
            "l_Lean_Meta_mkSimpAttr___lam__3___boxed" / 7;
        pap fn const_state_pap(s: lean_obj::Obj) -> lean_obj::closure::Closure =
            "l_Lean_Meta_mkSimpAttr___lam__2___boxed" / 2;
    }

    /// Runs a Rust `AttrM` (`CoreM`) body on the raw contexts a compiled caller passes.
    fn run_attr_m(
        caps: Vec<lean_obj::Obj>,
        ctx: &lean_obj::Obj,
        sref: &lean_obj::Obj,
        body: fn(&mut CoreM<'_>, &[lean_obj::Obj]) -> crate::core::rt::core_m::CoreResult<()>,
    ) -> lean_obj::Obj {
        run_core_m(caps, ctx, sref, move |core, caps| {
            body(core, caps).map(|()| lean_obj::Obj::boxed(0))
        })
    }

    /// Runs a Rust `CoreM` body returning a boxed value on the raw contexts a compiled caller
    /// passes.
    fn run_core_m(
        caps: Vec<lean_obj::Obj>,
        ctx: &lean_obj::Obj,
        sref: &lean_obj::Obj,
        body: impl Fn(
            &mut CoreM<'_>,
            &[lean_obj::Obj],
        ) -> crate::core::rt::core_m::CoreResult<lean_obj::Obj>
        + Send
        + Sync
        + 'static,
    ) -> lean_obj::Obj {
        let act = lean_obj::closure::Closure::from_monadic_fn_with::<lean_types::monad::CoreFamily>(
            caps,
            0,
            move |core, caps, _| body(core, caps).map_err(lean_obj::Value::into_obj),
        );
        act.apply(vec![ctx.clone(), sref.clone(), lean_obj::Obj::boxed(0)])
    }

    /// `mkSimpAttr`'s automation guard `fun p declName stx => MetaM.run' do …` (`_lam_0`, the
    /// compiled closure's first argument a closed term it does not read): `false` for a simproc,
    /// `p declName` for a definition (definitions are only unfolded where they occur), and
    /// `isSimpTheoremFromConstGuardedBy p declName (inv := !stx[2].isNone)` for a theorem.
    #[lean_obj::lean_export("Lean.Meta.mkSimpAttr._lam_0", world, boxed)]
    pub fn mk_simp_attr_guard(
        _c: lean_obj::Obj,
        p: lean_obj::Obj,
        decl_name: lean_obj::Obj,
        stx: &lean_obj::Obj,
        ctx: &lean_obj::Obj,
        sref: &lean_obj::Obj,
    ) -> lean_obj::Obj {
        run_core_m(vec![p, decl_name, stx.clone()], ctx, sref, |core, caps| {
            let p = lean_obj::closure::Closure::from_obj(caps[0].clone());
            let decl_name = Name::cast_ref(&caps[1]).clone();
            let stx = lean_types::init::prelude::Syntax::cast_ref(&caps[2]).clone();
            let r = crate::meta::startup::run_meta(core, |m| {
                if is_any_simproc(m.core_mut(), &decl_name)? {
                    return Ok(false);
                }
                let p = |n: &Name| lean_obj::Obj::unbox(&p.apply1(n.clone().into_obj())) == Some(1);
                let info = crate::core::rt::monad_env::get_const_info(m, decl_name.clone())?;
                let ty = crate::data::vocab::declaration::ci_type(&info);
                if !crate::meta::infer_type::is_prop(m, &ty)? {
                    // Definitions are only unfolded where they occur.
                    return Ok(p(&decl_name));
                }
                let inv =
                    !crate::simp::simproc::stx_is_none(&crate::simp::simproc::stx_arg(&stx, 2));
                crate::simp::simp_theorems::is_simp_theorem_from_const_guarded_by(
                    m, &p, &decl_name, inv,
                )
            })?;
            Ok(lean_obj::Obj::boxed(r as usize))
        })
    }

    fn is_any_simproc(
        core: &mut CoreM<'_>,
        decl_name: &Name,
    ) -> crate::core::rt::core_m::CoreResult<bool> {
        Ok(
            crate::simp::simproc::exports::is_simproc(core, decl_name.clone())?
                || crate::simp::simproc::exports::is_builtin_simproc(core, decl_name)?,
        )
    }

    /// `mkSimpAttr`'s `add declName stx attrKind` (`_lam_1`):
    /// - a simproc goes to the matching simproc attribute;
    /// - otherwise `go.run {} {}`: the declaration's info, `post` unless `↓`, `inv` with `←`, the
    ///   priority, then `addSimpTheorem` for a proposition or `addDeclToUnfold` (an error when
    ///   neither applies).
    #[allow(clippy::too_many_arguments)]
    #[lean_obj::lean_export("Lean.Meta.mkSimpAttr._lam_1", world, boxed)]
    pub fn mk_simp_attr_add(
        attr_name: lean_obj::Obj,
        _leaf: lean_obj::Obj,
        ext: lean_obj::Obj,
        decl_name: lean_obj::Obj,
        stx: lean_obj::Obj,
        attr_kind: u8,
        ctx: &lean_obj::Obj,
        sref: &lean_obj::Obj,
    ) -> lean_obj::Obj {
        run_attr_m(
            vec![
                attr_name,
                ext,
                decl_name,
                stx,
                lean_obj::Obj::boxed(attr_kind as usize),
            ],
            ctx,
            sref,
            |core, caps| {
                let attr_name = Name::cast_ref(&caps[0]);
                let decl_name = Name::cast_ref(&caps[2]);
                let stx = lean_types::init::prelude::Syntax::cast_ref(&caps[3]);
                let attr_kind = caps[4].unbox().unwrap_or(0) as u8;
                if is_any_simproc(core, decl_name)? {
                    let simproc_attr =
                        crate::simp::simproc::exports::simp_attr_name_to_simproc_attr_name(
                            attr_name.clone(),
                        );
                    crate::env::attributes::attribute_add(
                        core,
                        decl_name.clone(),
                        simproc_attr,
                        stx.clone(),
                        lean_types::lean::attributes::AttributeKind::from_repr(attr_kind),
                    )?;
                    return Ok(());
                }
                // `go.run {} {}` (MetaM.run with the default context and state, result dropped).
                let ctx = crate::lean_globals::lean::meta::basic::INST_INHABITED_CONTEXT_DEFAULT
                    .get()
                    .clone();
                let st = crate::lean_globals::lean::meta::basic::INST_INHABITED_STATE_DEFAULT
                    .get()
                    .clone();
                let go = lean_obj::closure::Closure::from_monadic_fn_with::<
                    lean_types::monad::MetaFamily,
                >(
                    vec![
                        caps[1].clone(),
                        caps[2].clone(),
                        caps[3].clone(),
                        caps[4].clone(),
                    ],
                    0,
                    |m, caps, _| {
                        simp_attr_go(
                            m,
                            &caps[0],
                            Name::cast_ref(&caps[1]),
                            lean_types::init::prelude::Syntax::cast_ref(&caps[2]),
                            caps[3].unbox().unwrap_or(0) as u8,
                        )
                        .map(|()| lean_obj::Obj::boxed(0))
                        .map_err(lean_obj::Value::into_obj)
                    },
                );
                crate::meta::basic_misc::exports::meta_m_run(core, go.into_obj(), ctx, st)?;
                Ok(())
            },
        )
    }

    /// `mkSimpAttr.add`'s `go`.
    fn simp_attr_go(
        m: &mut MetaM<'_>,
        ext: &lean_obj::Obj,
        decl_name: &Name,
        stx: &lean_types::init::prelude::Syntax,
        attr_kind: u8,
    ) -> R<()> {
        use crate::simp::simproc::{stx_arg, stx_is_none, stx_kind};
        use lean_types::lean::declaration::ConstantValApi as _;
        use lean_types::lean::environment::AsyncConstantInfoApi as _;
        let info = match crate::env::environment::find_async_q(m.env(), decl_name.clone(), false)
            .get()
            .cloned()
        {
            Some(info) => info,
            None => {
                return crate::meta::imports::throw_unknown_constant::<lean_obj::Obj>(
                    m,
                    decl_name.clone(),
                )
                .map(drop);
            }
        };
        let s1 = stx_arg(stx, 1);
        let post = if stx_is_none(&s1) {
            true
        } else {
            stx_kind(&stx_arg(&s1, 0)) == *N_SIMP_POST.get()
        };
        let inv = !stx_is_none(&stx_arg(stx, 2));
        let prio = crate::env::attributes::get_attr_param_opt_prio(m.core_mut(), stx_arg(stx, 3))?;
        let ty = info.sig().get().r#type().clone();
        if crate::meta::infer_type::is_prop(m, &ty)? {
            return crate::simp::simp_theorems::meta_add_simp_theorem(
                m, ext, decl_name, post, inv, attr_kind, prio,
            );
        }
        if !super::add_decl_to_unfold(m, ext, decl_name, post, inv, &prio, attr_kind)? {
            use lean_types::lean::message::{MessageData, MessageDataApi as _};
            let msg = MessageData::compose(
                MessageData::compose(
                    MessageData::compose(
                        crate::data::vocab::message_format::string_to_message_data_port(
                            lean_obj::LString::new("Cannot add `simp` attribute to `"),
                        ),
                        crate::data::vocab::message_format::of_const_name_port(
                            decl_name.clone(),
                            false,
                        ),
                    ),
                    crate::data::vocab::message_format::string_to_message_data_port(
                        lean_obj::LString::new(
                            "`: It is not a proposition nor a definition (to unfold)",
                        ),
                    ),
                ),
                crate::data::vocab::message::message_note(
                    crate::data::vocab::message_format::string_to_message_data_port(
                        lean_obj::LString::new(
                            "The `[simp]` attribute can be added to lemmas that should be automatically used by the simplifier and to definitions that the simplifier should automatically unfold",
                        ),
                    ),
                ),
            );
            return crate::meta::imports::throw_error_meta(m, msg);
        }
        Ok(())
    }

    /// `mkSimpAttr`'s `fun _ => s` (`_lam_2`): the captured state.
    #[lean_obj::lean_export("Lean.Meta.mkSimpAttr._lam_2", boxed)]
    pub fn mk_simp_attr_lam_2(s: &lean_obj::Obj, _old: &lean_obj::Obj) -> lean_obj::Obj {
        s.clone()
    }

    /// `mkSimpAttr`'s `erase declName` (`_lam_3`): a simproc leaves the matching simproc
    /// attribute; otherwise the extension's state erases `.decl declName` (`SimpTheorems.erase` at
    /// `AttrM`: a warning when it is not there) and replaces the state.
    #[lean_obj::lean_export("Lean.Meta.mkSimpAttr._lam_3", world, boxed)]
    pub fn mk_simp_attr_erase(
        attr_name: lean_obj::Obj,
        ext: lean_obj::Obj,
        default: &lean_obj::Obj,
        decl_name: lean_obj::Obj,
        ctx: &lean_obj::Obj,
        sref: &lean_obj::Obj,
    ) -> lean_obj::Obj {
        run_attr_m(
            vec![attr_name, ext, default.clone(), decl_name],
            ctx,
            sref,
            |core, caps| {
                use crate::core::rt::core_m::CoreOps as _;
                let attr_name = Name::cast_ref(&caps[0]);
                let decl_name = Name::cast_ref(&caps[3]);
                if is_any_simproc(core, decl_name)? {
                    let simproc_attr =
                        crate::simp::simproc::exports::simp_attr_name_to_simproc_attr_name(
                            attr_name.clone(),
                        );
                    crate::env::attributes::attribute_erase(core, decl_name.clone(), simproc_attr)?;
                    return Ok(());
                }
                type Ext = lean_types::lean::scoped_env_extension::ScopedEnvExtension<
                    lean_obj::Obj,
                    lean_obj::Obj,
                    lean_types::lean::meta::tactic::simp::simp_theorems::SimpTheorems,
                >;
                let ext = Ext::cast_ref(&caps[1]);
                // `ext.getState (← getEnv)` (its Inhabited default is the captured `default`,
                // the empty SimpTheorems, as simp_extension_state's instance).
                let s = crate::simp::simp_theorems::simp_extension_state(&caps[1], core.env());
                let thm_id = lean_types::lean::meta::tactic::simp::simp_theorems::Origin::decl(
                    decl_name.clone(),
                    true,
                    false,
                );
                let s = crate::simp::simp_theorems::erase_attr_m(core, s, &thm_id)?;
                let f = const_state_pap(s.into_obj());
                let ext = ext.clone();
                core.modify_env(|env| {
                    crate::env::scoped_env_extension::modify_state(
                        ::lean_obj::Value::from_obj(::lean_obj::Value::into_obj(ext)),
                        env,
                        f.into_obj(),
                    )
                });
                Ok(())
            },
        )
    }

    /// `mkSimpAttr attrName attrDescr ext ref`: `attrName` registered as an automation attribute
    /// with the guard above, then `registerBuiltinAttribute` of the attribute applied after
    /// compilation, with the add and erase functions above.
    #[lean_obj::lean_export("Lean.Meta.mkSimpAttr", io, boxed)]
    pub fn mk_simp_attr(
        attr_name: Name,
        attr_descr: lean_obj::LString,
        ext: lean_obj::Obj,
        r#ref: Name,
    ) -> Result<(), lean_types::init::system::io_error::Error> {
        {
            // `{}`: the guard's captured closed term, unread by the port.
            crate::env::attributes::register_automation_attr(
                attr_name.clone(),
                guard_pap(lean_obj::Obj::boxed(0)).into_obj(),
            )?;
            use lean_types::lean::attributes::{
                AttributeApplicationTime, AttributeImpl, AttributeImplApi as _, AttributeImplCore,
                AttributeImplCoreApi as _,
            };
            let leaf = lean_obj::Obj::boxed(1);
            let default = crate::lean_globals::lean::meta::tactic::simp::simp_theorems::INST_INHABITED_SIMP_THEOREMS_DEFAULT
            .get()
            .clone()
            .into_obj();
            let add = add_pap(attr_name.clone().into_obj(), leaf, ext.clone());
            let erase = erase_pap(attr_name.clone().into_obj(), ext, default);
            let core = AttributeImplCore::mk(
                r#ref,
                attr_name,
                attr_descr,
                AttributeApplicationTime::AfterCompilation,
            );
            let attr = AttributeImpl::mk(
                core,
                add.into_obj(),
                erase.into_obj(),
                crate::env::attributes::default_forwarded_attrs(),
            );
            crate::env::attributes::register_builtin_attribute(attr).map(drop)
        }
    }

    /// `registerSimpAttr attrName attrDescr ref`: the extension (`mkSimpExt ref`), its attribute
    /// (`mkSimpAttr`), and `simpExtensionMapRef`'s entry for `attrName` (take and put back).
    #[lean_obj::lean_export("Lean.Meta.registerSimpAttr", io, boxed)]
    pub fn register_simp_attr(
        attr_name: Name,
        attr_descr: lean_obj::LString,
        r#ref: Name,
    ) -> Result<lean_obj::Obj, lean_types::init::system::io_error::Error> {
        use slean_rt::containers::HashMapExt as _;
        let ext = crate::simp::simp_theorems::exports::mk_simp_ext(r#ref.clone())?;
        mk_simp_attr(attr_name.clone(), attr_descr, ext.clone(), r#ref)?;
        type Map = lean_types::lean_std::data::hash_map::basic::HashMap<Name, lean_obj::Obj>;
        let r = lean_types::init::system::st::Ref::<lean_obj::Obj, Map>::cast_ref(
            crate::lean_globals::lean::meta::tactic::simp::simp_theorems::SIMP_EXTENSION_MAP_REF
                .get(),
        );
        let map: Map = lean_types::externs::init::system::st::r_ref_take(r);
        let map = map.insert(attr_name, ext.clone());
        let _ = lean_types::externs::init::system::st::r_ref_put_(r, map);
        Ok(ext)
    }

    #[lean_obj::lean_export("Lean.Meta.getSimpTheorems", boxed, red_arg(x1 borrowed, void), red_arg_boxed)]
    pub fn get_simp_theorems(
        m: &mut crate::core::rt::core_m::CoreM<'_>,
    ) -> crate::core::rt::core_m::CoreResult<
        lean_types::lean::meta::tactic::simp::simp_theorems::SimpTheorems,
    > {
        super::get_simp_theorems(m)
    }
    #[lean_obj::lean_export("Lean.Meta.getSEvalTheorems", boxed, red_arg(x1 borrowed, void), red_arg_boxed)]
    pub fn get_s_eval_theorems(
        m: &mut crate::core::rt::core_m::CoreM<'_>,
    ) -> crate::core::rt::core_m::CoreResult<
        lean_types::lean::meta::tactic::simp::simp_theorems::SimpTheorems,
    > {
        super::get_s_eval_theorems(m)
    }
    #[lean_obj::lean_export("Lean.Meta.Simp.Context.mkDefault", boxed, red_arg(x0 borrowed, x2 borrowed, x3 borrowed, void), red_arg_boxed)]
    pub fn context_mk_default(
        m: &mut MetaM<'_>,
    ) -> crate::meta::imports::MetaResult<lean_types::lean::meta::tactic::simp::types::Context>
    {
        super::context_mk_default(m)
    }
    use super::*;

    #[lean_obj::lean_export("Lean.Meta.addDeclToUnfold", boxed, repr(x5 = u8))]
    pub fn add_decl_to_unfold(
        m: &mut MetaM<'_>,
        ext: lean_obj::Obj,
        decl_name: Name,
        post: bool,
        inv: bool,
        prio: Nat,
        attr_kind: lean_types::lean::attributes::AttributeKind,
    ) -> R<bool> {
        let attr_kind = attr_kind as u8;
        super::add_decl_to_unfold(m, &ext, &decl_name, post, inv, &prio, attr_kind)
    }
}

#[allow(dead_code)]
fn _unused(_: LArray<Name>) {}

/// This module's closed constants (spec 016): compiled Rust, each computed once, on first
/// use, and kept persistent.
pub mod lean_consts {
    use lean_obj::cst::{boxed, ctor, nat, obj, s};
    lean_obj::import! {
        fn f_l_lean_mkatom(a0: lean_obj::Obj) -> lean_obj::Obj = "l_Lean_mkAtom";
        fn f_l_lean_name_mkstr1(a0: lean_obj::Obj) -> lean_obj::Obj = "l_Lean_Name_mkStr1";
        fn f_l_lean_name_mkstr4(a0: lean_obj::Obj, a1: lean_obj::Obj, a2: lean_obj::Obj, a3: lean_obj::Obj) -> lean_obj::Obj = "l_Lean_Name_mkStr4";
    }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Meta.mkSimpAttr._auto_1", module = "Lean.Meta.Tactic.Simp.Attr")] pub c_l_lean_meta_mksimpattr_auto_1 "Lean.Meta.mkSimpAttr._auto_1" = { c_l_lean_meta_mksimpattr_auto_1_closed_28() } }
    lean_obj::lean_const! { pub(crate) c_l_lean_meta_mksimpattr_auto_1_closed_0 "Lean.Meta.mkSimpAttr._auto_1._closed_0" = { s("Lean") } }
    lean_obj::lean_const! { pub(crate) c_l_lean_meta_mksimpattr_auto_1_closed_1 "Lean.Meta.mkSimpAttr._auto_1._closed_1" = { s("Parser") } }
    lean_obj::lean_const! { pub(crate) c_l_lean_meta_mksimpattr_auto_1_closed_10 "Lean.Meta.mkSimpAttr._auto_1._closed_10" = { s("exact") } }
    lean_obj::lean_const! { pub(crate) c_l_lean_meta_mksimpattr_auto_1_closed_2 "Lean.Meta.mkSimpAttr._auto_1._closed_2" = { s("Tactic") } }
    lean_obj::lean_const! { pub(crate) c_l_lean_meta_mksimpattr_auto_1_closed_28 "Lean.Meta.mkSimpAttr._auto_1._closed_28" = {
        let v1008_x_1 = s("decl_name%");
        let v1009_x_1 = f_l_lean_mkatom(v1008_x_1.clone());
        let v1009_x_2 = c_l_lean_meta_mksimpattr_auto_1_closed_5();
        let v1010_x_1 = obj(<lean_obj::LArray<lean_obj::Obj> as lean_obj::Value>::from_obj(v1009_x_2.clone()).push(v1009_x_1.clone()));
        let v1006_x_1 = s("declName");
        let v1006_x_2 = s("Term");
        let v1006_x_3 = c_l_lean_meta_mksimpattr_auto_1_closed_1();
        let v1006_x_4 = c_l_lean_meta_mksimpattr_auto_1_closed_0();
        let v1010_x_2 = f_l_lean_name_mkstr4(v1006_x_4.clone(), v1006_x_3.clone(), v1006_x_2.clone(), v1006_x_1.clone());
        let v1010_x_3 = boxed(2);
        let v1011_x_1 = ctor(1, [v1010_x_3.clone(), v1010_x_2.clone(), v1010_x_1.clone()], 0).finish();
        let v1002_x_1 = c_l_lean_meta_mksimpattr_auto_1_closed_10();
        let v1003_x_1 = f_l_lean_mkatom(v1002_x_1.clone());
        let v1003_x_2 = c_l_lean_meta_mksimpattr_auto_1_closed_5();
        let v1011_x_2 = obj(<lean_obj::LArray<lean_obj::Obj> as lean_obj::Value>::from_obj(v1003_x_2.clone()).push(v1003_x_1.clone()));
        let v1012_x_1 = obj(<lean_obj::LArray<lean_obj::Obj> as lean_obj::Value>::from_obj(v1011_x_2.clone()).push(v1011_x_1.clone()));
        let v1001_x_1 = c_l_lean_meta_mksimpattr_auto_1_closed_10();
        let v1001_x_2 = c_l_lean_meta_mksimpattr_auto_1_closed_2();
        let v1001_x_3 = c_l_lean_meta_mksimpattr_auto_1_closed_1();
        let v1001_x_4 = c_l_lean_meta_mksimpattr_auto_1_closed_0();
        let v1012_x_2 = f_l_lean_name_mkstr4(v1001_x_4.clone(), v1001_x_3.clone(), v1001_x_2.clone(), v1001_x_1.clone());
        let v1012_x_3 = boxed(2);
        let v1013_x_1 = ctor(1, [v1012_x_3.clone(), v1012_x_2.clone(), v1012_x_1.clone()], 0).finish();
        let v1013_x_2 = c_l_lean_meta_mksimpattr_auto_1_closed_5();
        let v1014_x_1 = obj(<lean_obj::LArray<lean_obj::Obj> as lean_obj::Value>::from_obj(v1013_x_2.clone()).push(v1013_x_1.clone()));
        let v1023_x_1 = s("null");
        let v1014_x_2 = f_l_lean_name_mkstr1(v1023_x_1.clone());
        let v1014_x_3 = boxed(2);
        let v1015_x_1 = ctor(1, [v1014_x_3.clone(), v1014_x_2.clone(), v1014_x_1.clone()], 0).finish();
        let v1015_x_2 = c_l_lean_meta_mksimpattr_auto_1_closed_5();
        let v1016_x_1 = obj(<lean_obj::LArray<lean_obj::Obj> as lean_obj::Value>::from_obj(v1015_x_2.clone()).push(v1015_x_1.clone()));
        let v1021_x_1 = s("tacticSeq1Indented");
        let v1021_x_2 = c_l_lean_meta_mksimpattr_auto_1_closed_2();
        let v1021_x_3 = c_l_lean_meta_mksimpattr_auto_1_closed_1();
        let v1021_x_4 = c_l_lean_meta_mksimpattr_auto_1_closed_0();
        let v1016_x_2 = f_l_lean_name_mkstr4(v1021_x_4.clone(), v1021_x_3.clone(), v1021_x_2.clone(), v1021_x_1.clone());
        let v1016_x_3 = boxed(2);
        let v1017_x_1 = ctor(1, [v1016_x_3.clone(), v1016_x_2.clone(), v1016_x_1.clone()], 0).finish();
        let v1017_x_2 = c_l_lean_meta_mksimpattr_auto_1_closed_5();
        let x_1 = obj(<lean_obj::LArray<lean_obj::Obj> as lean_obj::Value>::from_obj(v1017_x_2.clone()).push(v1017_x_1.clone()));
        let v1019_x_1 = s("tacticSeq");
        let v1019_x_2 = c_l_lean_meta_mksimpattr_auto_1_closed_2();
        let v1019_x_3 = c_l_lean_meta_mksimpattr_auto_1_closed_1();
        let v1019_x_4 = c_l_lean_meta_mksimpattr_auto_1_closed_0();
        let x_2 = f_l_lean_name_mkstr4(v1019_x_4.clone(), v1019_x_3.clone(), v1019_x_2.clone(), v1019_x_1.clone());
        let x_3 = boxed(2);
        ctor(1, [x_3.clone(), x_2.clone(), x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_meta_mksimpattr_auto_1_closed_5 "Lean.Meta.mkSimpAttr._auto_1._closed_5" = { let _x_1 = nat(0); obj(lean_obj::LArray::<lean_obj::Obj>::new()) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Meta.registerSimpAttr._auto_1", module = "Lean.Meta.Tactic.Simp.Attr")] pub c_l_lean_meta_registersimpattr_auto_1 "Lean.Meta.registerSimpAttr._auto_1" = { c_l_lean_meta_mksimpattr_auto_1_closed_28() } }
}
