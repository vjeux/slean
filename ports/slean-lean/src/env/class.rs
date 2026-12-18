//! Lean/Class.lean: the type class extension's queries (`isClass`, the output parameter
//! positions) and its state's operations. `addClass` and its parameter checks stay Lean's.

use crate::env::env_extension::simple_state_ref;
use lean_obj::{LArray, Nat, Obj, Value};
use lean_types::init::prelude::{Inhabited, InhabitedApi, Name};
use lean_types::lean::class::{ClassEntry, ClassEntryApi, ClassState, ClassStateApi};
use lean_types::lean::data::s_map::SMap;
use lean_types::lean::environment::WriteLogApi as _;
use lean_types::lean::environment::{
    EnvExtensionApi, LeanEnvironment, PersistentEnvExtension, PersistentEnvExtensionApi,
};
use lean_types::prelude::*;
use slean_rt::containers::SMapExt;
use slean_rt::containers::name::quick_cmp;
use std::cmp::Ordering;

type LOption<T> = lean_types::Option<T>;
type PosMap = SMap<Name, LArray<Nat>>;
/// `classExtension`'s `Inhabited` state, built once (spec 002 FR16).
static CLASS_DEFAULT: lean_obj::LeanLazy<Obj> =
    lean_obj::LeanLazy::new(|| ClassState::mk(PosMap::empty(), PosMap::empty()).into_obj());

/// `ClassEntry.lt a b`: by `Name.quickLt` on the class names.
#[lean_obj::lean_export("Lean.ClassEntry.lt", boxed)]
pub fn class_entry_lt(a: &ClassEntry, b: &ClassEntry) -> bool {
    quick_cmp(a.name(), b.name()) == Ordering::Less
}
/// `ClassState.addEntry s entry`.
#[lean_obj::lean_export("Lean.ClassState.addEntry")]
pub fn class_state_add_entry(s: ClassState, entry: ClassEntry) -> ClassState {
    let out = s
        .out_param_map()
        .clone()
        .insert(entry.name().clone(), entry.out_params().clone());
    let lvl = s
        .out_level_param_map()
        .clone()
        .insert(entry.name().clone(), entry.out_level_params().clone());
    s.with_out_param_map(out).with_out_level_param_map(lvl)
}
/// `ClassState.switch s`: both maps into their persistent stage.
#[lean_obj::lean_export("Lean.ClassState.switch")]
pub fn class_state_switch(s: ClassState) -> ClassState {
    let out = s.out_param_map().clone().switch();
    let lvl = s.out_level_param_map().clone().switch();
    s.with_out_param_map(out).with_out_level_param_map(lvl)
}
/// `classExtension.getState env`.
fn class_state(env: &LeanEnvironment) -> ClassState {
    let ext = crate::lean_globals::lean::class::CLASS_EXTENSION.get();
    let mode = PersistentEnvExtension::<Obj, Obj, Obj>::cast_ref(ext)
        .to_env_extension()
        .async_mode()
        .clone();
    let inst = Inhabited::mk(CLASS_DEFAULT.get().clone());
    ClassState::from_obj(simple_state_ref(inst, ext, env, &mode, &Name::anonymous()))
}
/// `isClass env n`.
#[lean_obj::lean_export("Lean.isClass", boxed)]
pub fn is_class(env: LeanEnvironment, n: &Name) -> bool {
    is_class_ref(&env, n)
}
/// [`is_class`] for Rust callers, the environment borrowed (no reference count of the shared
/// environment written).
pub fn is_class_ref(env: &LeanEnvironment, n: &Name) -> bool {
    class_state(env).out_param_map().contains(n)
}
fn out_params(env: &LeanEnvironment, n: &Name) -> Option<LArray<Nat>> {
    class_state(env).out_param_map().find(n).cloned()
}
/// `getOutParamPositions? env declName`.
#[lean_obj::lean_export("Lean.getOutParamPositions?", boxed)]
pub fn get_out_param_positions_q(env: LeanEnvironment, n: &Name) -> LOption<LArray<Nat>> {
    LOption::from_option(out_params(&env, n))
}
/// `hasOutParams env declName`.
#[lean_obj::lean_export("Lean.hasOutParams", boxed)]
pub fn has_out_params(env: LeanEnvironment, n: &Name) -> bool {
    out_params(&env, n).is_some_and(|ps| !ps.is_empty())
}
/// `getOutLevelParamPositions? env declName`.
#[lean_obj::lean_export("Lean.getOutLevelParamPositions?", boxed)]
pub fn get_out_level_param_positions_q(env: LeanEnvironment, n: &Name) -> LOption<LArray<Nat>> {
    LOption::from_option(class_state(&env).out_level_param_map().find(n).cloned())
}

// ----- addClass -----

use lean_types::lean::expr::{Expr, ExprView, FVarId, FVarIdApi};
use lean_types::lean::message::{MessageData, MessageDataApi};

fn sm(s: &str) -> MessageData {
    crate::data::vocab::message_format::string_to_message_data_port(lean_obj::LString::new(s))
}
fn compose(a: MessageData, b: MessageData) -> MessageData {
    MessageData::compose(a, b)
}
/// `checkOutParam i outParamFVarIds outParams type`: the positions of the output parameters
/// (and of instance-implicit parameters depending on them).
fn check_out_param(
    mut i: usize,
    mut out_fvars: Vec<FVarId>,
    mut out_params: Vec<usize>,
    ty: &Expr,
) -> Result<Vec<usize>, MessageData> {
    let mut ty = ty.clone();
    loop {
        let (d, b, bi) = match ty.view() {
            ExprView::ForallE {
                binder_type,
                body,
                binder_info,
                ..
            } => (binder_type.clone(), body.clone(), binder_info),
            _ => return Ok(out_params),
        };
        let add = |out_fvars: &mut Vec<FVarId>, out_params: &mut Vec<usize>| -> Expr {
            let n = Name::num(
                crate::data::data::options::name("_fvar"),
                Nat::from_u64(out_fvars.len() as u64),
            );
            let fvar_id = FVarId::mk(n);
            let fvar = crate::data::vocab::expr::mk_fvar(fvar_id.clone());
            out_fvars.push(fvar_id);
            out_params.push(i);
            slean_leanobj::instantiate::instantiate1(&b, &fvar)
        };
        if crate::data::vocab::expr2::is_out_param(&d) {
            ty = add(&mut out_fvars, &mut out_params);
        } else if crate::data::vocab::expr2::any_fvar(&d, &|f| out_fvars.contains(f)) {
            if bi == lean_types::lean::expr::BinderInfo::InstImplicit {
                ty = add(&mut out_fvars, &mut out_params);
            } else {
                let msg = compose(
                    compose(
                        sm("invalid class, parameter #"),
                        crate::data::vocab::message::message_of_format(
                            lean_types::init::data::format::basic::Format::text(
                                lean_obj::LString::new(&(i + 1).to_string()),
                            ),
                        ),
                    ),
                    sm(" depends on `outParam`, but it is not an `outParam`"),
                );
                return Err(msg);
            }
        } else {
            ty = b;
        }
        i += 1;
    }
}
/// `computeOutLevelParams type outParams levelParams`: the positions of the universe parameters
/// that occur only in output parameter types.
fn compute_out_level_params(
    ty: &Expr,
    out_params: &[usize],
    level_params: &lean_types::List<Name>,
) -> Vec<usize> {
    use lean_types::lean::util::collect_level_params::{State, StateApi};
    use slean_rt::containers::HashSetExt;
    let mut s = State::mk(
        lean_types::lean_std::data::hash_set::basic::HashSet::empty(),
        lean_types::lean_std::data::hash_set::basic::HashSet::empty(),
        LArray::new(),
    );
    let mut t = ty.clone();
    let mut i = 0usize;
    loop {
        let (d, b) = match t.view() {
            ExprView::ForallE {
                binder_type, body, ..
            } => (binder_type.clone(), body.clone()),
            _ => break,
        };
        if !out_params.contains(&i) {
            s = crate::data::util::collect_level_params::collect_level_params(s, d);
        }
        t = b;
        i += 1;
    }
    let non_out: Vec<Name> = s.params().iter().cloned().collect();
    level_params
        .iter()
        .enumerate()
        .filter(|(_, n)| !non_out.contains(n))
        .map(|(i, _)| i)
        .collect()
}
/// `addClass env clsName`: registers the class with its output parameter positions.
#[lean_obj::lean_export("Lean.addClass")]
pub fn add_class(
    env: LeanEnvironment,
    cls_name: Name,
) -> lean_types::init::prelude::Except<MessageData, LeanEnvironment> {
    use lean_types::init::prelude::{Except, ExceptApi};
    use lean_types::lean::declaration::ConstantInfoView;
    let of_const =
        |full: bool| crate::data::vocab::message_format::of_const_name_port(cls_name.clone(), full);
    if is_class(env.clone(), &cls_name) {
        return Except::error(compose(
            compose(sm("class has already been declared '"), of_const(true)),
            sm("'"),
        ));
    }
    let Some(decl) = crate::env::environment::find_q(env.clone(), cls_name.clone(), false)
        .get()
        .cloned()
    else {
        return Except::error(compose(
            compose(
                sm("unknown declaration '"),
                crate::data::vocab::message::message_of_name(cls_name.clone()),
            ),
            sm("'"),
        ));
    };
    if !matches!(
        decl.view(),
        ConstantInfoView::InductInfo { .. } | ConstantInfoView::AxiomInfo { .. }
    ) {
        return Except::error(compose(
            compose(sm("invalid 'class', declaration '"), of_const(false)),
            sm("' must be inductive datatype, structure, or constant"),
        ));
    }
    let cv = crate::data::vocab::declaration::to_constant_val(&decl);
    let out_params = match check_out_param(0, Vec::new(), Vec::new(), cv.r#type()) {
        Ok(o) => o,
        Err(m) => return Except::error(m),
    };
    let out_levels = compute_out_level_params(cv.r#type(), &out_params, cv.level_params());
    let nats = |v: &[usize]| LArray::from_vec(v.iter().map(|&x| Nat::from_u64(x as u64)).collect());
    let entry = ClassEntry::mk(cls_name.clone(), nats(&out_params), nats(&out_levels));
    let ext = PersistentEnvExtension::<Obj, Obj, Obj>::cast_ref(
        crate::lean_globals::lean::class::CLASS_EXTENSION.get(),
    )
    .clone();
    let mode = ext.to_env_extension().async_mode().clone();
    Except::ok(crate::env::environment::add_entry(
        ext,
        env,
        entry.into_obj(),
        &mode,
        Name::anonymous(),
        lean_types::lean::environment::WriteLog::decl(cls_name),
    ))
}
