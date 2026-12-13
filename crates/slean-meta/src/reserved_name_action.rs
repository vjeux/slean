//! Lean/ReservedNameAction.lean: the actions that generate the declaration of a reserved name
//! (`registerReservedNameAction`, `executeReservedNameAction`) and the name resolution that runs
//! them (`realizeGlobalName` and the `realizeGlobalConst*` forms). The checks shared with
//! `resolveGlobalConst*` (`filterFieldList`, `ensureNoOverload`, `ensureNonAmbiguous`,
//! `preprocessSyntaxAndResolve`) are slean-env's direct forms (`resolve_name::direct`), run on
//! the `CoreM` handle.

use lean_obj::closure::Closure;
use lean_obj::monad::LeanRef;
use lean_obj::{LArray, LString, Obj, Value};
use lean_types::init::prelude::{Name, Syntax};
use lean_types::init::system::io_error::{Error as IoError, ErrorApi};

use lean_types::lean::exception::Exception;
use lean_types::prelude::*;
use lean_types::{List, Prod};
use slean_core::rt::core_m::{CoreM, CoreOps, CoreResult};
use slean_core::rt::message::{indent_d, of_name, of_str};

slean_core::static_name! {
    RESERVED_NAME_ACTION = "ReservedNameAction";
}

/// `registerReservedNameAction act`: appended to `reservedNameActionsRef`, only during
/// initialization.
pub fn register_reserved_name_action(act: Obj) -> Result<(), IoError> {
    if !slean_data::util::importing_flag::initializing() {
        return Err(IoError::user_error(LString::new(
            "failed to register reserved name action, this kind of extension can only be registered during initialization",
        )));
    }
    LeanRef::<Obj>::new(
        crate::lean_globals::lean::reserved_name_action::RESERVED_NAME_ACTIONS_REF
            .get()
            .clone(),
    )
    .expect("reservedNameActionsRef: an IO.Ref")
    .modify(|a| LArray::<Obj>::from_obj(a).push(act).into_obj());
    Ok(())
}

/// `executeReservedNameAction name`: the registered actions run on `name` until one handles it,
/// under a `ReservedNameAction` trace node.
pub fn execute_reserved_name_action(core: &mut CoreM<'_>, name: Name) -> CoreResult<()> {
    let n = name.clone();
    slean_core::rt::trace::with_trace_node(
        core,
        RESERVED_NAME_ACTION.get(),
        slean_core::rt::trace::bool_trace_result,
        move |_, _| {
            Ok(slean_core::m!(
                of_str("executeReservedNameAction for "),
                of_name(&n)
            ))
        },
        |core| {
            let acts = LeanRef::<Obj>::new(
                crate::lean_globals::lean::reserved_name_action::RESERVED_NAME_ACTIONS_REF
                    .get()
                    .clone(),
            )
            .expect("reservedNameActionsRef: an IO.Ref")
            .get();
            for act in LArray::<Obj>::from_obj(acts).iter() {
                let handled = Closure::cast_ref(act)
                    .call(core, vec![name.clone().into_obj()])
                    .map_err(Exception::from_obj)?;
                if handled.unbox() == Some(1) {
                    return Ok(true);
                }
            }
            Ok(false)
        },
        true,
        "",
    )?;
    Ok(())
}

/// `resolveGlobalName id` in `CoreM` (the monadic form: it also warns about a private declaration
/// accessed publicly under `backward.privateInPublic`).
fn resolve_global_name(
    core: &mut CoreM<'_>,
    id: Name,
) -> CoreResult<List<Prod<Name, List<LString>>>> {
    slean_env::resolve_name::direct::resolve_global_name(core, &id, true)
}

/// `realizeGlobalName id`: `resolveGlobalName id`, keeping the candidates the environment has or
/// that a reserved name action generates on this branch. An action's failure is logged and drops
/// the candidate.
pub fn realize_global_name(
    core: &mut CoreM<'_>,
    id: Name,
) -> CoreResult<List<Prod<Name, List<LString>>>> {
    let cs = resolve_global_name(core, id.clone())?;
    let mut kept = Vec::new();
    for c in cs.iter() {
        let n = c.fst().clone();
        let keep = if slean_env::environment::contains(core.env(), n.clone(), true) {
            true
        } else {
            lean_obj::except::try_catch(
                core,
                |core| {
                    execute_reserved_name_action(core, n.clone())?;
                    Ok(slean_env::environment::contains_on_branch(&core.env(), &n))
                },
                |core, ex: Exception| {
                    let msg = slean_core::m!(
                        of_str("Failed to realize constant "),
                        of_name(&id),
                        of_str(":"),
                        indent_d(slean_core::rt::imports::exception_to_message_data(ex))
                    );
                    slean_core::rt::log::log_error(core, msg)?;
                    Ok(false)
                },
            )?
        };
        if keep {
            kept.push(c.clone());
        }
    }
    Ok(List::from_vec(kept))
}

/// `realizeGlobalConstCore n`: `filterFieldList n (← realizeGlobalName n)`.
pub fn realize_global_const_core(core: &mut CoreM<'_>, n: Name) -> CoreResult<List<Name>> {
    let cs = realize_global_name(core, n.clone())?;
    slean_env::resolve_name::direct::filter_field_list(
        core,
        &n,
        &cs,
        &mut slean_core::rt::monad_env::default_add,
    )
}

/// `realizeGlobalConstNoOverloadCore n`: `ensureNoOverload n (← realizeGlobalConstCore n)`.
pub fn realize_global_const_no_overload_core(core: &mut CoreM<'_>, n: Name) -> CoreResult<Name> {
    let cs = realize_global_const_core(core, n.clone())?;
    slean_env::resolve_name::direct::ensure_no_overload(
        core,
        &n,
        &cs,
        &mut slean_core::rt::monad_env::default_add,
    )
}

/// `realizeGlobalConst stx`: `withRef stx do preprocessSyntaxAndResolve stx realizeGlobalConstCore`.
pub fn realize_global_const(core: &mut CoreM<'_>, stx: Syntax) -> CoreResult<List<Name>> {
    core.with_ref(stx.clone(), |core| {
        slean_env::resolve_name::direct::preprocess_syntax_and_resolve(
            core,
            &stx,
            &mut |core, _r, n| realize_global_const_core(core, n),
            &mut slean_core::rt::monad_env::default_add,
        )
    })
}

/// `realizeGlobalConstNoOverload id`: `ensureNonAmbiguous id (← realizeGlobalConst id)`.
pub fn realize_global_const_no_overload(core: &mut CoreM<'_>, id: Syntax) -> CoreResult<Name> {
    let cs = realize_global_const(core, id.clone())?;
    slean_env::resolve_name::direct::ensure_non_ambiguous(
        core,
        &id,
        &cs,
        &mut slean_core::rt::monad_env::default_add,
    )
}
