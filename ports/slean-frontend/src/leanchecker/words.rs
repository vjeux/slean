//! What `leanchecker --from-export` says of an export that slean's kernel refuses: stock Lean's words (spec 014 FR97).
//!
//! The check itself (`slean_kernel::kcheck`) keeps no binder's name and makes no Lean object: it says which declaration is
//! wrong, and of which kind the kernel's exception is. For the message the export is read again, now with its names, and
//! that one declaration goes through `checkExport` (LeanChecker.lean) over what it rests on, which was checked. So the
//! exception is Lean's, and Lean's own printer writes its terms.

use super::driver::{IoError, name_str};
use lean_obj::LString;
use lean_types::init::prelude::{Name, NameApi};
use lean_types::lean::declaration::{
    ConstantInfo, ConstantInfoView, lean_inst_beq_constant_info_beq,
};
use lean_types::lean::environment::KernelEnvironment;
use lean_types::lean_std::data::hash_map::basic::HashMap;
use lean_types::prelude::*;
use slean_kernel::CheckError;
use slean_kernel_lean::exported_env::{UpTo, up_to};
use slean_lean::data::derive_rt::Rt;
use slean_lean::data::vocab::declaration::{ci_name, is_partial, is_unsafe};
use slean_lean::env::{environment as env, replay::replay_as_stock};
use slean_olean::ndjson::ExportFile;
use slean_rt::containers::hash_map::HashMapExt;

/// The lines about the declaration of `file` that slean's kernel refuses with `e`.
///
/// Stock Lean may find nothing wrong with it (DIFFERENCES.md): what is unsafe or partial it passes over, and a `Nat` or
/// `String` of the file's own it takes for Lean's. Then slean's kernel says it, an exception that Lean words by the name
/// of its kind.
pub(super) fn refusal(file: &ExportFile, e: &CheckError) -> String {
    let up_to = up_to(file, e.decl);
    let stocks = up_to.as_ref().ok().and_then(|d| as_stock(d).ok().flatten());
    stocks.unwrap_or_else(|| {
        let first = up_to.ok().and_then(|d| d.own.first().map(ci_name));
        let name = first.map_or_else(|| e.name.clone(), |n| name_str(&n));
        let why = &e.error;
        rejects(&format!(
            "while replaying declaration '{name}':\n(kernel) {why}"
        ))
    })
}

fn rejects(why: &str) -> String {
    format!("Lean default kernel rejects the solution: {why}")
}

/// `checkExport` on an export of which only one declaration isn't checked yet. `None`: it accepts.
fn as_stock(UpTo { earlier, own }: &UpTo) -> Result<Option<String>, String> {
    let quot = Name::str(Name::anonymous(), LString::new("Quot"));
    let quot_targets = ["mk", "lift", "ind"].map(|s| Name::str(quot.clone(), LString::new(s)));
    let replay = |env: KernelEnvironment, constants: &[ConstantInfo]| {
        let new = constants
            .iter()
            .filter(|c| !quot_targets.contains(&ci_name(c)))
            .fold(HashMap::empty(), |m, c| m.insert(ci_name(c), c.clone()));
        replay_as_stock(&new, env).map_err(text)
    };

    let mut kernel_env = env::to_kernel_env(env::mk_empty_environment(0).map_err(text)?);
    for d in earlier {
        // A block of types and the quotient package the kernel makes itself, with binders that may be marked otherwise
        // than the file's. Any other constant is added as it is.
        let made = |c: &ConstantInfo| {
            use ConstantInfoView::{CtorInfo, InductInfo, QuotInfo, RecInfo};
            matches!(
                c.view(),
                InductInfo { .. } | CtorInfo { .. } | RecInfo { .. } | QuotInfo { .. }
            )
        };
        if d.iter().any(made) {
            kernel_env = replay(kernel_env, d)?;
            continue;
        }
        for c in d.iter().filter(|c| !is_unsafe(c) && !is_partial(c)) {
            kernel_env = env::kernel_add(kernel_env, c.clone());
        }
    }
    let kernel_env = match replay(kernel_env, own) {
        Ok(env) => env,
        Err(why) => return Ok(Some(rejects(&why))),
    };

    for target in std::iter::once(&quot).chain(&quot_targets) {
        let all = &mut earlier.iter().flatten().chain(own);
        let Some(info) = all.find(|c| ci_name(c) == *target) else {
            continue;
        };
        let made = env::kernel_find_q(kernel_env.clone(), target.clone());
        let why = match made.get() {
            None => "Could not find quotient constant in final kernel env",
            Some(made) if !lean_inst_beq_constant_info_beq::<Rt>(info, made) => {
                "Quotient constant mismatch on"
            }
            Some(_) => continue,
        };
        return Ok(Some(format!(
            "Lean default kernel accepts the solution\nQuotient post-check rejects the solution: {why}: {}",
            name_str(target)
        )));
    }
    Ok(None)
}

fn text(e: IoError) -> String {
    let said = slean_init::system::init::system::io_error::to_string(e);
    said.as_str().to_string()
}
