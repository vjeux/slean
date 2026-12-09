//! Port of Lean v4.36.0's `src/Lean/Elab/DeclUtil.lean` (Copyright Microsoft Corporation, Apache
//! 2.0): declaration signatures and universe-parameter order. `forallTelescopeCompatible`
//! (`[MonadControlT MetaM m]`-generic, with a continuation) stays compiled.

use lean_calls::init::data::to_string::name::to_string as name_to_string;
use lean_calls::init::meta::defs::is_none;
use lean_calls::init::prelude::get_arg;
use lean_calls::lean::data::name::lt as name_lt;
use lean_obj::{LArray, LString, Nat};
use lean_types::init::prelude::{Except, Name, Syntax};
use lean_types::prelude::*;
use lean_types::{List, Option as LOption, Prod};

fn arg(stx: &Syntax, i: u64) -> Syntax {
    get_arg(stx, &Nat::from_u64(i))
}

/// `expandOptDeclSig stx`: the binders and the optional type.
pub fn expand_opt_decl_sig(stx: &Syntax) -> Prod<Syntax, LOption<Syntax>> {
    let binders = arg(stx, 0);
    let opt_type = arg(stx, 1);
    if is_none(&opt_type) {
        Prod::new(binders, LOption::none())
    } else {
        let type_spec = arg(&opt_type, 0);
        Prod::new(binders, LOption::some(arg(&type_spec, 1)))
    }
}

/// `expandDeclSig stx`: the binders and the type.
pub fn expand_decl_sig(stx: &Syntax) -> Prod<Syntax, Syntax> {
    let binders = arg(stx, 0);
    let type_spec = arg(stx, 1);
    Prod::new(binders, arg(&type_spec, 1))
}

/// `sortDeclLevelParams scopeParams allUserParams usedParams`: the used parameters, the user's
/// explicit ones first in their order, then the others in `Name.lt` order; an error for a user
/// parameter that is neither used nor a scope parameter.
pub fn sort_decl_level_params(
    scope_params: &List<Name>,
    all_user_params: List<Name>,
    used_params: &LArray<Name>,
) -> Except<LString, List<Name>> {
    let used: Vec<&Name> = used_params.iter().collect();
    let user: Vec<Name> = all_user_params.iter().cloned().collect();
    let scope: Vec<&Name> = scope_params.iter().collect();
    if let Some(u) = user
        .iter()
        .find(|u| !used.iter().any(|x| *x == *u) && !scope.iter().any(|x| *x == *u))
    {
        let s = format!(
            "unused universe parameter '{}'",
            name_to_string(u.clone(), true).as_str()
        );
        return Except::error(LString::new(&s));
    }
    let mut result = List::nil();
    for level_name in &user {
        if used.iter().any(|x| *x == level_name) {
            result = List::cons(level_name.clone(), result);
        }
    }
    let mut remaining: Vec<Name> = used
        .iter()
        .filter(|p| !user.iter().any(|u| u == **p))
        .map(|p| (*p).clone())
        .collect();
    // The names are distinct and `Name.lt` is a total order, so any sort gives `qsort`'s order.
    remaining.sort_by(|a, b| {
        if name_lt(a, b) {
            std::cmp::Ordering::Less
        } else if name_lt(b, a) {
            std::cmp::Ordering::Greater
        } else {
            std::cmp::Ordering::Equal
        }
    });
    let mut out: Vec<Name> = result.iter().cloned().collect();
    out.extend(remaining);
    Except::ok(List::from_vec(out))
}
