//! Port of Lean v4.36.0's `src/Lean/Elab/BindersUtil.lean` (Copyright Microsoft Corporation,
//! Apache 2.0): `expandOptType`, `getMatchAltsNumPatterns`, `expandMatchAlt`. The quotation-built
//! macros (`shouldExpandMatchAlt`, `expandMatchAlts?`, `clearInMatchAlt`, `clearInMatch`) stay
//! compiled.

use lean_calls::init::meta::defs::{get_sep_args, is_none, mk_hole};
use lean_calls::init::prelude::{get_arg, mk_null_node};
use lean_obj::{LArray, Nat};
use lean_types::init::prelude::{Syntax, SyntaxApi, SyntaxView, TSyntax, TSyntaxApi};

fn arg(stx: &Syntax, i: u64) -> Syntax {
    get_arg(stx, &Nat::from_u64(i))
}

/// `Syntax.setArg stx i arg`: a node with its `i`th argument replaced (anything else unchanged).
fn set_arg(stx: &Syntax, i: usize, a: Syntax) -> Syntax {
    match stx.view() {
        SyntaxView::Node { info, kind, args } if i < args.len() => {
            Syntax::node(info.clone(), kind.clone(), args.clone().set(i, a))
        }
        _ => stx.clone(),
    }
}

/// `expandOptType ref optType`: the type of an `optType` (`(" : " term)?`), or a hole at `ref`.
pub fn expand_opt_type(r#ref: &Syntax, opt_type: &Syntax) -> Syntax {
    if is_none(opt_type) {
        mk_hole(r#ref, false).raw().clone()
    } else {
        arg(&arg(opt_type, 0), 1)
    }
}

/// `getMatchAltsNumPatterns matchAlts`: the number of patterns of the first alternative.
pub fn get_match_alts_num_patterns(match_alts: &Syntax) -> Nat {
    let alt0 = arg(&arg(match_alts, 0), 0);
    let pats = get_sep_args(&arg(&arg(&alt0, 1), 0));
    Nat::from_u64(pats.len() as u64)
}

/// `expandMatchAlt stx`: `| 0 | 1 => rhs` as `| 0 => rhs` and `| 1 => rhs`.
pub fn expand_match_alt(stx: TSyntax) -> LArray<TSyntax> {
    let patss = get_sep_args(&arg(stx.raw(), 1));
    if patss.len() <= 1 {
        return LArray::from_vec(vec![stx]);
    }
    LArray::from_vec(
        patss
            .iter()
            .map(|pats| {
                let alt = set_arg(
                    stx.raw(),
                    1,
                    mk_null_node(LArray::from_vec(vec![pats.clone()])),
                );
                TSyntax::mk(alt)
            })
            .collect(),
    )
}
