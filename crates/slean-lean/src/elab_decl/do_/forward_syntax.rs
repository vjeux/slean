//! Port of Lean v4.36.0's `src/Lean/Elab/Do/ForwardSyntax.lean` (Copyright (c) 2026 Lean FRO
//! LLC, Apache 2.0; author Sebastian Graf): recognizing a `do←` body as the last argument of an
//! application.

use crate::elab_decl::dm::name_of;
use crate::elab_decl::do_::basic::arg;
use crate::elab_decl::do_::pattern_var::is_kind;
use lean_obj::{LArray, LeanLazy, Nat, Value};
use lean_types::init::prelude::{Name, Syntax, TSyntax};
use lean_types::lean::elab::r#do::forward_syntax::{ForwardArg, ForwardArgApi};
use lean_types::prelude::*;
use lean_types::{Option as LOption, OptionApi, Prod};

static K_APP: LeanLazy<Name> = LeanLazy::new(|| name_of(&["Lean", "Parser", "Term", "app"]));
static K_DO_FORWARD: LeanLazy<Name> =
    LeanLazy::new(|| name_of(&["Lean", "Parser", "Term", "doForward"]));
static K_FUN: LeanLazy<Name> = LeanLazy::new(|| name_of(&["Lean", "Parser", "Term", "fun"]));
static K_BASIC_FUN: LeanLazy<Name> =
    LeanLazy::new(|| name_of(&["Lean", "Parser", "Term", "basicFun"]));

fn drop_parens(s: &Syntax) -> Syntax {
    crate::grammar::command_hand::drop_parens(s.clone())
}

fn t(s: Syntax) -> TSyntax {
    TSyntax::from_obj(s.into_obj())
}

/// `Forward.matchApp? e`: for an application whose last argument is a `do← body`, possibly
/// under `fun` binders, the head with the other arguments and that argument.
#[lean_obj::lean_export("Lean.Elab.Do.Forward.matchApp?")]
pub fn forward_match_app_q(e: TSyntax) -> LOption<Prod<TSyntax, ForwardArg>> {
    LOption::from_option(match_app(e))
}

fn match_app(e: TSyntax) -> Option<Prod<TSyntax, ForwardArg>> {
    // `($head $args*)`
    let e = drop_parens(Syntax::cast_ref(e.as_obj()));
    if !is_kind(&e, &K_APP) {
        return None;
    }
    let head = arg(&e, 0);
    let args: Vec<Syntax> = slean_init::core_data::init::prelude::syntax_get_args(&arg(&e, 1))
        .iter()
        .cloned()
        .collect();
    let last = drop_parens(args.last()?);
    let fwd = if is_kind(&last, &K_DO_FORWARD) {
        ForwardArg::mk(LArray::new(), t(arg(&last, 2)))
    } else {
        // `(fun $bs:funBinder* => $rest)`
        let basic = arg(&last, 1);
        if is_kind(&last, &K_FUN)
            && is_kind(&basic, &K_BASIC_FUN)
            && slean_init::core_data::init::prelude::syntax_matches_null(
                arg(&basic, 1),
                &Nat::small(0),
            )
        {
            let bs = LArray::<TSyntax>::from_obj(
                slean_init::core_data::init::prelude::syntax_get_args(&arg(&basic, 0)).into_obj(),
            );
            let rest = drop_parens(&arg(&basic, 3));
            if is_kind(&rest, &K_DO_FORWARD) {
                ForwardArg::mk(bs, t(arg(&rest, 2)))
            } else {
                return None;
            }
        } else {
            return None;
        }
    };
    let pre_args = &args[..args.len() - 1];
    let head_p = if pre_args.is_empty() {
        head
    } else {
        let null = slean_init::core_data::init::prelude::mk_null_node(
            pre_args
                .iter()
                .cloned()
                .fold(LArray::new(), |a, x| a.push(x)),
        );
        Syntax::from_obj(
            slean_init::core_data::init::prelude::mk_node(
                K_APP.get().clone(),
                LArray::new().push(head).push(null),
            )
            .into_obj(),
        )
    };
    Some(Prod::new(t(head_p), fwd))
}
