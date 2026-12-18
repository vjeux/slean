//! Port of `Lean.Compiler.LCNF.Simp.InlineCandidate`'s `inlineCandidate?`
//! (`src/Lean/Compiler/LCNF/Simp/InlineCandidate.lean`) at Lean's ABI, over Lean's simplifier
//! state (the Rust driver's version is `simp/main.rs`'s `inline_candidate`;
//! `InlineCandidateInfo.arity` is in `simp.rs`'s `tdo_entries`).

use crate::compiler::lcnf::compiler_m::throw_error;
use crate::compiler::lcnf::simp::simp_m::{
    inc_inline, inc_inline_local, is_small, should_inline_local,
};
use crate::compiler::lcnf::simp::{
    cls, find_ctor_val, find_fun_decl_follow, find_let_decl, has_inline_attr, nat,
};
use lean_obj::LArray;
use lean_types::lean::compiler::inline_attrs::InlineAttributeKind;
use lean_types::lean::compiler::lcnf::basic::{
    ArgView, Decl, DeclValueView, LetValue, LetValueView, Purity,
};
use lean_types::lean::compiler::lcnf::simp::config::ConfigApi;
use lean_types::lean::compiler::lcnf::simp::inline_candidate::{
    InlineCandidateInfo, InlineCandidateInfoApi,
};
use lean_types::lean::compiler::lcnf::simp::simp_m::ContextApi;
use lean_types::lean::exception::Exception;
use lean_types::monad::{CompilerM, LcnfSimpM};
use lean_types::prelude::*;
use slean_rt::containers::key::Key;

type Res<T> = Result<T, Exception>;

const PURE: u8 = Purity::Pure as u8;

fn compiler<'a, 'b>(s: &'a mut LcnfSimpM<'b>) -> &'a mut CompilerM<'b> {
    s.inner_mut().inner_mut()
}

/// `inlineCandidate? e`: what to inline for `e`, if anything.
pub fn inline_candidate_q(s: &mut LcnfSimpM<'_>, e: &LetValue) -> Res<Option<InlineCandidateInfo>> {
    let mut e = e.clone();
    let mut must_inline = false;
    let inline_arg = match e.view() {
        LetValueView::Const {
            decl_name, args, ..
        } if decl_name.key_eq(&cls(&["inline"])) && args.len() == 2 => {
            match args.iter().nth(1).expect("two arguments").view() {
                ArgView::Fvar { fvar_id } => Some(fvar_id.clone()),
                _ => None,
            }
        }
        _ => None,
    };
    if let Some(arg) = inline_arg {
        must_inline = true;
        if let Some(decl) = find_fun_decl_follow(compiler(s), &arg)? {
            e = LetValue::fvar(decl.fvar_id().clone(), LArray::new());
        } else if let Some(decl) = find_let_decl(compiler(s), &arg)? {
            e = decl.value().clone();
            if let LetValueView::Const { decl_name, .. } = e.view() {
                if find_ctor_val(compiler(s), decl_name).is_some() {
                    let msg = crate::m!(
                        "`inline` applied to constructor '",
                        decl_name.clone(),
                        "' is invalid"
                    );
                    return throw_error(compiler(s), msg);
                } else if crate::compiler::lcnf::phase_ext::get_local_decl_q(
                    compiler(s),
                    decl_name,
                )?
                .get()
                .is_none()
                {
                    let msg = crate::m!(
                        "`inline` applied to non-local declaration '",
                        decl_name.clone(),
                        "' is invalid"
                    );
                    return throw_error(compiler(s), msg);
                }
            }
        } else {
            return throw_error(compiler(s), "`inline` applied to parameters is invalid");
        }
    }
    match e.view() {
        LetValueView::Const {
            decl_name,
            us,
            args,
        } => {
            if !s.ctx().config().inline_defs() {
                return Ok(None);
            }
            let Some(sig) =
                crate::compiler::lcnf::phase_ext::get_decl_q(compiler(s), decl_name.clone())?
                    .get()
                    .cloned()
            else {
                return Ok(None);
            };
            if sig.fst().get() as u8 != PURE {
                return Ok(None);
            }
            let decl = <Decl as lean_obj::Value>::cast_ref(sig.snd()).clone();
            let DeclValueView::Code { code } = decl.value().view() else {
                return Ok(None);
            };
            let code = code.clone();
            let inline_if_reduce = has_inline_attr(&decl, InlineAttributeKind::InlineIfReduce);
            // `shouldInline`.
            let should_inline = if !inline_if_reduce && decl.recursive() {
                false
            } else if must_inline {
                true
            } else {
                let mut base_veto = false;
                if crate::compiler::lcnf::compiler_m_ports::entries::in_base_phase(compiler(s))? {
                    // Instances' `[inline]` attributes are for their methods, lambda lifted in the
                    // base phase.
                    if crate::meta::instances::exports::is_instance(
                        compiler(s).inner_mut(),
                        decl.to_signature().name(),
                    )? {
                        // v4.34.1: `instDecidableEqBool` is exempt (a `Decidable` hack).
                        let inst_dec_eq_bool = lean_types::init::prelude::Name::str(
                            lean_types::init::prelude::Name::anonymous(),
                            lean_obj::LString::new("instDecidableEqBool"),
                        );
                        if !decl.to_signature().name().key_eq(&inst_dec_eq_bool) {
                            base_veto = true;
                        }
                    } else if let lean_types::init::prelude::NameView::Str { str, .. } =
                        decl.to_signature().name().view()
                        && str.as_str() == "_override"
                    {
                        base_veto = true;
                    }
                }
                if base_veto {
                    false
                } else if has_inline_attr(&decl, InlineAttributeKind::AlwaysInline) {
                    true
                } else if has_inline_attr(&decl, InlineAttributeKind::Inline) || inline_if_reduce {
                    true
                } else if has_inline_attr(&decl, InlineAttributeKind::Noinline) {
                    false
                } else {
                    is_small(s, &code)?
                }
            };
            if !should_inline {
                return Ok(None);
            }
            let arity = decl.to_signature().params().len();
            if !must_inline && !s.ctx().config().inline_partial() && args.len() < arity {
                return Ok(None);
            }
            if inline_if_reduce {
                let Some(param_idx) =
                    crate::compiler::lcnf::basic_ports::entries::decl_is_cases_on_param_q(
                        lean_types::lean::compiler::lcnf::basic::Purity::Pure,
                        &decl,
                    )
                    .get()
                    .cloned()
                else {
                    return Ok(None);
                };
                let param_idx = nat(&param_idx);
                if param_idx >= args.len() {
                    return Ok(None);
                }
                let arg = args.iter().nth(param_idx).expect("in range");
                if !crate::compiler::lcnf::compiler_m_ports::entries::arg_is_constructor_app(
                    compiler(s),
                    lean_types::lean::compiler::lcnf::basic::Purity::from_repr(PURE),
                    arg,
                )? {
                    return Ok(None);
                }
            }
            let params =
                crate::compiler::lcnf::basic_ports::entries::decl_instantiate_params_level_params(
                    lean_types::lean::compiler::lcnf::basic::Purity::Pure,
                    decl.clone(),
                    us.clone(),
                );
            let value =
                crate::compiler::lcnf::basic_ports::entries::code_instantiate_value_level_params(
                    code,
                    decl.to_signature().level_params().clone(),
                    us.clone(),
                );
            let f_type =
                crate::compiler::lcnf::basic_ports::entries::decl_instantiate_type_level_params(
                    lean_types::lean::compiler::lcnf::basic::Purity::Pure,
                    decl.clone(),
                    us.clone(),
                );
            inc_inline(s);
            Ok(Some(InlineCandidateInfo::mk(
                false,
                params,
                value,
                f_type,
                args.clone(),
                inline_if_reduce,
                decl.recursive(),
            )))
        }
        LetValueView::Fvar { fvar_id: f, args } => {
            let Some(decl) = find_fun_decl_follow(compiler(s), f)? else {
                return Ok(None);
            };
            // A local function without arguments is not worth inlining.
            if !must_inline && args.is_empty() {
                return Ok(None);
            }
            if !must_inline && !should_inline_local(s, &decl)? {
                return Ok(None);
            }
            // `incInlineLocal`, then the same counter again (as Lean's code does).
            inc_inline_local(s);
            inc_inline_local(s);
            let f_type =
                crate::compiler::lcnf::compiler_m_ports::entries::get_type(compiler(s), f.clone())?;
            Ok(Some(InlineCandidateInfo::mk(
                true,
                decl.params().clone(),
                decl.value().clone(),
                f_type,
                args.clone(),
                false,
                false,
            )))
        }
        _ => Ok(None),
    }
}

/// Entries for the generated exports (`ports.txt`, tactic-do's section).
pub mod entries {
    use super::*;

    #[lean_obj::lean_export("Lean.Compiler.LCNF.Simp.inlineCandidate?", boxed)]
    pub fn inline_candidate_q(
        s: &mut LcnfSimpM<'_>,
        e: LetValue,
    ) -> Res<lean_types::Option<InlineCandidateInfo>> {
        Ok(lean_types::Option::from_option(super::inline_candidate_q(
            s, &e,
        )?))
    }
}
