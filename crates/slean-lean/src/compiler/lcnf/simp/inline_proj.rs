//! Port of `Lean.Compiler.LCNF.Simp.InlineProj` (`src/Lean/Compiler/LCNF/Simp/InlineProj.lean`) at
//! Lean's ABI, over Lean's simplifier state (the Rust driver's version is `simp/main.rs`'s
//! `inline_proj_inst`). `visit` and `visitCode` run in `StateRefT (Array CodeDecl) SimpM`, an
//! anonymous stack the generated exports have no handle for yet, so their symbols stay forwarders
//! to the originals; `inlineProjInst?` does their work itself.

use crate::compiler::lcnf::simp::simp_m::beta_reduce;
use crate::compiler::lcnf::simp::{find_ctor_val, find_let_decl, nat};
use lean_obj::LArray;
use lean_types::lean::compiler::lcnf::basic::{
    Arg, ArgView, Code, CodeDecl, CodeView, Decl, DeclValueView, LetValue, LetValueView, Purity,
};
use lean_types::lean::declaration::ConstructorValApi;
use lean_types::lean::exception::Exception;
use lean_types::lean::expr::FVarId;
use lean_types::monad::{CompilerM, LcnfSimpM};
use lean_types::prelude::*;

type Res<T> = Result<T, Exception>;

const PURE: u8 = Purity::Pure as u8;

fn compiler<'a, 'b>(s: &'a mut LcnfSimpM<'b>) -> &'a mut CompilerM<'b> {
    s.inner_mut().inner_mut()
}

/// `inlineProjInst? e`: a projection out of a type class instance, expanded to the element it
/// selects (when that element is not itself an instance): the declarations it takes and the
/// variable holding the element.
pub fn inline_proj_inst_q(
    s: &mut LcnfSimpM<'_>,
    e: &LetValue,
) -> Res<Option<(Vec<CodeDecl>, FVarId)>> {
    let LetValueView::Proj {
        idx: i,
        r#struct: st,
        ..
    } = e.view()
    else {
        return Ok(None);
    };
    let s_type =
        crate::compiler::lcnf::compiler_m_ports::entries::get_type(compiler(s), st.clone())?;
    if crate::compiler::lcnf::types::entries::is_class_q(compiler(s).inner_mut(), &s_type)?
        .get()
        .is_none()
    {
        return Ok(None);
    }
    let e_type = crate::compiler::lcnf::infer_type::entries::let_value_infer_type(
        compiler(s),
        lean_types::lean::compiler::lcnf::basic::Purity::from_repr(PURE),
        e.clone(),
    )?;
    if crate::compiler::lcnf::types::entries::is_class_q(compiler(s).inner_mut(), &e_type)?
        .get()
        .is_some()
    {
        return Ok(None);
    }
    let mut decls = Vec::new();
    // `projs`: the next projection last.
    match visit(s, st.clone(), vec![nat(i)], &mut decls)? {
        Some(f) => Ok(Some((decls, f))),
        None => {
            crate::compiler::lcnf::compiler_m_ports::entries::erase_code_decls(
                compiler(s),
                lean_types::lean::compiler::lcnf::basic::Purity::from_repr(PURE),
                &LArray::from_vec(decls),
            )?;
            Ok(None)
        }
    }
}

/// `inlineProjInst?.visit fvarId projs` (with `visitCode`), `projs` reversed (the next one last).
fn visit(
    s: &mut LcnfSimpM<'_>,
    fvar_id: FVarId,
    mut projs: Vec<usize>,
    decls: &mut Vec<CodeDecl>,
) -> Res<Option<FVarId>> {
    let mut fvar_id = fvar_id;
    loop {
        let Some(let_decl) = find_let_decl(compiler(s), &fvar_id)? else {
            return Ok(None);
        };
        match let_decl.value().view() {
            LetValueView::Proj {
                idx: i,
                r#struct: st,
                ..
            } => {
                projs.push(nat(i));
                fvar_id = st.clone();
            }
            LetValueView::Const {
                decl_name,
                us,
                args,
            } => {
                if let Some(ctor_val) = find_ctor_val(compiler(s), decl_name) {
                    let i = projs.pop().expect("inlineProjInst?: a projection");
                    let arg = args
                        .iter()
                        .nth(nat(ctor_val.num_params()) + i)
                        .cloned()
                        .unwrap_or_else(Arg::erased);
                    let f = match arg.view() {
                        ArgView::Fvar { fvar_id } => fvar_id.clone(),
                        ArgView::Erased | ArgView::Type { .. } => {
                            let aux = crate::compiler::lcnf::compiler_m_ports::entries::mk_let_decl_erased(
                                compiler(s),
                                lean_types::lean::compiler::lcnf::basic::Purity::from_repr(PURE),
                            )?;
                            let f = aux.fvar_id().clone();
                            decls.push(CodeDecl::r#let(aux));
                            f
                        }
                    };
                    if projs.is_empty() {
                        return Ok(Some(f));
                    }
                    fvar_id = f;
                } else {
                    let Some(sig) = crate::compiler::lcnf::phase_ext::get_decl_q(
                        compiler(s),
                        decl_name.clone(),
                    )?
                    .get()
                    .cloned() else {
                        return Ok(None);
                    };
                    if sig.fst().get() as u8 != PURE {
                        return Ok(None);
                    }
                    let decl = <Decl as lean_obj::Value>::cast_ref(sig.snd()).clone();
                    let DeclValueView::Code { code } = decl.value().view() else {
                        return Ok(None);
                    };
                    if decl.recursive() || decl.to_signature().params().len() != args.len() {
                        return Ok(None);
                    }
                    let params =
                        crate::compiler::lcnf::basic_ports::entries::decl_instantiate_params_level_params(
                            lean_types::lean::compiler::lcnf::basic::Purity::Pure,
                            decl.clone(),
                            us.clone(),
                        );
                    let code =
                        crate::compiler::lcnf::basic_ports::entries::code_instantiate_value_level_params(
                            code.clone(),
                            decl.to_signature().level_params().clone(),
                            us.clone(),
                        );
                    let code = beta_reduce(s, &params, &code, args, true)?;
                    // `visitCode code projs`.
                    let mut c: Code = code;
                    loop {
                        match c.view() {
                            CodeView::Let { decl, k } => {
                                decls.push(CodeDecl::r#let(decl.clone()));
                                let k = k.clone();
                                c = k;
                            }
                            CodeView::Fun { decl, k } => {
                                decls.push(CodeDecl::fun(decl.clone()));
                                let k = k.clone();
                                c = k;
                            }
                            CodeView::Return { fvar_id: f } => {
                                fvar_id = f.clone();
                                break;
                            }
                            _ => {
                                crate::compiler::lcnf::compiler_m_ports::entries::erase_code(
                                    compiler(s),
                                    lean_types::lean::compiler::lcnf::basic::Purity::from_repr(
                                        PURE,
                                    ),
                                    &c,
                                )?;
                                return Ok(None);
                            }
                        }
                    }
                }
            }
            // `.fvar`, `.lit`, `.erased`.
            _ => return Ok(None),
        }
    }
}

/// Entries for the generated exports (`ports.txt`, tactic-do's section).
pub mod entries {
    use super::*;

    #[lean_obj::lean_export("Lean.Compiler.LCNF.Simp.inlineProjInst?", boxed)]
    pub fn inline_proj_inst_q(
        s: &mut LcnfSimpM<'_>,
        e: LetValue,
    ) -> Res<lean_types::Option<lean_types::Prod<LArray<CodeDecl>, FVarId>>> {
        Ok(lean_types::Option::from_option(
            super::inline_proj_inst_q(s, &e)?
                .map(|(d, f)| lean_types::Prod::new(LArray::from_vec(d), f)),
        ))
    }
}

/// `inlineProjInst?.visit`/`visitCode` at Lean's ABI (`StateRefT (Array CodeDecl) SimpM`'s handle,
/// spec 016 FR42): the state's declarations handed to this module's walk and written back
/// (failures keep what was pushed, as `OptionT` over `StateRefT` does).
pub mod visit_entries {
    use super::*;
    use lean_types::monad::InlineProjM;

    /// `projs` as the walk keeps them: the next one last.
    fn projs_rev(projs: &lean_types::List<lean_obj::Nat>) -> Vec<usize> {
        let mut v: Vec<usize> = projs.iter().map(nat).collect();
        v.reverse();
        v
    }

    fn run(
        s: &mut InlineProjM<'_>,
        f: impl FnOnce(&mut LcnfSimpM<'_>, &mut Vec<CodeDecl>) -> Res<Option<FVarId>>,
    ) -> Res<lean_types::Option<FVarId>> {
        let mut decls: Vec<CodeDecl> = s.with_state(|d| d.iter().cloned().collect());
        let r = f(s.inner_mut(), &mut decls);
        s.state().update(|_| LArray::from_vec(decls));
        Ok(lean_types::Option::from_option(r?))
    }

    /// `inlineProjInst?.visit fvarId projs`.
    #[lean_obj::lean_export(
        "_private.Lean.Compiler.LCNF.Simp.InlineProj.0.Lean.Compiler.LCNF.Simp.inlineProjInst?.visit",
        boxed
    )]
    pub fn visit_entry(
        s: &mut InlineProjM<'_>,
        fvar_id: FVarId,
        projs: lean_types::List<lean_obj::Nat>,
    ) -> Res<lean_types::Option<FVarId>> {
        let p = projs_rev(&projs);
        run(s, |s, decls| visit(s, fvar_id, p, decls))
    }

    /// `inlineProjInst?.visitCode code projs`.
    #[lean_obj::lean_export(
        "_private.Lean.Compiler.LCNF.Simp.InlineProj.0.Lean.Compiler.LCNF.Simp.inlineProjInst?.visitCode",
        boxed
    )]
    pub fn visit_code_entry(
        s: &mut InlineProjM<'_>,
        code: Code,
        projs: lean_types::List<lean_obj::Nat>,
    ) -> Res<lean_types::Option<FVarId>> {
        let p = projs_rev(&projs);
        run(s, |s, decls| {
            let mut c = code;
            loop {
                match c.view() {
                    CodeView::Let { decl, k } => {
                        decls.push(CodeDecl::r#let(decl.clone()));
                        let k = k.clone();
                        c = k;
                    }
                    CodeView::Fun { decl, k } => {
                        decls.push(CodeDecl::fun(decl.clone()));
                        let k = k.clone();
                        c = k;
                    }
                    CodeView::Return { fvar_id } => return visit(s, fvar_id.clone(), p, decls),
                    _ => {
                        crate::compiler::lcnf::compiler_m_ports::entries::erase_code(
                            compiler(s),
                            lean_types::lean::compiler::lcnf::basic::Purity::Pure,
                            &c,
                        )?;
                        return Ok(None);
                    }
                }
            }
        })
    }
}
