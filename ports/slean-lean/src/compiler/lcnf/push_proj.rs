//! Port of `Lean.Compiler.LCNF.PushProj` (`src/Lean/Compiler/LCNF/PushProj.lean`): pushes the
//! projections declared right above a `cases` into the arms that use them (duplicating them when
//! several do), so that an arm loads only what it needs.

use crate::compiler::lcnf::basic::{
    IdSet, UsedSink, alt_code, alt_update_code, attach, code_decl_fvars, code_fvars, map_mono_m,
};
use crate::compiler::lcnf::code_form::LeanCode;
use lean_obj::LArray;
use lean_types::lean::compiler::lcnf::basic::{
    Alt, Arg, Cases, Code, CodeDecl, CodeDeclView, CodeView, Decl, DeclValue, DeclValueView,
    FunDecl, LetValueView, Purity,
};
use lean_types::lean::exception::Exception;
use lean_types::lean::expr::FVarId;
use lean_types::lean_std::data::hash_map::basic::HashMap;
use lean_types::monad::CompilerM;
use lean_types::prelude::*;
use slean_rt::containers::hash_map::HashMapExt;

type Res<T> = Result<T, Exception>;

const IMPURE: u8 = Purity::Impure as u8;

/// `Cases.pushProjs.go`. `decls` are still to consider, the last first; `alts` and `alts_used` are
/// the arms with the variables each uses; `ctx` holds the declarations kept above the `cases`, in
/// reverse, and `ctx_used` what they use. Lean's `go` runs in `CompilerM` but calls none of it.
/// The used sets (`FVarIdHashSet`s in Lean) are only asked what they hold: Rust sets here
/// (spec 023 FR71).
fn push_projs_go(
    mut decls: Vec<CodeDecl>,
    mut alts: LArray<Alt>,
    mut alts_used: Vec<IdSet>,
    mut ctx: Vec<CodeDecl>,
    mut ctx_used: IdSet,
) -> (Vec<CodeDecl>, LArray<Alt>) {
    loop {
        let Some(b) = decls.pop() else {
            ctx.reverse();
            return (ctx, alts);
        };
        // `push decl.fvarId` for a projection, `done ()` for anything else.
        let projected = match b.view() {
            CodeDeclView::Let { decl } => match decl.value().view() {
                LetValueView::Uproj { .. }
                | LetValueView::Oproj { .. }
                | LetValueView::Sproj { .. } => Some(decl.fvar_id().clone()),
                _ => None,
            },
            _ => None,
        };
        let Some(fvar) = projected else {
            // `done`: `bs.push b ++ ctx.reverse`.
            decls.push(b);
            ctx.reverse();
            decls.extend(ctx);
            return (decls, alts);
        };
        if !ctx_used.contains(&fvar) {
            // `alts.mapIdxM`: a new array, with the arms that use `fvar` getting `b` on top.
            alts = alts
                .iter()
                .enumerate()
                .map(|(i, alt)| {
                    if alts_used[i].contains(&fvar) {
                        alt_update_code(
                            alt,
                            attach(std::slice::from_ref(&b), alt_code(alt).clone()),
                        )
                    } else {
                        alt.clone()
                    }
                })
                .collect();
            for used in alts_used.iter_mut() {
                if used.contains(&fvar) {
                    code_decl_fvars(&b, used);
                }
            }
        } else {
            // `skip`.
            code_decl_fvars(&b, &mut ctx_used);
            ctx.push(b);
        }
    }
}

fn push_projs(m: &mut CompilerM<'_>, c: Cases, decls: Vec<CodeDecl>) -> Res<Code> {
    let alts_used: Vec<IdSet> = c
        .alts()
        .iter()
        .map(|alt| {
            let mut used = IdSet::default();
            code_fvars(LeanCode, alt_code(alt), &mut used);
            used
        })
        .collect();
    let mut ctx_used = IdSet::default();
    ctx_used.add(c.discr());
    let (bs, alts) = push_projs_go(decls, c.alts().clone(), alts_used, Vec::new(), ctx_used);
    let alts = map_mono_m(&alts, |alt| {
        Ok(alt_update_code(
            alt,
            push_proj_go(m, alt_code(alt).clone(), Vec::new())?,
        ))
    })?;
    // `Cases.updateAlts`: a new `Cases.mk`.
    let c = c.with_alts(alts);
    Ok(attach(&bs, Code::cases(c)))
}

/// `Lean.Compiler.LCNF.Cases.pushProjs`.
#[lean_obj::lean_export(
    "_private.Lean.Compiler.LCNF.PushProj.0.Lean.Compiler.LCNF.Cases.pushProjs",
    boxed
)]
pub fn cases_push_projs(m: &mut CompilerM<'_>, c: Cases, decls: LArray<CodeDecl>) -> Res<Code> {
    push_projs(m, c, decls.iter().cloned().collect())
}

/// `FunDecl.updateValue` (`updateFunDeclImp`, which records a changed declaration in the local
/// context).
fn update_value(m: &mut CompilerM<'_>, decl: &FunDecl, value: Code) -> Res<FunDecl> {
    crate::compiler::lcnf::compiler_m_ports::entries::update_fun_decl_imp(
        m,
        lean_types::lean::compiler::lcnf::basic::Purity::from_repr(IMPURE),
        decl.clone(),
        decl.r#type().clone(),
        decl.params().clone(),
        value,
    )
}

/// `Code.pushProj.go`: collects the declarations above the first `cases` (or terminal) into
/// `decls`. Its recursion on the continuation is a tail call: a loop here.
fn push_proj_go(m: &mut CompilerM<'_>, mut c: Code, mut decls: Vec<CodeDecl>) -> Res<Code> {
    loop {
        let k = match c.view() {
            CodeView::Let { decl, k } => {
                decls.push(CodeDecl::r#let(decl.clone()));
                k.clone()
            }
            CodeView::Jp { decl, k } => {
                let value = push_proj_go(m, decl.value().clone(), Vec::new())?;
                let decl = update_value(m, decl, value)?;
                decls.push(CodeDecl::jp(decl));
                k.clone()
            }
            CodeView::Oset { fvar_id, i, y, k } => {
                decls.push(CodeDecl::oset(fvar_id.clone(), i.clone(), y.clone()));
                k.clone()
            }
            CodeView::Uset { fvar_id, i, y, k } => {
                decls.push(CodeDecl::uset(fvar_id.clone(), i.clone(), y.clone()));
                k.clone()
            }
            CodeView::Sset {
                fvar_id,
                i,
                offset,
                y,
                ty,
                k,
            } => {
                decls.push(CodeDecl::sset(
                    fvar_id.clone(),
                    i.clone(),
                    offset.clone(),
                    y.clone(),
                    ty.clone(),
                ));
                k.clone()
            }
            CodeView::Inc {
                fvar_id,
                n,
                check,
                persistent,
                k,
            } => {
                decls.push(CodeDecl::inc(fvar_id.clone(), n.clone(), check, persistent));
                k.clone()
            }
            CodeView::Dec {
                fvar_id,
                n,
                check,
                persistent,
                objs_q,
                k,
            } => {
                decls.push(CodeDecl::dec(
                    fvar_id.clone(),
                    n.clone(),
                    check,
                    persistent,
                    objs_q.clone(),
                ));
                k.clone()
            }
            CodeView::Del { fvar_id, k } => {
                decls.push(CodeDecl::del(fvar_id.clone()));
                k.clone()
            }
            CodeView::SetTag { fvar_id, cidx, k } => {
                decls.push(CodeDecl::set_tag(fvar_id.clone(), cidx.clone()));
                k.clone()
            }
            CodeView::Cases { cases } => return push_projs(m, cases.clone(), decls),
            CodeView::Jmp { .. } | CodeView::Return { .. } | CodeView::Unreach { .. } => {
                return Ok(attach(&decls, c.clone()));
            }
            // `Code.fun` needs `pu = .pure`: impure code has none.
            CodeView::Fun { .. } => unreachable!("impure LCNF code has no `fun`"),
        };
        c = k;
    }
}

/// `Lean.Compiler.LCNF.Code.pushProj`.
#[lean_obj::lean_export(
    "_private.Lean.Compiler.LCNF.PushProj.0.Lean.Compiler.LCNF.Code.pushProj",
    boxed
)]
pub fn code_push_proj(m: &mut CompilerM<'_>, code: Code) -> Res<Code> {
    push_proj_go(m, code, Vec::new())
}

/// `Lean.Compiler.LCNF.Decl.pushProj`.
#[lean_obj::lean_export(
    "_private.Lean.Compiler.LCNF.PushProj.0.Lean.Compiler.LCNF.Decl.pushProj",
    boxed
)]
pub fn decl_push_proj(m: &mut CompilerM<'_>, decl: Decl) -> Res<Decl> {
    // `DeclValue.mapCodeM`: a new `.code`, an extern value itself.
    let value = match decl.value().view() {
        DeclValueView::Code { code } => DeclValue::code(push_proj_go(m, code.clone(), Vec::new())?),
        DeclValueView::Extern { .. } => decl.value().clone(),
    };
    let decl = decl.with_value(value);
    // `decl.internalize` with its defaults: an empty substitution, `uniqueIdents := false`.
    let subst: HashMap<FVarId, Arg> = HashMapExt::empty();
    crate::compiler::lcnf::internalize::decl_internalize(
        m,
        lean_types::lean::compiler::lcnf::basic::Purity::from_repr(IMPURE),
        decl,
        subst.into_obj(),
        false,
    )
}

// C entry signatures of `PushProj`'s forwarded declarations.

/// `Cases.pushProjs.go`'s C entry signature (Lean's `go` runs in `CompilerM` but calls none of
/// it).
#[lean_obj::lean_export(
    "_private.Lean.Compiler.LCNF.PushProj.0.Lean.Compiler.LCNF.Cases.pushProjs.go",
    boxed
)]
pub fn entry_cases_push_projs_go(
    _m: &mut CompilerM<'_>,
    decls: LArray<CodeDecl>,
    alts: LArray<Alt>,
    alts_used: LArray<crate::compiler::lcnf::basic::FVarIdHashSet>,
    ctx: LArray<CodeDecl>,
    ctx_used: crate::compiler::lcnf::basic::FVarIdHashSet,
) -> Res<lean_types::Prod<LArray<CodeDecl>, LArray<Alt>>> {
    use slean_rt::containers::hash_set::HashSetExt as _;
    // (the sets are only asked what they hold)
    let of_lean = |s: &crate::compiler::lcnf::basic::FVarIdHashSet| {
        s.fold(IdSet::default(), |mut acc, x| {
            acc.add(x);
            acc
        })
    };
    let (bs, alts) = push_projs_go(
        decls.iter().cloned().collect(),
        alts,
        alts_used.iter().map(of_lean).collect(),
        ctx.iter().cloned().collect(),
        of_lean(&ctx_used),
    );
    Ok(lean_types::Prod::new(LArray::from_vec(bs), alts))
}

/// `Code.pushProj.go`'s C entry signature.
#[lean_obj::lean_export(
    "_private.Lean.Compiler.LCNF.PushProj.0.Lean.Compiler.LCNF.Code.pushProj.go",
    boxed
)]
pub fn entry_code_push_proj_go(
    m: &mut CompilerM<'_>,
    c: Code,
    decls: LArray<CodeDecl>,
) -> Res<Code> {
    push_proj_go(m, c, decls.iter().cloned().collect())
}

lean_obj::import! {
    pap fn decl_push_proj_closure() -> lean_obj::closure::Closure = "l___private_Lean_Compiler_LCNF_PushProj_0__Lean_Compiler_LCNF_Decl_pushProj___boxed" / 6;
}

/// `pushProj occurrence`: the per-declaration pass of the impure phase running `Decl.pushProj`.
#[lean_obj::lean_export("Lean.Compiler.LCNF.pushProj")]
pub fn push_proj(
    occurrence: lean_obj::Nat,
) -> lean_types::lean::compiler::lcnf::pass_manager::Pass {
    crate::compiler::lcnf::pass_manager::pass_entries::mk_per_declaration(
        crate::compiler::closed!(
            lean_types::init::prelude::Name,
            lean_types::init::prelude::Name::str(
                lean_types::init::prelude::Name::anonymous(),
                lean_obj::LString::new("pushProj")
            )
        ),
        lean_types::lean::compiler::lcnf::compiler_m::Phase::from_repr(
            lean_types::lean::compiler::lcnf::compiler_m::Phase::Impure as u8,
        ),
        lean_obj::Value::into_obj(decl_push_proj_closure()),
        occurrence,
    )
}
