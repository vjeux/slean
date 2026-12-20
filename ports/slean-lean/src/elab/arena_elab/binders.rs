//! Binders for the native elaborator (slean-meta-arena's `elab_binders`): the lowering of
//! `fun x => e` / `fun (x : A) => e` (`expandFunBinders` and `toBinderViews`), of `∀ x, p` and
//! `(x : A) → B` (`elabForall`, `elabDepArrow`), the identifiers naming those binders in their
//! bodies, and the local contexts of the `TermInfo`s recorded under them. Ported from Lean
//! v4.36.0's `src/Lean/Elab/Binders.lean` (Copyright (c) 2019 Microsoft Corporation, Apache 2.0).

use super::*;
use lean_types::lean::expr::{BinderInfo as LBinderInfo, FVarId as LFVarId};
use lean_types::lean::local_context::LocalContext;

static KIND_FUN: LeanLazy<Name> = LeanLazy::new(|| name_of(&["Lean", "Parser", "Term", "fun"]));
static KIND_FORALL: LeanLazy<Name> =
    LeanLazy::new(|| name_of(&["Lean", "Parser", "Term", "forall"]));
static KIND_DEP_ARROW: LeanLazy<Name> =
    LeanLazy::new(|| name_of(&["Lean", "Parser", "Term", "depArrow"]));
static KIND_LET: LeanLazy<Name> = LeanLazy::new(|| name_of(&["Lean", "Parser", "Term", "let"]));
static KIND_HAVE: LeanLazy<Name> = LeanLazy::new(|| name_of(&["Lean", "Parser", "Term", "have"]));
static KIND_LET_CONFIG: LeanLazy<Name> =
    LeanLazy::new(|| name_of(&["Lean", "Parser", "Term", "letConfig"]));
static KIND_LET_ID_DECL: LeanLazy<Name> =
    LeanLazy::new(|| name_of(&["Lean", "Parser", "Term", "letIdDecl"]));
static KIND_LET_PAT_DECL: LeanLazy<Name> =
    LeanLazy::new(|| name_of(&["Lean", "Parser", "Term", "letPatDecl"]));
static KIND_BASIC_FUN: LeanLazy<Name> =
    LeanLazy::new(|| name_of(&["Lean", "Parser", "Term", "basicFun"]));
static KIND_EXPLICIT_BINDER: LeanLazy<Name> =
    LeanLazy::new(|| name_of(&["Lean", "Parser", "Term", "explicitBinder"]));
static KIND_IMPLICIT_BINDER: LeanLazy<Name> =
    LeanLazy::new(|| name_of(&["Lean", "Parser", "Term", "implicitBinder"]));
static KIND_STRICT_IMPLICIT_BINDER: LeanLazy<Name> =
    LeanLazy::new(|| name_of(&["Lean", "Parser", "Term", "strictImplicitBinder"]));

/// Whether `kind` is `Term.fun`.
pub(super) fn is_fun(kind: &Name) -> bool {
    kind == KIND_FUN.get()
}

/// Whether `kind` is `Term.forall` or `Term.depArrow`, which `elabBinders` elaborates in a
/// `universeConstraintsCheckpoint`.
pub(super) fn is_forall(kind: &Name) -> bool {
    kind == KIND_FORALL.get() || kind == KIND_DEP_ARROW.get()
}

/// Whether `kind` is `Term.let` or `Term.have`.
pub(super) fn is_let(kind: &Name) -> bool {
    kind == KIND_LET.get() || kind == KIND_HAVE.get()
}

/// A binder as lowered (`BinderView`): its name, its type (`mkHole ref` when it has none), its
/// binder info, and the syntax slot of its `ref`, where its `TermInfo` goes.
pub(super) struct LoweredBinder {
    name: Name,
    ty: Box<LoweredTerm>,
    bi: slean_term::BinderInfo,
    ref_idx: u32,
}

impl LoweredBinder {
    pub(super) fn ty(&self) -> &LoweredTerm {
        &self.ty
    }

    pub(super) fn to_arena(
        &self,
        st: &mut slean_term::Local<'_>,
        intern_name: &mut dyn FnMut(&mut slean_term::Local<'_>, &Name) -> NameId,
        fvars: &[ExprId],
    ) -> slean_meta_arena::elab_binders::FunBinder {
        slean_meta_arena::elab_binders::FunBinder {
            name: intern_name(st, &self.name),
            ty: Box::new(self.ty.to_arena(st, intern_name, fvars)),
            bi: self.bi,
            ref_idx: self.ref_idx,
        }
    }
}

/// Pure counterpart of `term_mk_fresh_binder_name`: computes `x._@.<quot>._hyg.<scope>` using
/// `next_macro_scope + ctx.pending_scope_bumps` and increments `ctx.pending_scope_bumps` without
/// mutating `Core.State` until commit.
fn fresh_binder_name(m: &TermM<'_>, ctx: &mut LowerCtx) -> Name {
    use lean_types::lean::core_m::{ColdApi as _, ContextApi as _, StateApi as _};
    ctx.note_hyg_event();
    let quot = m.inner().inner().ctx().to_cold().quot_context().clone();
    let base = m
        .inner()
        .inner()
        .with_state(|s| s.next_macro_scope().clone());
    let scope = base.add(&lean_obj::Nat::from_u64(ctx.pending_scope_bumps));
    ctx.pending_scope_bumps += 1;
    slean_init::core_data::init::prelude::add_macro_scope(
        quot,
        slean_init::core_data::init::prelude::name_mk_simple(LString::new("x")),
        scope,
    )
}

/// A binder's syntax as `toBinderViews` reads it (`ref`, `id`, `type`, `bi`), after
/// `expandFunBinders`: an identifier or hole `_`, `(x _ : A)`, `{x _ : A}`, `⦃x _ : A⦄`, or
/// `(x : A)` / `(_ : A)` (a type ascription). Patterns and instance binders are not lowered.
fn binder_views(binder: &Syntax) -> Option<Vec<(Syntax, Syntax, slean_term::BinderInfo)>> {
    use slean_term::BinderInfo as BI;
    let kind = get_kind(binder.clone());
    if kind == *KIND_IDENT.get() || kind == *KIND_HOLE.get() {
        let hole = slean_init::core_data::init::meta::defs::mk_hole(binder, false)
            .raw()
            .clone();
        return Some(vec![(binder.clone(), hole, BI::Default)]);
    }
    let bi = if kind == *KIND_EXPLICIT_BINDER.get() {
        // `(x y : A := v)` and `(x : A := by t)` are not lambda binders' (`binderDefault`).
        if !get_args(&arg_at(binder, 3)).is_empty() {
            return None;
        }
        BI::Default
    } else if kind == *KIND_IMPLICIT_BINDER.get() {
        BI::Implicit
    } else if kind == *KIND_STRICT_IMPLICIT_BINDER.get() {
        BI::StrictImplicit
    } else if kind == *KIND_TYPE_ASCRIPTION.get() {
        // `getFunBinderIds?` of a single identifier or hole; `(x : A)` / `(_ : A)` explicit.
        let id = arg_at(binder, 1);
        let ik = get_kind(id.clone());
        if ik != *KIND_IDENT.get() && ik != *KIND_HOLE.get() {
            return None;
        }
        let ty = get_args(&arg_at(binder, 3)).iter().next().cloned();
        let ty = ty.unwrap_or_else(|| {
            slean_init::core_data::init::meta::defs::mk_hole(binder, false)
                .raw()
                .clone()
        });
        return Some(vec![(id, ty, BI::Default)]);
    } else {
        return None;
    };
    // `expandBinderType id type`.
    let ty_node = arg_at(binder, 2);
    let mut views = Vec::new();
    for id in get_args(&arg_at(binder, 1)).iter() {
        let ik = get_kind(id.clone());
        if ik != *KIND_IDENT.get() && ik != *KIND_HOLE.get() {
            return None;
        }
        let ty = crate::elab::binders::expand_binder_type(id, &ty_node);
        views.push((id.clone(), ty, bi));
    }
    Some(views)
}

/// `elabFun` on `fun binders* => body` (`basicFun`), the binders elaborated in order, each one's
/// type with the previous ones in scope, then the body under all of them.
pub(super) fn lower_fun(
    m: &mut TermM<'_>,
    ctx: &mut LowerCtx,
    stx: &Syntax,
    depth: u32,
) -> TermResult<Option<LoweredTerm>> {
    let basic = arg_at(stx, 1);
    if get_kind(basic.clone()) != *KIND_BASIC_FUN.get() || !get_args(&arg_at(&basic, 1)).is_empty()
    {
        return Ok(None);
    }
    let open = ctx.binders.len();
    let r = lower_fun_go(m, ctx, stx, &basic, depth);
    ctx.binders.truncate(open);
    ctx.binder_scopes.truncate(open);
    r
}

fn lower_fun_go(
    m: &mut TermM<'_>,
    ctx: &mut LowerCtx,
    stx: &Syntax,
    basic: &Syntax,
    depth: u32,
) -> TermResult<Option<LoweredTerm>> {
    let binder_stxs: Vec<Syntax> = get_args(&arg_at(basic, 0)).iter().cloned().collect();
    let Some(binders) = lower_binders(m, ctx, &binder_stxs, depth, true)? else {
        return Ok(None);
    };
    // `elabTermEnsuringType body expectedType?`.
    let body = arg_at(basic, 3);
    let Some(body) = lower_syntax(m, ctx, &body, None, depth + 1, true)? else {
        return Ok(None);
    };
    let info_idx = ctx.info_slot(stx);
    Ok(Some(LoweredTerm::Fun {
        binders,
        body: Box::new(body),
        info_idx,
    }))
}

/// `elabForall` on `∀ binders*, body` and `elabDepArrow` on `binder → body`: the binders as
/// `elabBinders` elaborates them, then the body with `elabType` under all of them.
pub(super) fn lower_forall(
    m: &mut TermM<'_>,
    ctx: &mut LowerCtx,
    stx: &Syntax,
    depth: u32,
) -> TermResult<Option<LoweredTerm>> {
    let (binder_stxs, body): (Vec<Syntax>, Syntax) = if get_kind(stx.clone()) == *KIND_FORALL.get()
    {
        // `∀ binders* : ty, body` is `expandForall`'s: only its expansion is elaborated.
        if !get_args(&arg_at(stx, 2)).is_empty() {
            return Ok(None);
        }
        (
            get_args(&arg_at(stx, 1)).iter().cloned().collect(),
            arg_at(stx, 4),
        )
    } else {
        (vec![arg_at(stx, 0)], arg_at(stx, 2))
    };
    let open = ctx.binders.len();
    let r = (|| {
        let Some(binders) = lower_binders(m, ctx, &binder_stxs, depth, false)? else {
            return Ok(None);
        };
        // `elabType term`.
        let Some(body) = lower_syntax(m, ctx, &body, None, depth + 1, true)? else {
            return Ok(None);
        };
        let info_idx = ctx.info_slot(stx);
        Ok(Some(LoweredTerm::Forall {
            binders,
            body: Box::new(body),
            info_idx,
        }))
    })();
    ctx.binders.truncate(open);
    ctx.binder_scopes.truncate(open);
    r
}

/// `elabLetDecl` / `elabHaveDecl` on binderless `let x [: ty] := val; body` and
/// `have x [: ty] := val; body` (`letIdDecl` without config flags or parameters).
pub(super) fn lower_let(
    m: &mut TermM<'_>,
    ctx: &mut LowerCtx,
    stx: &Syntax,
    depth: u32,
) -> TermResult<Option<LoweredTerm>> {
    use lean_types::lean::elab::binders::LetIdDeclViewApi as _;
    let nondep = get_kind(stx.clone()) == *KIND_HAVE.get();
    let arg1 = arg_at(stx, 1);
    let decl_idx = if get_kind(arg1.clone()) == *KIND_LET_CONFIG.get() {
        // Any explicit config option (`+zeta`, `+usedOnly`, `+generalize`, `+postponeValue`,
        // `eq := h`) is left to Lean's `elab_let_decl_core`.
        if !get_args(&arg_at(&arg1, 0)).is_empty() {
            return Ok(None);
        }
        2
    } else {
        1
    };
    let let_decl = arg_at(&arg_at(stx, decl_idx), 0);
    let decl_kind = get_kind(let_decl.clone());
    let (id_stx, id_name, ty_stx, val_stx) = if decl_kind == *KIND_LET_ID_DECL.get() {
        let view = crate::elab::binders::mk_let_id_decl_view(&let_decl);
        if !view.binders().is_empty() {
            return Ok(None);
        }
        let id = view.id().clone();
        let id_name = if let SyntaxView::Ident { val, .. } = id.view() {
            let erased = crate::meta_match::util::erase_macro_scopes(val);
            if !crate::data::data::name::is_atomic(&erased) {
                return Ok(None);
            }
            val.clone()
        } else if get_kind(id.clone()) == *KIND_HOLE.get() {
            fresh_binder_name(m, ctx)
        } else {
            return Ok(None);
        };
        (id, id_name, view.r#type().clone(), view.value().clone())
    } else if decl_kind == *KIND_LET_PAT_DECL.get() {
        let pat = arg_at(&let_decl, 0);
        if get_kind(pat.clone()) != *KIND_HOLE.get() {
            return Ok(None);
        }
        let opt_type = arg_at(&let_decl, 2);
        let val = arg_at(&let_decl, 4);
        let id_name = fresh_binder_name(m, ctx);
        let ty = crate::elab::binders_util::expand_opt_type(&pat, &opt_type);
        (pat, id_name, ty, val)
    } else {
        return Ok(None);
    };
    // `type` and `value` are lowered outside the binding's scope.
    let Some(ty) = lower_syntax(m, ctx, &ty_stx, None, depth + 1, true)? else {
        return Ok(None);
    };
    let Some(val) = lower_syntax(m, ctx, &val_stx, None, depth + 1, true)? else {
        return Ok(None);
    };
    let ref_idx = ctx.info_slot(&id_stx);
    let open = ctx.binders.len();
    ctx.binders.push(id_name.clone());
    ctx.binder_scopes.push(ctx.binders_opened);
    ctx.binders_opened += 1;
    let body_stx = arg_at(stx, decl_idx + 2);
    let body = lower_syntax(m, ctx, &body_stx, None, depth + 1, true);
    ctx.binders.truncate(open);
    ctx.binder_scopes.truncate(open);
    let Some(body) = body? else {
        return Ok(None);
    };
    let info_idx = ctx.info_slot(stx);
    Ok(Some(LoweredTerm::Let {
        name: id_name.clone(),
        ty: Box::new(ty),
        val: Box::new(val),
        body: Box::new(body),
        nondep,
        ref_idx,
        info_idx,
    }))
}

/// The binders `binder_stxs` (`toBinderViews` of each), each one's type lowered under the binders
/// before it (`elabType binderView.type`), each one opened for what follows. `None` outside the
/// native subset.
fn lower_binders(
    m: &mut TermM<'_>,
    ctx: &mut LowerCtx,
    binder_stxs: &[Syntax],
    depth: u32,
    is_fun: bool,
) -> TermResult<Option<Vec<LoweredBinder>>> {
    let mut binders = Vec::new();
    for binder in binder_stxs {
        let Some(views) = binder_views(binder) else {
            return Ok(None);
        };
        if is_fun {
            // `expandFunBinders` splits `(a _ : A)` into separate `(a : A)` and `(_ : A)`
            // binders, so each binder's `_` name is minted only after the previous binder's type.
            for (id, ty_stx, bi) in views {
                let val = if let SyntaxView::Ident { val, .. } = id.view() {
                    let erased = crate::meta_match::util::erase_macro_scopes(val);
                    if !crate::data::data::name::is_atomic(&erased) {
                        return Ok(None);
                    }
                    val.clone()
                } else if get_kind(id.clone()) == *KIND_HOLE.get() {
                    fresh_binder_name(m, ctx)
                } else {
                    return Ok(None);
                };
                let Some(ty) = lower_syntax(m, ctx, &ty_stx, None, depth + 1, true)? else {
                    return Ok(None);
                };
                let ref_idx = ctx.info_slot(&id);
                ctx.binders.push(val.clone());
                ctx.binder_scopes.push(ctx.binders_opened);
                ctx.binders_opened += 1;
                binders.push(LoweredBinder {
                    name: val,
                    ty: Box::new(ty),
                    bi,
                    ref_idx,
                });
            }
        } else {
            // Match `elabBinders` -> `toBinderViews`: mint all fresh `_` binder names in this
            // binder group before elaborating any of their types.
            let mut resolved = Vec::with_capacity(views.len());
            for (id, ty_stx, bi) in views {
                let val = if let SyntaxView::Ident { val, .. } = id.view() {
                    let erased = crate::meta_match::util::erase_macro_scopes(val);
                    if !crate::data::data::name::is_atomic(&erased) {
                        return Ok(None);
                    }
                    val.clone()
                } else if get_kind(id.clone()) == *KIND_HOLE.get() {
                    fresh_binder_name(m, ctx)
                } else {
                    return Ok(None);
                };
                resolved.push((id, val, ty_stx, bi));
            }
            for (id, val, ty_stx, bi) in resolved {
                let Some(ty) = lower_syntax(m, ctx, &ty_stx, None, depth + 1, true)? else {
                    return Ok(None);
                };
                let ref_idx = ctx.info_slot(&id);
                ctx.binders.push(val.clone());
                ctx.binder_scopes.push(ctx.binders_opened);
                ctx.binders_opened += 1;
                binders.push(LoweredBinder {
                    name: val,
                    ty: Box::new(ty),
                    bi,
                    ref_idx,
                });
            }
        }
    }
    Ok(Some(binders))
}

/// `resolveLocalName` on an identifier when binders of the session are in scope: `Some(Some(_))`
/// for the innermost one named exactly so, `Some(None)` (not lowered) when one of them could still
/// be what it names (a field access on it, or another hygiene of its name), `None` when none can.
pub(super) fn lower_bound_ident(
    ctx: &mut LowerCtx,
    stx: &Syntax,
    val: &Name,
) -> Option<Option<LoweredTerm>> {
    if ctx.binders.is_empty() {
        return None;
    }
    if let Some(idx) = ctx.binders.iter().rposition(|b| b == val) {
        let info_idx = ctx.info_slot(stx);
        return Some(Some(LoweredTerm::Bound {
            idx: idx as u32,
            info_idx,
        }));
    }
    let erased = crate::meta_match::util::erase_macro_scopes(val);
    let shadowed = ctx.binders.iter().any(|b| {
        let b = crate::meta_match::util::erase_macro_scopes(b);
        crate::data::data::name::is_prefix_of(&b, &erased)
    });
    shadowed.then_some(None)
}

/// The local context of each binder the session opened (`ElabOut::locals`, outermost first): its
/// enclosing binder's, or `base`, with the binder declared in it (`lctx.mkLocalDecl fvarId id type
/// bi (kind := .ofBinderName id)`), `fvar_id`, `user_name` and `ty` its declaration's.
pub(crate) fn local_context(
    parent: &LocalContext,
    fvar_id: LFVarId,
    user_name: Name,
    ty: Expr,
    bi: slean_term::BinderInfo,
) -> LocalContext {
    let bi = match bi {
        slean_term::BinderInfo::Default => LBinderInfo::Default,
        slean_term::BinderInfo::Implicit => LBinderInfo::Implicit,
        slean_term::BinderInfo::StrictImplicit => LBinderInfo::StrictImplicit,
        slean_term::BinderInfo::InstImplicit => LBinderInfo::InstImplicit,
    };
    let kind = crate::data::vocab::local_context::kind_of_binder_name(&user_name);
    crate::data::vocab::local_context::mk_local_decl(
        parent.clone(),
        fvar_id,
        user_name,
        ty,
        bi,
        kind,
    )
}

/// Like [`local_context`], for a `let` (`nondep = false`) or `have` (`nondep = true`) local
/// declaration (`LocalContext.mkLetDecl`).
pub(crate) fn local_let_context(
    parent: &LocalContext,
    fvar_id: LFVarId,
    user_name: Name,
    ty: Expr,
    val: Expr,
    nondep: bool,
) -> LocalContext {
    let kind = crate::data::vocab::local_context::kind_of_binder_name(&user_name);
    crate::data::vocab::local_context::mk_let_decl(
        parent.clone(),
        fvar_id,
        user_name,
        ty,
        val,
        nondep,
        kind,
    )
}
