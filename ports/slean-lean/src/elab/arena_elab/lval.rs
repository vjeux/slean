//! Dot notation for the native elaborator (slean-meta-arena's `elab_lval`): the lowering of
//! `e.f` / `e.i` / `x.f` (`elabAppFn`'s field cases and `elabAppFnId`'s resolutions with fields),
//! and the environment lookups of `resolveLValAux` / `findMethod?` the arena asks for. Ported from
//! Lean v4.36.0's `src/Lean/Elab/App.lean` (Copyright (c) 2019 Microsoft Corporation, Apache 2.0).

use super::*;
use lean_types::init::prelude::SourceInfo;
use lean_types::lean::data::open_decl::OpenDecl;
use lean_types::lean::data::options::Options;
use lean_types::lean::declaration::ConstantInfoView;

pub(super) static KIND_PROJ: LeanLazy<Name> =
    LeanLazy::new(|| name_of(&["Lean", "Parser", "Term", "proj"]));
pub(super) static KIND_PIPE_PROJ: LeanLazy<Name> =
    LeanLazy::new(|| name_of(&["Lean", "Parser", "Term", "pipeProj"]));
static KIND_FIELD_IDX: LeanLazy<Name> = LeanLazy::new(|| name_of(&["fieldIdx"]));
static KIND_IDENT_PROJ: LeanLazy<Name> =
    LeanLazy::new(|| name_of(&["Lean", "Parser", "Term", "identProj"]));

/// Whether `kind` is `Term.proj` (`e.f`, `e.i`).
pub(super) fn is_proj(kind: &Name) -> bool {
    kind == KIND_PROJ.get()
}

/// Whether `kind` is `Term.pipeProj` (`e |>.f`, `e |>.i`, `e |>.f a b`).
pub(super) fn is_pipe_proj(kind: &Name) -> bool {
    kind == KIND_PIPE_PROJ.get()
}

/// Whether `stx` is `e |>.f` with no universes and no arguments: an application's head
/// `elabAppFn` takes apart (`elabFieldName e f`) rather than elaborating it, so it takes no
/// macro scope of its own (only `e`'s `elabTerm` does, when `e` is not an identifier).
pub(super) fn is_bare_pipe_proj(stx: &Syntax) -> bool {
    get_kind(stx.clone()) == *KIND_PIPE_PROJ.get()
        && get_args(&arg_at(stx, 3)).is_empty()
        && get_args(&arg_at(stx, 4)).is_empty()
}

/// One access as lowered: its simple field name or its index, and the syntax slot of the
/// `identProj` node around it (`addProjTermInfo`).
#[derive(Clone, Debug)]
pub(super) enum LoweredLVal {
    Field {
        name: Name,
        info_idx: u32,
        ref_idx: u32,
    },
    Idx {
        idx: u32,
        info_idx: u32,
        ref_idx: u32,
    },
}

impl LoweredLVal {
    pub(super) fn to_arena(
        &self,
        st: &mut slean_term::Local<'_>,
        intern_name: &mut dyn FnMut(&mut slean_term::Local<'_>, &Name) -> NameId,
    ) -> slean_meta_arena::elab_lval::LValSel {
        use slean_meta_arena::elab_lval::LValSel;
        match self {
            LoweredLVal::Field {
                name,
                info_idx,
                ref_idx,
            } => LValSel::Field {
                name: intern_name(st, name),
                levels: None,
                info_idx: *info_idx,
                ref_idx: *ref_idx,
            },
            LoweredLVal::Idx {
                idx,
                info_idx,
                ref_idx,
            } => LValSel::Idx {
                idx: *idx,
                levels: None,
                info_idx: *info_idx,
                ref_idx: *ref_idx,
            },
        }
    }
}

/// `e.f` / `e.i` as a term (`elabProj` is `elabAtom`: an application without arguments).
pub(super) fn lower_proj(
    m: &mut TermM<'_>,
    ctx: &mut LowerCtx,
    stx: &Syntax,
    depth: u32,
) -> TermResult<Option<LoweredTerm>> {
    let Some((base, lvals)) = lower_head(m, ctx, stx, depth, Vec::new())? else {
        return Ok(None);
    };
    let info_idx = ctx.info_slot(stx);
    Ok(Some(LoweredTerm::LVals {
        base: Box::new(base),
        lvals,
        args: Vec::new(),
        univ_checkpoint: false,
        info_idx,
    }))
}

/// `e |>.f`, `e |>.i`, and `e |>.f a₁ … aₙ` (`elabPipeProj`, `src/Lean/Elab/App.lean`).
pub(super) fn lower_pipe_proj(
    m: &mut TermM<'_>,
    ctx: &mut LowerCtx,
    stx: &Syntax,
    depth: u32,
) -> TermResult<Option<LoweredTerm>> {
    // Explicit `.{u}` on `|>.f` stays on `app.rs`.
    if !get_args(&arg_at(stx, 3)).is_empty() {
        return Ok(None);
    }
    let raw_args = get_args(&arg_at(stx, 4));
    for a in raw_args.iter() {
        let ak = get_kind(a.clone());
        if ak == *KIND_ELLIPSIS.get() || ak == *KIND_NAMED_ARG.get() {
            return Ok(None);
        }
    }
    let Some(lvals) = field_lvals(ctx, &arg_at(stx, 2)) else {
        return Ok(None);
    };
    let Some((base, lvals)) = lower_head(m, ctx, &arg_at(stx, 0), depth + 1, lvals)? else {
        return Ok(None);
    };
    let mut args = Vec::with_capacity(raw_args.len());
    for a in raw_args.iter() {
        let Some(la) = lower_syntax(m, ctx, a, None, depth + 1, true)? else {
            return Ok(None);
        };
        args.push(la);
    }
    let info_idx = ctx.info_slot(stx);
    Ok(Some(LoweredTerm::LVals {
        base: Box::new(base),
        lvals,
        args,
        univ_checkpoint: true,
        info_idx,
    }))
}

/// `elabAppFn f lvals` for a dot-notation head `f`: its field cases flattened in front of
/// `suffix`, then an identifier (`elabAppFnId`: its own fields first) or a term elaborated without
/// expected type. `None` outside the native subset.
fn lower_head(
    m: &mut TermM<'_>,
    ctx: &mut LowerCtx,
    f: &Syntax,
    depth: u32,
    suffix: Vec<LoweredLVal>,
) -> TermResult<Option<(LoweredTerm, Vec<LoweredLVal>)>> {
    if depth >= MAX_LOWER_DEPTH {
        return Ok(None);
    }
    let kind = get_kind(f.clone());
    if kind == *KIND_PROJ.get() {
        let Some(mut lvals) = field_lvals(ctx, &arg_at(f, 2)) else {
            return Ok(None);
        };
        lvals.extend(suffix);
        return lower_head(m, ctx, &arg_at(f, 0), depth + 1, lvals);
    }
    if kind == *KIND_PIPE_PROJ.get()
        && get_args(&arg_at(f, 3)).is_empty()
        && get_args(&arg_at(f, 4)).is_empty()
    {
        let Some(mut lvals) = field_lvals(ctx, &arg_at(f, 2)) else {
            return Ok(None);
        };
        lvals.extend(suffix);
        return lower_head(m, ctx, &arg_at(f, 0), depth + 1, lvals);
    }
    if kind == *KIND_IDENT.get() || kind == *KIND_EXPLICIT_UNIV.get() {
        // `elabAppFnId` on `f` or `f.{us}`: no `elabTerm`, no macro scope.
        let Some(t) = lower_syntax(m, ctx, f, Some(&kind), depth + 1, false)? else {
            return Ok(None);
        };
        return Ok(Some(match t {
            // `.id.{us}`: looked up in the whole term's expected type.
            LoweredTerm::DotIdent { .. } => return Ok(None),
            LoweredTerm::LVals {
                base,
                mut lvals,
                args,
                ..
            } if args.is_empty() => {
                lvals.extend(suffix);
                (*base, lvals)
            }
            other => (other, suffix),
        }));
    }
    if kind == *KIND_EXPLICIT.get() || kind == *KIND_DOT_IDENT.get() || kind == *KIND_HOLE.get() {
        // `elabAppFn` takes `@f` and `.f` apart itself and refuses `_`: `elabTerm` elaborates none
        // of them.
        return Ok(None);
    }
    // `elabTerm f none`.
    let Some(t) = lower_syntax(m, ctx, f, None, depth + 1, true)? else {
        return Ok(None);
    };
    Ok(Some((t, suffix)))
}

/// The accesses of a projection's field: a field index, or each component of an identifier.
fn field_lvals(ctx: &mut LowerCtx, field: &Syntax) -> Option<Vec<LoweredLVal>> {
    let kind = get_kind(field.clone());
    if kind == *KIND_FIELD_IDX.get() {
        let idx = slean_init::core_data::init::meta::defs::syntax_is_field_idx_q(field)
            .get()
            .and_then(|n| n.to_u64())?;
        // `Index must be greater than 0` is an error: the full elaborator reports it.
        if idx == 0 || idx > u32::MAX as u64 {
            return None;
        }
        let info_idx = ctx.info_slot(&ident_proj(field));
        let ref_idx = ctx.info_slot(field);
        return Some(vec![LoweredLVal::Idx {
            idx: idx as u32,
            info_idx,
            ref_idx,
        }]);
    }
    if kind != *KIND_IDENT.get() {
        return None;
    }
    let comps = crate::data::vocab::syntax::ident_components(field.clone(), &LOption::none());
    comps.iter().map(|c| field_lval(ctx, c)).collect()
}

/// `LVal.fieldName comp comp.getId.getString!` for an identifier component with a simple name.
fn field_lval(ctx: &mut LowerCtx, comp: &Syntax) -> Option<LoweredLVal> {
    let SyntaxView::Ident { val, .. } = comp.view() else {
        return None;
    };
    if !crate::data::data::name::is_atomic(val) {
        return None;
    }
    if !matches!(val.view(), lean_types::init::prelude::NameView::Str { .. }) {
        return None;
    }
    let info_idx = ctx.info_slot(&ident_proj(comp));
    let ref_idx = ctx.info_slot(comp);
    Some(LoweredLVal::Field {
        name: val.clone(),
        info_idx,
        ref_idx,
    })
}

/// `addProjTermInfo`'s syntax: an `identProj` node around the access.
fn ident_proj(stx: &Syntax) -> Syntax {
    Syntax::node(
        SourceInfo::none(),
        KIND_IDENT_PROJ.get().clone(),
        lean_obj::LArray::from_vec(vec![stx.clone()]),
    )
}

/// A local's or constant's resolution with fields (`resolveName'`): the head, whose node has the
/// identifier's first component ([`LowerCtx::ident_fields`]), its fields as accesses.
pub(super) fn lower_ident_fields(
    ctx: &mut LowerCtx,
    stx: &Syntax,
    head: LoweredHead,
    n_fields: usize,
) -> Option<LoweredTerm> {
    let comps = crate::data::vocab::syntax::ident_components(
        stx.clone(),
        &LOption::some(Nat::from_u64(n_fields as u64)),
    );
    let mut it = comps.iter();
    it.next()?;
    let base_info = ctx.info_slot(stx);
    ctx.ident_fields.insert(base_info, n_fields as u64);
    let base = match head {
        LoweredHead::FVar(slot) => LoweredTerm::FVar {
            slot,
            info_idx: base_info,
        },
        LoweredHead::Const(name) => LoweredTerm::Const {
            name,
            levels: None,
            info_idx: base_info,
        },
    };
    let lvals: Option<Vec<LoweredLVal>> = it.map(|c| field_lval(ctx, c)).collect();
    let lvals = lvals?;
    if lvals.len() != n_fields {
        return None;
    }
    let info_idx = ctx.info_slot(stx);
    Some(LoweredTerm::LVals {
        base: Box::new(base),
        lvals,
        args: Vec::new(),
        univ_checkpoint: false,
        info_idx,
    })
}

/// The head of an identifier with fields.
pub(super) enum LoweredHead {
    FVar(usize),
    Const(Name),
}

/// The full names of the auxiliary declarations in scope (the functions being defined), as
/// `resolveLValAux` compares them (`privateToUserName`): a method access naming one is a local
/// recursive call (`LValResolution.localRec`), which [`lval_target`] declines.
pub(crate) fn aux_decl_full_names(m: &TermM<'_>) -> Vec<Name> {
    use slean_rt::containers::tree_map::TreeMapExt as _;
    let lctx = m.inner().ctx().lctx().clone();
    let aux = lean_types::lean_std::data::tree_map::basic::TreeMap::<
        lean_types::lean::expr::FVarId,
        Name,
    >::from_obj(lctx.aux_decl_to_full_name().clone());
    if aux.is_empty() {
        return Vec::new();
    }
    let qc = |a: &lean_types::lean::expr::FVarId, b: &lean_types::lean::expr::FVarId| {
        use lean_types::lean::expr::FVarIdApi as _;
        slean_rt::containers::name::quick_cmp(a.name(), b.name())
    };
    let decls = crate::data::data::persistent_array::to_array(lctx.decls());
    decls
        .iter()
        .filter_map(|d| d.get().cloned())
        .filter(crate::data::vocab::local_context::is_aux_decl)
        .filter_map(|decl| {
            let fvar_id = crate::data::vocab::local_context::fvar_id(&decl);
            aux.get(qc, &fvar_id).cloned()
        })
        .map(crate::core::private_name::private_to_user_name)
        .collect()
}

/// An access as the arena asks for it ([`slean_meta_arena::elab_lval::LValKey`]), in Lean's names.
pub(crate) enum ObjKey {
    Field(Name),
    Idx(u32),
}

/// What an access resolves to ([`slean_meta_arena::elab_lval::LValTarget`]), in Lean's names.
pub(crate) enum ObjTarget {
    ProjFn {
        path: Vec<Name>,
        proj_fn: Name,
        num_params: u32,
    },
    Method {
        name: Name,
        base: Name,
    },
}

/// [`slean_meta_arena::elab_lval::LValLookup`] in Lean's names.
pub(crate) enum ObjLookup {
    Found(ObjTarget),
    NotFound,
    /// Not found, and the error has a hint (`slean_meta_arena::elab_lval::LValLookup`).
    NotFoundHint,
    Decline,
}

/// `resolveLValAux`'s lookups for `key` on a value whose type is headed by the constant `s`
/// (`None`: a function type). `NotFound` where Lean throws (the arena unfolds the type and
/// retries), `Decline` where Lean succeeds outside the native subset.
pub(crate) fn lval_target(
    env: &LeanEnvironment,
    opts: &Options,
    open_decls: &lean_types::List<OpenDecl>,
    aux_full_names: &[Name],
    s: Option<&Name>,
    key: &ObjKey,
) -> ObjLookup {
    use slean_init::core_data::init::prelude::name_append;
    let Some(s) = s else {
        // `.forallE`: `Function.f` when the environment has it.
        let ObjKey::Field(f) = key else {
            return ObjLookup::NotFound;
        };
        let function = name_of(&["Function"]);
        let full = name_append(function.clone(), f.clone());
        if !crate::env::environment::contains_name(env, &full, false) {
            return ObjLookup::NotFound;
        }
        return method(env, full, function);
    };
    let is_structure = crate::env::structure::is_structure(env.clone(), s.clone());
    match key {
        ObjKey::Idx(idx) => {
            // `matchConstStructure`: an inductive type with one constructor.
            let Some(ci) = crate::env::environment::find(env, s, false) else {
                return ObjLookup::NotFound;
            };
            let ConstantInfoView::InductInfo { val } = ci.view() else {
                return ObjLookup::NotFound;
            };
            let ctors: Vec<Name> = val.ctors().iter().cloned().collect();
            let [ctor] = ctors.as_slice() else {
                return ObjLookup::NotFound;
            };
            let Some(ctor_ci) = crate::env::environment::find(env, ctor, false) else {
                return ObjLookup::NotFound;
            };
            let ConstantInfoView::CtorInfo { val: ctor_val } = ctor_ci.view() else {
                return ObjLookup::NotFound;
            };
            let num_fields = ctor_val.num_fields().to_u64().unwrap_or(u64::MAX);
            if u64::from(*idx) - 1 >= num_fields {
                return ObjLookup::NotFound;
            }
            if !is_structure {
                // `projIdx`: an `Expr.proj`.
                return ObjLookup::Decline;
            }
            let fields = crate::env::structure::get_structure_fields(env.clone(), s.clone());
            let Some(field) = fields.iter().nth(*idx as usize - 1).cloned() else {
                return ObjLookup::Decline;
            };
            proj_fn(env, s, s.clone(), &field)
        }
        ObjKey::Field(f) => {
            if is_structure
                && let Some(base) = crate::env::structure::find_field_q(env.clone(), s.clone(), f)
                    .get()
                    .cloned()
            {
                return proj_fn(env, s, base, f);
            }
            // `findMethod?`: `S.f` in `S`'s namespace, resolved without the current namespace.
            let full = name_append(
                crate::core::private_name::private_to_user_name(s.clone()),
                f.clone(),
            );
            match resolve_in_namespace(env, opts, open_decls, aux_full_names, full.clone()) {
                NameLookup::Found(name) => ObjLookup::Found(ObjTarget::Method {
                    name,
                    base: s.clone(),
                }),
                NameLookup::Decline => ObjLookup::Decline,
                // The other namespaces of a structure's resolution order (Lean computes and caches
                // it in the environment).
                NameLookup::NotFound if is_structure => ObjLookup::Decline,
                // `throwInvalidFieldAt`.
                NameLookup::NotFound
                    if !crate::elab::app::field_suggestions(env, &full).is_empty() =>
                {
                    ObjLookup::NotFoundHint
                }
                // Errors.
                NameLookup::NotFound | NameLookup::Ambiguous => ObjLookup::NotFound,
            }
        }
    }
}

/// What a name in a type's namespace is ([`resolve_in_namespace`]).
pub(crate) enum NameLookup {
    Found(Name),
    NotFound,
    Ambiguous,
    /// Lean's to resolve.
    Decline,
}

/// `ResolveName.resolveGlobalName env opts .anonymous openDecls full`, the candidates without
/// fields, as `findMethod?` and `resolveDottedIdentFn` look up `S.f`: without the current
/// namespace. A local recursive call (`resolveLocalName`) and what [`needs_lean`] are left to Lean.
pub(crate) fn resolve_in_namespace(
    env: &LeanEnvironment,
    opts: &lean_types::lean::data::options::Options,
    open_decls: &lean_types::List<lean_types::lean::data::open_decl::OpenDecl>,
    aux_full_names: &[Name],
    full: Name,
) -> NameLookup {
    if aux_full_names.contains(&full) {
        return NameLookup::Decline;
    }
    let candidates = crate::env::resolve_name::resolve_global_name(
        env.clone(),
        opts,
        Name::anonymous(),
        open_decls.clone(),
        full,
    );
    let mut candidates = candidates.iter().filter(|p| p.snd().is_nil());
    match (candidates.next(), candidates.next()) {
        (None, _) => NameLookup::NotFound,
        (Some(_), Some(_)) => NameLookup::Ambiguous,
        (Some(c), None) if needs_lean(env, c.fst()) => NameLookup::Decline,
        (Some(c), None) => NameLookup::Found(c.fst().clone()),
    }
}

/// `projFn`: field `f` of `base`, a parent of `s` or `s` itself.
fn proj_fn(env: &LeanEnvironment, s: &Name, base: Name, f: &Name) -> ObjLookup {
    let Some(path) =
        crate::env::structure::get_path_to_base_structure_q(env.clone(), &base, s.clone())
            .get()
            .cloned()
    else {
        return ObjLookup::Decline;
    };
    let Some(info) = crate::env::structure::get_field_info_q(env.clone(), base.clone(), f.clone())
        .get()
        .cloned()
    else {
        return ObjLookup::Decline;
    };
    let proj_fn = info.proj_fn().clone();
    // A private projection may be inaccessible (an error); a deprecated one warns.
    if crate::core::private_name::is_private_name(&proj_fn)
        || crate::elab::linter::deprecated::is_deprecated(env, &proj_fn)
    {
        return ObjLookup::Decline;
    }
    let Some(ci) = crate::env::environment::find(env, &base, false) else {
        return ObjLookup::Decline;
    };
    let ConstantInfoView::InductInfo { val } = ci.view() else {
        return ObjLookup::Decline;
    };
    let Some(num_params) = val
        .num_params()
        .to_u64()
        .and_then(|n| u32::try_from(n).ok())
    else {
        return ObjLookup::Decline;
    };
    ObjLookup::Found(ObjTarget::ProjFn {
        path: path.iter().cloned().collect(),
        proj_fn,
        num_params,
    })
}

/// `const`: the declaration `c` ([`needs_lean`] excepted).
fn method(env: &LeanEnvironment, c: Name, base: Name) -> ObjLookup {
    if needs_lean(env, &c) {
        return ObjLookup::Decline;
    }
    ObjLookup::Found(ObjTarget::Method { name: c, base })
}

/// Whether the function `c` is one whose application Lean's elaborator is left: private (what
/// `resolveName` checks), deprecated (a warning), or elaborated as an eliminator
/// (`shouldElabAsElim`).
fn needs_lean(env: &LeanEnvironment, c: &Name) -> bool {
    super::private_needs_lean(env, c)
        || crate::elab::linter::deprecated::is_deprecated(env, c)
        || crate::env::monad_env::is_rec_core(env.clone(), c.clone())
        || crate::core::aux_recursor::is_cases_on_recursor(env.clone(), c.clone())
        || crate::core::aux_recursor::is_b_rec_on_recursor(env.clone(), c.clone())
        || crate::core::aux_recursor::is_rec_on_recursor(env.clone(), c.clone())
        || crate::env::attributes::has_tag(
            crate::lean_globals::lean::elab::app::ELAB_AS_ELIM.get(),
            env.clone(),
            c.clone(),
        )
}
