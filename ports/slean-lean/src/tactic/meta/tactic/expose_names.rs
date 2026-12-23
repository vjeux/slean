//! `Lean.Meta.Tactic.ExposeNames` (`Lean/Meta/Tactic/ExposeNames.lean`): `MVarId.exposeNames`, a
//! copy of the goal whose local declarations all have clear, accessible names.
//!
//! Not ported yet (the compiled original runs): `withExposedNames`, generic over its action.

use crate::meta::basic::{LocalDeclExt, MetaOps};
use crate::meta::imports::MetaResult;
use crate::tactic::calls;
use crate::tactic::meta::tactic::util::{check_not_assigned, get_tag, get_type};
use crate::tactic::names;
use lean_obj::{LeanStatic, Nat};
use lean_types::init::prelude::Name;
use lean_types::lean::expr::{FVarId, MVarId};
use lean_types::lean::local_context::{LocalContext, LocalDeclView};
use lean_types::lean::metavar_context::MetavarKind;
use lean_types::monad::MetaM;
use lean_types::prelude::*;

static NAME_EXPOSE_NAMES: LeanStatic<Name> = LeanStatic::new();
static NAME_X: LeanStatic<Name> = LeanStatic::new();
static NAME_A: LeanStatic<Name> = LeanStatic::new();
static NAME_H: LeanStatic<Name> = LeanStatic::new();

/// The module's closed terms, built once at initialization.
pub fn init() {
    NAME_EXPOSE_NAMES.set(names::simple("expose_names"));
    NAME_X.set(names::simple("x"));
    NAME_A.set(names::simple("a"));
    NAME_H.set(names::simple("h"));
}

/// A small map keyed by `Name` (`==`), in insertion order; local contexts are small.
struct NameMap<V> {
    entries: Vec<(Name, V)>,
}

impl<V: Clone> NameMap<V> {
    fn new() -> Self {
        NameMap {
            entries: Vec::new(),
        }
    }
    fn get(&self, k: &Name) -> Option<V> {
        self.entries
            .iter()
            .find(|(n, _)| calls::name_beq(n, k))
            .map(|(_, v)| v.clone())
    }
    fn contains(&self, k: &Name) -> bool {
        self.entries.iter().any(|(n, _)| calls::name_beq(n, k))
    }
    fn insert(&mut self, k: Name, v: V) {
        match self
            .entries
            .iter_mut()
            .find(|(n, _)| calls::name_beq(n, &k))
        {
            Some(e) => e.1 = v,
            None => self.entries.push((k, v)),
        }
    }
}

fn decl_parts(lctx: &LocalContext, f: &FVarId) -> (Name, usize, lean_types::lean::expr::Expr) {
    let d = crate::data::vocab::local_context::find_q(lctx.clone(), f.clone())
        .get()
        .cloned()
        .expect("a declared local");
    match d.view() {
        LocalDeclView::Cdecl {
            user_name,
            index,
            r#type,
            ..
        }
        | LocalDeclView::Ldecl {
            user_name,
            index,
            r#type,
            ..
        } => (
            user_name.clone(),
            index.to_small().unwrap_or(usize::MAX),
            r#type.clone(),
        ),
        _ => unreachable!(),
    }
}

/// `getLCtxWithExposedNames`: the local context with the inaccessible and shadowed names renamed.
fn get_lctx_with_exposed_names(m: &mut MetaM<'_>) -> MetaResult<LocalContext> {
    let mut map: NameMap<FVarId> = NameMap::new();
    let mut to_rename: Vec<FVarId> = Vec::new();
    let mut lctx = m.lctx().clone();
    for d in calls::lctx_decls(&lctx) {
        let (user_name, _, _) = decl_parts(&lctx, d.fvar_id());
        if calls::has_macro_scopes(&user_name) {
            to_rename.push(d.fvar_id().clone());
        } else {
            if let Some(f) = map.get(&user_name) {
                to_rename.push(f);
            }
            map.insert(user_name, d.fvar_id().clone());
        }
    }
    if to_rename.is_empty() {
        return Ok(lctx);
    }
    let mut next: NameMap<usize> = NameMap::new();
    to_rename.sort_by_key(|f| decl_parts(&lctx, f).1);
    for f in &to_rename {
        let (user_name, _, ty) = decl_parts(&lctx, f);
        let mut base = user_name;
        if calls::has_macro_scopes(&base) {
            base = calls::erase_macro_scopes(&base);
            if (calls::name_beq(&base, NAME_X.get()) || calls::name_beq(&base, NAME_A.get()))
                && calls::is_prop(m, ty)?
            {
                base = NAME_H.get().clone();
            }
        }
        let mut name = base.clone();
        let mut i = next.get(&base).unwrap_or(0);
        while map.contains(&name) {
            i += 1;
            name = slean_init::core_data::init::meta::defs::name_append_index_after(
                base.clone(),
                Nat::small(i),
            );
        }
        next.insert(base, i);
        map.insert(name.clone(), f.clone());
        lctx = calls::lctx_set_user_name(lctx, f, name);
    }
    Ok(lctx)
}

/// `mvarId.exposeNames`.
pub fn expose_names(m: &mut MetaM<'_>, mvar_id: &MVarId) -> MetaResult<MVarId> {
    m.with_mvar_context(mvar_id, |m| {
        check_not_assigned(m, mvar_id, NAME_EXPOSE_NAMES.get())?;
        let lctx = get_lctx_with_exposed_names(m)?;
        let insts = m.local_instances().clone();
        let ty = get_type(m, mvar_id)?;
        let tag = get_tag(m, mvar_id)?;
        let new =
            calls::mk_fresh_expr_mvar_at(m, lctx, insts, ty, MetavarKind::SyntheticOpaque, tag)?;
        calls::assign(m, mvar_id, new.clone());
        match new.view() {
            lean_types::lean::expr::ExprView::Mvar { mvar_id } => Ok(mvar_id.clone()),
            _ => unreachable!("a metavariable"),
        }
    })
}

/// Entries for the generated exports (`ports.txt`): Lean's ABI shapes over the functions above.
/// `withExposedNames k`: `k` at a new metavariable depth, in the local context with every name
/// exposed.
pub fn with_exposed_names<R>(
    m: &mut MetaM<'_>,
    k: impl FnOnce(&mut MetaM<'_>) -> MetaResult<R>,
) -> MetaResult<R> {
    let lctx = get_lctx_with_exposed_names(m)?;
    m.with_new_mctx_depth(false, |m| m.with_lctx(lctx, k))
}

pub mod exports {
    use super::*;

    /// `getLCtxWithExposedNames` (private).
    #[lean_obj::lean_export(
        "_private.Lean.Meta.Tactic.ExposeNames.0.Lean.Meta.getLCtxWithExposedNames",
        boxed
    )]
    pub fn get_lctx_with_exposed_names(m: &mut MetaM<'_>) -> MetaResult<LocalContext> {
        crate::tactic::init_ports();
        super::get_lctx_with_exposed_names(m)
    }

    #[lean_obj::lean_export("Lean.Meta.withExposedNames", erased = [0], boxed, red_arg(x1, x2 borrowed, x3 borrowed, x4 borrowed, x5 borrowed, void), red_arg_boxed)]
    pub fn with_exposed_names(m: &mut MetaM<'_>, k: lean_obj::Obj) -> MetaResult<lean_obj::Obj> {
        use lean_obj::Value;
        crate::tactic::init_ports();
        let k = lean_obj::closure::Closure::from_obj(k);
        super::with_exposed_names(m, |m| {
            k.into_call(m, vec![])
                .map_err(lean_types::lean::exception::Exception::from_obj)
        })
    }

    #[lean_obj::lean_export("Lean.MVarId.exposeNames", boxed)]
    pub fn expose_names(m: &mut MetaM<'_>, mvar_id: MVarId) -> MetaResult<MVarId> {
        crate::tactic::init_ports();
        super::expose_names(m, &mvar_id)
    }
}
