//! Derived `RpcEncodable` instances (spec 002 FR17; Lean's `deriving RpcEncodable` handler,
//! Lean/Server/Rpc/Deriving.lean): which types' `inst RpcEncodable` the handler generated (its
//! `enc` and `dec` functions, `<ns>.instRpcEncodable<T>.enc._@…`), which of them lean-derive
//! derives (every field's type has an `RpcEncodable` impl in lean-types' derive_rpc.rs: a JSON
//! leaf through the default instance, `Option`, `Array`, `TaggedText`, `WithRpcRef` of a type an
//! RPC reference carries, a widget's `props`, `SubExpr.Pos`, or a type deriving it itself), and
//! the object types such fields read as (lean-derive's `cast`).

use crate::derive_attrs::Shape;
use crate::types::{Inductive, RustTy, TypeDb};
use rustc_hash::{FxHashMap, FxHashSet};
use slean_term::ExprId;

/// A derived `RpcEncodable` instance's functions: declaration name and IR borrow flags of `enc`
/// (`α → StateM RpcObjectStore Json`) and `dec` (`Json → ExceptT String (ReaderT RpcObjectStore
/// Id) α`).
#[derive(Clone, Debug)]
pub struct RpcFns {
    pub enc: String,
    pub enc_borrow: Vec<bool>,
    pub dec: String,
    pub dec_borrow: Vec<bool>,
}

/// The JSON leaves lean-types' derive_rpc.rs gives the default instance (`ToJson` + `FromJson`).
const JSON_LEAVES: &[&str] = &[
    "lean::data::json::basic::Json",
    "init::prelude::Name",
    "lean::expr::FVarId",
    "lean::expr::MVarId",
    "lean::data::lsp::basic_aux::Range",
];
/// Enumerations with derived JSON there.
const JSON_ENUMS: &[&str] = &[
    "lean::server::go_to::GoToKind",
    "lean::widget::interactive_code::DiffTag",
];
/// The types an RPC reference carries in derived instances (`RpcTypeName`).
const REF_TYPES: &[&str] = &[
    "lean::message::MessageData",
    "lean::elab::info_tree::util::InfoWithCtx",
    "lean::server::info_utils::InfoWithCtx",
    "lean::elab::info_tree::types::ContextInfo",
    "lean::elab::info_tree::types::TermInfo",
    "lean::widget::interactive_diagnostic::LazyTraceChildren",
];

impl TypeDb {
    /// Records type `t`'s derived `RpcEncodable` functions when its module's IR has them.
    pub(crate) fn register_rpc_derived(
        &mut self,
        decls: &FxHashMap<String, (Vec<bool>, String)>,
        t: &str,
    ) {
        let inst = match t.rsplit_once('.') {
            Some((ns, last)) => format!("{ns}.instRpcEncodable{last}"),
            None => format!("instRpcEncodable{t}"),
        };
        let pick = |m: &str| {
            let prefix = format!("{inst}.{m}._@.");
            decls
                .iter()
                .filter(|(n, _)| n.starts_with(&prefix))
                .map(|(n, (b, _))| (n.clone(), b.clone()))
                .min()
        };
        if let (Some((enc, enc_borrow)), Some((dec, dec_borrow))) = (pick("enc"), pick("dec")) {
            self.rpc_fns.insert(
                t.to_string(),
                RpcFns {
                    enc,
                    enc_borrow,
                    dec,
                    dec_borrow,
                },
            );
        }
    }

    /// The types lean-derive derives `RpcEncodable` for (view paths): those whose instance the
    /// handler generated, whose shape lean-derive handles, and whose fields' types all have an
    /// impl (iterated to a fixpoint).
    pub fn rpc_derivable(&self, chosen: &[Inductive]) -> FxHashSet<String> {
        let mut cands: FxHashMap<String, Vec<(RustTy, Option<ExprId>)>> = FxHashMap::default();
        for ind in chosen {
            if !self.rpc_fns.contains_key(&ind.name) {
                continue;
            }
            let Some(path) = self.view_path(&ind.name) else {
                continue;
            };
            let tys = match self.derive_shape(ind) {
                Some(Shape::Enumeration(_)) => Vec::new(),
                Some(Shape::Structure(cv)) => match self.flattened(ind, &cv, &[], 0) {
                    Some(fs) => fs.into_iter().map(|f| (f.ty, f.expr)).collect(),
                    None => continue,
                },
                Some(Shape::Inductive(cs)) => cs
                    .iter()
                    .flat_map(|c| {
                        let exprs = self.ctor_field_types(&c.lean_name, ind.num_params);
                        c.fields
                            .iter()
                            .enumerate()
                            .map(|(i, f)| (f.ty.clone(), exprs.get(i).map(|(_, e)| *e)))
                            .collect::<Vec<_>>()
                    })
                    .collect(),
                None => continue,
            };
            cands.insert(path, tys);
        }
        let mut ok: FxHashSet<String> = cands.keys().cloned().collect();
        loop {
            let bad: Vec<String> = ok
                .iter()
                .filter(|p| !cands[*p].iter().all(|(t, e)| self.rpc_field_ok(t, *e, &ok)))
                .cloned()
                .collect();
            if bad.is_empty() {
                if std::env::var_os("SLEAN_DERIVE_DEBUG").is_some() {
                    for (p, tys) in &cands {
                        if !ok.contains(p) {
                            let t = tys
                                .iter()
                                .find(|(t, e)| !self.rpc_field_ok(t, *e, &ok))
                                .map(|(t, e)| (t, e.map(|e| self.head_args(e).0)));
                            eprintln!("derive RpcEncodable {p}: field type {t:?}");
                        }
                    }
                }
                return ok;
            }
            for b in bad {
                ok.remove(&b);
            }
        }
    }

    /// The object type a field of Rust type `ty` and Lean type `e` reads as for `RpcEncodable`,
    /// when not its own (`SubExpr.Pos`, a `Nat`; a widget's `props`, a closure).
    pub(crate) fn rpc_cast(&self, ty: &RustTy, e: Option<ExprId>) -> Option<String> {
        let (head, args) = e.map_or((None, Vec::new()), |e| self.head_args(e));
        match head.as_deref() {
            Some("Lean.SubExpr.Pos") => Some("crate::derive_rpc::SubExprPos".to_string()),
            Some("StateM" | "StateT")
                if args.first().and_then(|a| self.head_args(*a).0).as_deref()
                    == Some("Lean.Server.RpcObjectStore") =>
            {
                Some("crate::derive_rpc::StateMJson".to_string())
            }
            _ => match ty {
                RustTy::Option(t) if matches!(&**t, RustTy::Enum { path, .. } if path == "lean::widget::interactive_code::DiffTag") => {
                    Some("crate::Option<crate::derive_rpc::DiffTagBoxed>".to_string())
                }
                _ => None,
            },
        }
    }

    fn rpc_field_ok(&self, ty: &RustTy, e: Option<ExprId>, ok: &FxHashSet<String>) -> bool {
        if self.rpc_cast(ty, e).is_some() {
            return true;
        }
        let (_, args) = e.map_or((None, Vec::new()), |e| self.head_args(e));
        let arg = |i: usize| args.get(i).copied();
        let last = args.last().copied();
        match ty {
            RustTy::Param(_) => true,
            RustTy::Bool | RustTy::Nat | RustTy::Str => true,
            RustTy::Scalar(crate::types::Scalar::U64) => true,
            RustTy::Enum { path, .. } => JSON_ENUMS.contains(&path.as_str()) || ok.contains(path),
            RustTy::Array(t) | RustTy::Option(t) => self.rpc_field_ok(t, last, ok),
            RustTy::View {
                path, args: targs, ..
            } => {
                if JSON_LEAVES.contains(&path.as_str()) {
                    return targs.is_empty();
                }
                match path.as_str() {
                    "lean::server::rpc::basic::WithRpcRef" => matches!(
                        targs.first(),
                        Some(RustTy::View { path: p, .. }) if REF_TYPES.contains(&p.as_str())
                    ),
                    // Its hand-written instance (lean-types' derive_rpc.rs), over `SubexprInfo`'s.
                    "lean::server::file_worker::widget_requests::HighlightedSubexprInfo" => {
                        ok.contains("lean::widget::interactive_code::SubexprInfo")
                    }
                    "lean::widget::tagged_text::TaggedText" => targs
                        .first()
                        .is_some_and(|t| self.rpc_field_ok(t, arg(0), ok)),
                    _ => {
                        ok.contains(path)
                            && targs
                                .iter()
                                .enumerate()
                                .all(|(i, t)| self.rpc_field_ok(t, arg(i), ok))
                    }
                }
            }
            _ => false,
        }
    }
}
