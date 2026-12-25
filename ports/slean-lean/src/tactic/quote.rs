//! The syntax a quotation denotes (Lean's `Lean.Elab.Quotation` expansion), for ports of
//! quotation-building code.
//!
//! A quotation `` `(f $x) `` evaluates to nodes and atoms carrying `SourceInfo.fromRef ref`
//! (`MonadRef.mkInfoFromRefPos`), identifiers written in the quotation get the current macro scope
//! (`addMacroScope quotContext n currMacroScope`) and the global names they resolved to where the
//! quotation was written, and antiquotations are spliced unchanged. Ports build the same tree with
//! [`Q`]; the expansion of each quotation can be printed from the reference toolchain or read in
//! the module's generated C.

use lean_obj::{LArray, LString, LeanStatic, Nat, Value};
use lean_types::List;
use lean_types::init::prelude::{
    Name, PosRaw, Preresolved, PreresolvedApi, SourceInfo, SubstringRaw, SubstringRawApi, Syntax,
    SyntaxApi,
};
use lean_types::lean::core_m::{Context as CoreContext, ContextApi};
use lean_types::prelude::*;

/// The context of one quotation's evaluation.
pub struct Q {
    pub info: SourceInfo,
    quot_context: Name,
    scope: Nat,
}

/// `$xs,*` in a quotation (`Syntax.SepArray.ofElems`): `xs` with `sep` between each two. These separators stand in no source, so they have no position,
/// where one that's written in the quotation has the quotation's.
pub fn separated(xs: Vec<Syntax>, sep: &str) -> Vec<Syntax> {
    let mut out = Vec::with_capacity(xs.len() * 2);
    for x in xs {
        if !out.is_empty() {
            out.push(Syntax::atom(SourceInfo::none(), LString::new(sep)));
        }
        out.push(x);
    }
    out
}

impl Q {
    /// The quotation's source info and macro scope, read from the core context.
    pub fn new(core: &CoreContext) -> Q {
        let cold = core.to_cold();
        Q {
            info: slean_init::core_data::init::prelude::source_info_from_ref(core.r#ref(), false),
            quot_context: cold.quot_context().clone(),
            scope: cold.curr_macro_scope().clone(),
        }
    }

    /// `Syntax.node info kind args`.
    pub fn node(&self, kind: &LeanStatic<Name>, args: Vec<Syntax>) -> Syntax {
        self.node_of(kind.get(), args)
    }

    /// `Syntax.node info kind args`, for a kind not in a static.
    pub fn node_of(&self, kind: &Name, args: Vec<Syntax>) -> Syntax {
        Syntax::node(self.info.clone(), kind.clone(), LArray::from_vec(args))
    }

    /// A `null` node.
    pub fn null(&self, args: Vec<Syntax>) -> Syntax {
        self.node_of(crate::tactic::syntax::null_kind(), args)
    }

    /// `Syntax.atom info s`.
    pub fn atom(&self, s: &str) -> Syntax {
        Syntax::atom(self.info.clone(), LString::new(s))
    }

    /// `x; y; …`: `xs` with the separator that stands between each two in the quotation (for the spliced ones, see [`separated`]).
    pub fn written_between(&self, xs: Vec<Syntax>, sep: &str) -> Vec<Syntax> {
        let mut out = Vec::with_capacity(xs.len() * 2);
        for x in xs {
            if !out.is_empty() {
                out.push(self.atom(sep));
            }
            out.push(x);
        }
        out
    }

    /// A token antiquotation `"tok"%$r`: the atom `tok` with `SourceInfo.fromRef r (canonical :=
    /// true)` (Lean.Elab.Quotation), not `r` itself.
    pub fn token(&self, s: &str, r: &Syntax) -> Syntax {
        Syntax::atom(
            slean_init::core_data::init::prelude::source_info_from_ref(r, true),
            LString::new(s),
        )
    }

    /// An identifier written in the quotation: `raw` is its text, `name` the name it denotes
    /// (scoped here) and `pre` the declarations and namespaces it resolved to.
    pub fn ident(&self, raw: &str, name: &Name, pre: Vec<Preresolved>) -> Syntax {
        let scoped = slean_init::core_data::init::prelude::add_macro_scope(
            self.quot_context.clone(),
            name.clone(),
            self.scope.clone(),
        );
        Syntax::ident(
            self.info.clone(),
            raw_substring(raw),
            scoped,
            List::from_vec(pre),
        )
    }

    /// A `hygieneInfo` node (the hygiene of `(`, `fun`, `⟨…⟩` and others): an empty
    /// identifier carrying the namespaces open where the quotation was written.
    pub fn hygiene_info(&self, kind: &LeanStatic<Name>, namespaces: &[Name]) -> Syntax {
        let pre = namespaces
            .iter()
            .map(|n| Preresolved::namespace(n.clone()))
            .collect();
        let id = self.ident("", &crate::tactic::names::anonymous(), pre);
        self.node(kind, vec![id])
    }
}

/// `s.toRawSubstring`.
pub fn raw_substring(s: &str) -> SubstringRaw {
    // `String.Pos.Raw` is its byte index.
    let pos = |n: usize| PosRaw::from_obj(Nat::small(n).into_obj());
    SubstringRaw::mk(LString::new(s), pos(0), pos(s.len()))
}

/// `Preresolved.decl n []`.
pub fn decl(n: &Name) -> Preresolved {
    Preresolved::decl(n.clone(), List::nil())
}

/// `mkIdent n`: an identifier without source info or preresolution.
pub fn mk_ident(n: &Name) -> Syntax {
    Syntax::from_obj(slean_init::core_data::init::meta::defs::mk_ident(n.clone()).into_obj())
}

/// `mkCIdent n`: a reference to the global `n` that local names cannot capture.
pub fn mk_c_ident(n: &Name) -> Syntax {
    Syntax::from_obj(slean_init::core_data::init::meta::defs::mk_c_ident(n.clone()).into_obj())
}

/// `withFreshMacroScope x` in `MetaM` (`Core.withFreshMacroScope`): `x` under a fresh macro scope
/// taken from the core state's counter.
pub fn with_fresh_macro_scope<R>(
    m: &mut lean_types::monad::MetaM<'_>,
    f: impl FnOnce(&mut lean_types::monad::MetaM<'_>) -> R,
) -> R {
    use lean_types::lean::core_m::{ColdApi as _, StateApi as _};
    let st = m.inner().with_state(|s| s.clone());
    let fresh = st.next_macro_scope().clone();
    m.inner_mut()
        .state()
        .set(st.with_next_macro_scope(fresh.add(&Nat::small(1))));
    let core_ctx = m.inner().ctx().clone();
    let cold = core_ctx.to_cold().clone().with_curr_macro_scope(fresh);
    let core_ctx = core_ctx.with_to_cold(cold);
    m.with_inner(|core| core.rebind(&core_ctx), |m| f(m))
}

impl Q {
    /// The quotation's source info and macro scope in `CommandElabM`: the command context's
    /// reference and macro scope, and its quotation context (the main module when unset).
    pub fn from_command(c: &lean_types::monad::CommandM<'_>) -> Q {
        use lean_types::lean::elab::command::{ContextApi as _, StateApi as _};
        let ctx = c.ctx();
        let quot_context = match ctx.quot_context_q().get() {
            Some(n) => n.clone(),
            None => crate::env::environment::main_module(&c.with_state(|s| s.env().clone())),
        };
        Q {
            info: slean_init::core_data::init::prelude::source_info_from_ref(ctx.r#ref(), false),
            quot_context,
            scope: ctx.curr_macro_scope().clone(),
        }
    }
}

impl Q {}
