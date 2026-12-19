//! Syntax quotations built by hand (the code Lean's quotation elaborator generates): the
//! `SourceInfo.fromRef` of the current reference on every node and atom, identifiers with
//! `MonadQuotation.addMacroScope` (the core context's `quotContext` and current macro scope) and
//! the preresolved names the compiled quotation carries.
//!
//! Safe code over lean-types handles.

use lean_obj::{LString, Nat};
use lean_types::List;
use lean_types::init::prelude::{
    Name, PosRaw, PosRawApi, Preresolved, PreresolvedApi, SourceInfo, SubstringRaw,
    SubstringRawApi, Syntax, SyntaxApi,
};
use lean_types::lean::core_m::{ColdApi, ContextApi};
use lean_types::prelude::*;

/// A quotation's construction context: its source info and hygiene.
pub struct Quote {
    pub info: SourceInfo,
    quot_context: Name,
    scope: Nat,
}

impl Quote {
    /// The context of a quotation run under core context `ctx` (`mkInfoFromRefPos` and
    /// `MonadQuotation`).
    pub fn new(ctx: &lean_types::lean::core_m::Context) -> Quote {
        let cold = ctx.to_cold();
        Quote {
            info: slean_init::core_data::init::prelude::source_info_from_ref(ctx.r#ref(), false),
            quot_context: cold.quot_context().clone(),
            scope: cold.curr_macro_scope().clone(),
        }
    }

    /// `Syntax.atom info val`.
    pub fn atom(&self, val: &str) -> Syntax {
        Syntax::atom(self.info.clone(), LString::new(val))
    }

    /// `Syntax.node info kind args`.
    pub fn node(&self, kind: &Name, args: Vec<Syntax>) -> Syntax {
        Syntax::node(
            self.info.clone(),
            kind.clone(),
            lean_obj::LArray::from_vec(args),
        )
    }

    /// An identifier of the quotation: `raw` as written, `val` with the macro scope added.
    pub fn ident(&self, raw: &str, val: &Name, preresolved: Vec<Preresolved>) -> Syntax {
        let raw_val = SubstringRaw::mk(
            LString::new(raw),
            PosRaw::mk(Nat::small(0)),
            PosRaw::mk(Nat::small(raw.len())),
        );
        let val = slean_init::core_data::init::prelude::add_macro_scope(
            self.quot_context.clone(),
            val.clone(),
            self.scope.clone(),
        );
        Syntax::ident(self.info.clone(), raw_val, val, List::from_vec(preresolved))
    }
}

/// `Syntax.Preresolved.decl n []`.
pub fn decl(n: &Name) -> Preresolved {
    Preresolved::decl(n.clone(), List::nil())
}

/// `Syntax.Preresolved.namespace ns`.
pub fn namespace(ns: &Name) -> Preresolved {
    Preresolved::namespace(ns.clone())
}
