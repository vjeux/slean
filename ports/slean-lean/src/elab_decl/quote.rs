//! Syntax built the way Lean's syntax quotations build it (`Lean/Elab/Quotation.lean`,
//! `quoteSyntax` and `mkSyntaxQuotation`; Lean v4.36.0, Copyright (c) Microsoft Corporation and Lean
//! FRO, Apache 2.0): every node and atom gets `info := SourceInfo.fromRef (← getRef)`, an identifier
//! `x` becomes `Syntax.ident info "x".toRawSubstring' (addMacroScope quotCtx `x scp) preresolved`
//! with the current macro scope `scp` and `quotCtx := MonadQuotation.getContext` (the Core
//! context's `quotContext`), and `tk%$t` atoms take `SourceInfo.fromRef t (canonical := true)`.

use lean_obj::{LArray, LString, Nat, Value};
use lean_types::init::prelude::{
    Name, NameApi, PosRaw, Preresolved, PreresolvedApi, SourceInfo, SubstringRaw, SubstringRawApi,
    Syntax, SyntaxApi,
};
use lean_types::lean::core_m::{ColdApi, ContextApi};
use lean_types::{List, ListApi};

static NULL_KIND: lean_obj::LeanLazy<Name> =
    lean_obj::LeanLazy::new(|| crate::elab_decl::dm::name_of(&["null"]));

/// The bindings a quotation takes from its monad: `info`, `scp` and `quotCtx`.
pub struct Q {
    pub info: SourceInfo,
    scp: Nat,
    quot_ctx: Name,
}

impl Q {
    /// The quotation bindings in a Core context.
    pub fn of_core(c: &lean_types::lean::core_m::Context) -> Q {
        let cold = c.to_cold();
        Q {
            info: slean_init::core_data::init::prelude::source_info_from_ref(c.r#ref(), false),
            scp: cold.curr_macro_scope().clone(),
            quot_ctx: cold.quot_context().clone(),
        }
    }

    /// The quotation bindings in a `MacroM` context.
    pub fn of_macro(c: &lean_types::init::prelude::Context) -> Q {
        use lean_types::init::prelude::ContextApi as MacroContextApi;
        Q {
            info: slean_init::core_data::init::prelude::source_info_from_ref(c.r#ref(), false),
            scp: c.curr_macro_scope().clone(),
            quot_ctx: c.quot_context().clone(),
        }
    }

    /// `Syntax.atom info val`.
    pub fn atom(&self, val: &str) -> Syntax {
        Syntax::atom(self.info.clone(), LString::new(val))
    }

    /// `Syntax.node info k args`.
    pub fn node(&self, k: &Name, args: Vec<Syntax>) -> Syntax {
        Syntax::node(self.info.clone(), k.clone(), LArray::from_vec(args))
    }

    /// A `null` node (`many`/`optional`/`sepBy` contents).
    pub fn null(&self, args: Vec<Syntax>) -> Syntax {
        self.node(NULL_KIND.get(), args)
    }

    /// `Syntax.ident info raw (addMacroScope quotCtx val scp) preresolved`.
    pub fn ident(&self, raw: &str, val: Name, preresolved: Vec<Preresolved>) -> Syntax {
        let s = LString::new(raw);
        let stop = PosRaw::from_obj(Nat::small(raw.len()).into_obj());
        let raw_val = SubstringRaw::mk(s, PosRaw::from_obj(Nat::small(0).into_obj()), stop);
        let val = slean_init::core_data::init::prelude::add_macro_scope(
            self.quot_ctx.clone(),
            val,
            self.scp.clone(),
        );
        Syntax::ident(self.info.clone(), raw_val, val, List::from_vec(preresolved))
    }

    /// An identifier naming the global constant `decl` (`Preresolved.decl decl []`).
    pub fn global_ident(&self, raw: &str, decl: Name) -> Syntax {
        let val = name_of_dotted(raw);
        self.ident(raw, val, vec![Preresolved::decl(decl, List::nil())])
    }
}

/// `tk%$t`: the atom `val` carrying `SourceInfo.fromRef t (canonical := true)`.
pub fn tk_atom(t: &Syntax, val: &str) -> Syntax {
    Syntax::atom(
        slean_init::core_data::init::prelude::source_info_from_ref(t, true),
        LString::new(val),
    )
}

/// The name `a.b.c` of a dotted identifier.
pub fn name_of_dotted(s: &str) -> Name {
    let parts: Vec<&str> = s.split('.').collect();
    crate::elab_decl::dm::name_of(&parts)
}

/// `Preresolved.decl n []`.
pub fn pre_decl(n: &str) -> Preresolved {
    Preresolved::decl(name_of_dotted(n), List::nil())
}

/// `Preresolved.namespace ns`.
pub fn pre_ns(ns: &str) -> Preresolved {
    Preresolved::namespace(name_of_dotted(ns))
}

impl Q {
    /// `hygieneInfo` with the anonymous identifier a quotation's `(` carries; `namespaces` is the
    /// quotation site's current namespace then its `open`s, latest first.
    pub fn hygiene_info(&self, namespaces: &[&str]) -> Syntax {
        let id = self.ident(
            "",
            Name::anonymous(),
            namespaces.iter().map(|n| pre_ns(n)).collect(),
        );
        self.node(&name_of_dotted("hygieneInfo"), vec![id])
    }

    /// `($e : $ty)`.
    pub fn type_ascription(&self, e: Syntax, ty: Syntax, namespaces: &[&str]) -> Syntax {
        let lparen = self.node(
            &name_of_dotted("Lean.Parser.Term.hygienicLParen"),
            vec![self.atom("("), self.hygiene_info(namespaces)],
        );
        self.node(
            &name_of_dotted("Lean.Parser.Term.typeAscription"),
            vec![
                lparen,
                e,
                self.atom(":"),
                self.null(vec![ty]),
                self.atom(")"),
            ],
        )
    }
}
