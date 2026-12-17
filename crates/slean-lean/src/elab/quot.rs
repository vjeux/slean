//! Syntax quotations and quotation patterns as Lean's compiled code evaluates them (Lean v4.36.0
//! `src/Lean/Elab/Quotation.lean`, Copyright Microsoft Corporation, Apache 2.0), for ports of
//! macros and elaborators:
//!
//! - a quotation term builds every node, atom and identifier with `SourceInfo.fromRef ref` (the
//!   monad's reference when the quotation runs); identifiers get the current macro scope
//!   (`addMacroScope mainModule n scp`) and the preresolved names the quotation's elaboration
//!   recorded; separators that `mkSepArray` inserts are `mkAtom` atoms (no source information);
//!   quoted numerals (`quote n`) are `Syntax.mkNumLit` literals (no source information);
//! - a quotation pattern checks a node of a non-null kind by its kind only (`isOfKind`), a null
//!   node by its size (`matchesNull`), an identifier with `matchesIdent`, an antiquotation of a
//!   real kind (`$x:ident`) with `isOfKind`, never atoms; alternatives are tried in order.

#![forbid(unsafe_code)]

use lean_obj::{LArray, LString, Nat};
use lean_types::List;
use lean_types::init::prelude::{
    Name, NameApi, Preresolved, PreresolvedApi, SourceInfo, Syntax, SyntaxApi, SyntaxView,
};
use lean_types::prelude::*;

pub use crate::core::rt::names::name;

/// `stx[i]` (`Syntax.getArg`): `missing` out of range or for a non-node.
pub fn arg(stx: &Syntax, i: usize) -> Syntax {
    match stx.view() {
        SyntaxView::Node { args, .. } => {
            args.iter().nth(i).cloned().unwrap_or_else(Syntax::missing)
        }
        _ => Syntax::missing(),
    }
}

/// `stx.getArgs`.
pub fn args(stx: &Syntax) -> Vec<Syntax> {
    match stx.view() {
        SyntaxView::Node { args, .. } => args.iter().cloned().collect(),
        _ => Vec::new(),
    }
}

/// `stx.getNumArgs`.
pub fn num_args(stx: &Syntax) -> usize {
    match stx.view() {
        SyntaxView::Node { args, .. } => args.len(),
        _ => 0,
    }
}

/// `Syntax.isOfKind stx k`.
pub fn is_of_kind(stx: &Syntax, k: &Name) -> bool {
    slean_init::core_data::init::prelude::syntax_is_of_kind(stx.clone(), k)
}

/// `Syntax.matchesNull stx n`: a null node of `n` arguments.
pub fn matches_null(stx: &Syntax, n: usize) -> bool {
    is_of_kind(stx, &null_kind()) && num_args(stx) == n
}

/// `Syntax.isNone stx`: an empty null node, or `missing`.
pub fn is_none(stx: &Syntax) -> bool {
    match stx.view() {
        SyntaxView::Node { kind, args, .. } => kind_is_null(kind) && args.len() == 0,
        SyntaxView::Missing => true,
        _ => false,
    }
}

fn kind_is_null(k: &Name) -> bool {
    *k == null_kind()
}

/// `nullKind` (`` `null ``).
pub fn null_kind() -> Name {
    name(&["null"])
}

/// `Syntax.matchesIdent stx id`.
pub fn matches_ident(stx: &Syntax, id: &Name) -> bool {
    slean_init::core_data::init::prelude::syntax_matches_ident(stx, id)
}

/// `Syntax.getId stx`.
pub fn get_id(stx: &Syntax) -> Name {
    slean_init::core_data::init::prelude::syntax_get_id(stx)
}

/// `Syntax.getOptional? stx`: the argument of a one-argument null node.
pub fn get_optional(stx: &Syntax) -> Option<Syntax> {
    match stx.view() {
        SyntaxView::Node { kind, args, .. } if kind_is_null(kind) && args.len() == 1 => {
            args.iter().next().cloned()
        }
        _ => None,
    }
}

/// `stx.setArg i v`.
pub fn set_arg(stx: Syntax, i: usize, v: Syntax) -> Syntax {
    match stx.view() {
        SyntaxView::Node { info, kind, args } => {
            if i >= args.len() {
                return stx.clone();
            }
            let mut a: Vec<Syntax> = args.iter().cloned().collect();
            a[i] = v;
            Syntax::node(info.clone(), kind.clone(), LArray::from_vec(a))
        }
        _ => stx,
    }
}

/// The context of a quotation: its source information and hygiene.
#[derive(Clone)]
pub struct Quot {
    pub info: SourceInfo,
    pub main_module: Name,
    pub scp: Nat,
}

impl Quot {
    /// A quotation run with reference `ref`, main module and current macro scope.
    pub fn new(r#ref: &Syntax, main_module: Name, scp: Nat) -> Self {
        Quot {
            info: slean_init::core_data::init::prelude::source_info_from_ref(r#ref, false),
            main_module,
            scp,
        }
    }

    /// A quoted atom.
    pub fn atom(&self, val: &str) -> Syntax {
        Syntax::atom(self.info.clone(), LString::new(val))
    }

    /// A quoted node.
    pub fn node(&self, kind: Name, args: Vec<Syntax>) -> Syntax {
        Syntax::node(self.info.clone(), kind, LArray::from_vec(args))
    }

    /// A quoted null node.
    pub fn null(&self, args: Vec<Syntax>) -> Syntax {
        self.node(null_kind(), args)
    }

    /// A quoted identifier `raw` (its name `val`) with the preresolved names its quotation
    /// recorded.
    pub fn ident_pre(&self, raw: &str, val: Name, preresolved: Vec<Preresolved>) -> Syntax {
        Syntax::ident(
            self.info.clone(),
            slean_init::core_data::init::prelude::string_to_raw_substring_prime(LString::new(raw)),
            slean_init::core_data::init::prelude::add_macro_scope(
                self.main_module.clone(),
                val,
                self.scp.clone(),
            ),
            List::from_vec(preresolved),
        )
    }

    /// A quoted identifier naming no global (a local, hygienic name), e.g. `lhs`.
    pub fn ident(&self, raw: &str) -> Syntax {
        let val = slean_init::core_data::init::meta::defs::string_to_name(LString::new(raw));
        self.ident_pre(raw, val, Vec::new())
    }

    /// A quoted identifier naming the global declaration `n` (`.decl n []` preresolved), written
    /// `raw` in the quotation.
    pub fn global(&self, raw: &str, n: Name) -> Syntax {
        let val = slean_init::core_data::init::meta::defs::string_to_name(LString::new(raw));
        self.ident_pre(raw, val, vec![Preresolved::decl(n, List::nil())])
    }
}

/// `quote n` for a numeral: `Syntax.mkNumLit (toString n)` (no source information).
pub fn quote_nat(n: &Nat) -> Syntax {
    slean_init::core_data::init::meta::defs::syntax_mk_num_lit(
        LString::new(&n.to_string()),
        SourceInfo::none(),
    )
    .into_syntax_raw()
}

trait IntoSyntaxRaw {
    fn into_syntax_raw(self) -> Syntax;
}
impl IntoSyntaxRaw for lean_types::init::prelude::TSyntax {
    fn into_syntax_raw(self) -> Syntax {
        Syntax::from_obj(self.into_obj())
    }
}

/// `quote n` for a name: the escaped name literal `` `a.b `` when the name allows it, else its
/// `Name.mkStr …` term (`quoteNameMk`); no source information.
pub fn quote_name(n: &Name) -> Syntax {
    match slean_init::core_data::init::meta::defs::get_escaped_name_parts_q(List::nil(), n.clone())
        .get()
    {
        Some(parts) => {
            let ss: Vec<String> = parts.iter().map(|s| s.as_str().to_string()).collect();
            let lit = slean_init::core_data::init::meta::defs::syntax_mk_name_lit(
                LString::new(&format!("`{}", ss.join("."))),
                SourceInfo::none(),
            );
            let node = slean_init::core_data::init::prelude::mk_node(
                name(&["Lean", "Parser", "Term", "quotedName"]),
                LArray::from_vec(vec![Syntax::from_obj(lit.into_obj())]),
            );
            Syntax::from_obj(node.into_obj())
        }
        None => Syntax::from_obj(
            slean_init::core_data::init::meta::defs::quote_name_mk(n.clone()).into_obj(),
        ),
    }
}

impl Quot {
    /// A quoted `hygieneInfo` identifier (of a parenthesis or binder): empty, anonymous, with
    /// the namespaces open at the quotation as its preresolved names.
    pub fn hygiene_ident(&self, open_namespaces: &[&[&str]]) -> Syntax {
        Syntax::ident(
            self.info.clone(),
            slean_init::core_data::init::prelude::string_to_raw_substring_prime(LString::new("")),
            slean_init::core_data::init::prelude::add_macro_scope(
                self.main_module.clone(),
                Name::anonymous(),
                self.scp.clone(),
            ),
            List::from_vec(
                open_namespaces
                    .iter()
                    .map(|n| Preresolved::namespace(name(n)))
                    .collect(),
            ),
        )
    }

    /// `(t)` quoted: `paren` with its hygienic `(`.
    pub fn paren(&self, open_namespaces: &[&[&str]], t: Syntax) -> Syntax {
        let term = |k: &str| name(&["Lean", "Parser", "Term", k]);
        let lp = self.node(
            term("hygienicLParen"),
            vec![
                self.atom("("),
                self.node(
                    name(&["hygieneInfo"]),
                    vec![self.hygiene_ident(open_namespaces)],
                ),
            ],
        );
        self.node(term("paren"), vec![lp, t, self.atom(")")])
    }
}
