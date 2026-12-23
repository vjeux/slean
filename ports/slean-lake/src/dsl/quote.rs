//! Syntax built the way Lean's syntax quotations build it (`Lean.Elab.Term.Quotation`): every
//! node and atom carries the info of the quotation's reference (`SourceInfo.fromRef ref`), an
//! identifier gets the current macro scope (`addMacroScope mainModule n scope`) and the
//! preresolved names the quotation recorded where it was elaborated, and `Unhygienic.run`
//! quotes with no reference, main module `UnhygienicMain` and the first frontend macro scope.
//! The kinds, atoms and preresolved lists of each port are read from its compiled closed
//! constants (`cargo xtask abi-gen --ir-resolve <module> <pattern>`).

#![forbid(unsafe_code)]

use lean_obj::{LArray, LString, Nat};
use lean_types::init::prelude::{
    Name, NameApi, Preresolved, PreresolvedApi, SourceInfo, SubstringRaw, SubstringRawApi, Syntax,
    SyntaxApi,
};
use lean_types::{List, ListApi};
use slean_base::names::NameLit;

/// `String.toRawSubstring' s`: the whole string.
pub fn raw_substring(s: &str) -> SubstringRaw {
    use lean_types::init::prelude::{PosRaw, PosRawApi};
    let s = LString::new(s);
    let end = PosRaw::mk(Nat::from_u64(s.as_str().len() as u64));
    SubstringRaw::mk(s, PosRaw::mk(Nat::from_u64(0)), end)
}

/// `Syntax.Preresolved.namespace ns` for each namespace, in order.
pub fn namespaces(ns: &[NameLit]) -> List<Preresolved> {
    List::from_vec(
        ns.iter()
            .map(|n| Preresolved::namespace(slean_lean::data::names::of(*n)))
            .collect(),
    )
}

/// `[Syntax.Preresolved.decl n []]`: a quotation's global constant.
pub fn decl(n: NameLit) -> List<Preresolved> {
    List::from_vec(vec![Preresolved::decl(
        slean_lean::data::names::of(n),
        List::nil(),
    )])
}

/// A quotation's context.
#[derive(Clone)]
pub struct Quot {
    pub info: SourceInfo,
    pub main_module: Name,
    pub scope: Nat,
}

impl Quot {
    /// A quotation under the reference `r` (`MonadRef.mkInfoFromRefPos`), in `main_module` with
    /// the macro scope `scope`.
    pub fn new(r: &Syntax, main_module: Name, scope: Nat) -> Quot {
        Quot {
            info: slean_init::core_data::init::prelude::source_info_from_ref(r, false),
            main_module,
            scope,
        }
    }

    /// `Unhygienic.run`'s context: no reference, `UnhygienicMain`, `firstFrontendMacroScope`.
    pub fn unhygienic() -> Quot {
        Quot::new(
            &Syntax::missing(),
            lean_name!("UnhygienicMain"),
            Nat::from_u64(1),
        )
    }

    /// An atom.
    pub fn atom(&self, s: &str) -> Syntax {
        Syntax::atom(self.info.clone(), LString::new(s))
    }

    /// A node of `kind`.
    pub fn node(&self, kind: &Name, args: Vec<Syntax>) -> Syntax {
        Syntax::node(self.info.clone(), kind.clone(), LArray::from_vec(args))
    }

    /// A null node (`` `null ``): an optional or a repetition.
    pub fn null(&self, args: Vec<Syntax>) -> Syntax {
        self.node(&lean_name!("null"), args)
    }

    /// The identifier `raw` of the quotation, denoting `val` under the macro scope, with the
    /// names the quotation preresolved.
    pub fn ident(&self, raw: &str, val: &Name, pre: List<Preresolved>) -> Syntax {
        let v = slean_init::core_data::init::prelude::add_macro_scope(
            self.main_module.clone(),
            val.clone(),
            self.scope.clone(),
        );
        Syntax::ident(self.info.clone(), raw_substring(raw), v, pre)
    }

    /// `hygieneInfo`: the anonymous identifier carrying the macro scope, with the namespaces
    /// open where the quotation was elaborated.
    pub fn hygiene_info(&self, open: &[NameLit]) -> Syntax {
        let id = self.ident("", &Name::anonymous(), namespaces(open));
        self.node(&lean_name!("hygieneInfo"), vec![id])
    }
}

/// `Syntax.mkSep as sep`: `as` with `sep` between consecutive elements, as a null node with no
/// info.
pub fn mk_sep(xs: &[Syntax], sep: Syntax) -> Syntax {
    let mut v = Vec::with_capacity(xs.len() * 2);
    for (i, x) in xs.iter().enumerate() {
        if i > 0 {
            v.push(sep.clone());
        }
        v.push(x.clone());
    }
    Syntax::node(none_info(), lean_name!("null"), LArray::from_vec(v))
}

/// `Syntax.SepArray.ofElems sep elems`: the elements separated by `mkAtom sep` (no info), or by
/// empty null nodes for an empty `sep`.
pub fn sep_array(sep: &str, xs: &[Syntax]) -> Vec<Syntax> {
    // `SepArray.ofElems`: an empty separator is an empty null node (a newline in `sepByIndent`).
    let atom = if sep.is_empty() {
        mk_null_node(vec![])
    } else {
        Syntax::atom(none_info(), LString::new(sep))
    };
    let mut v = Vec::with_capacity(xs.len() * 2);
    for (i, x) in xs.iter().enumerate() {
        if i > 0 {
            v.push(atom.clone());
        }
        v.push(x.clone());
    }
    v
}

/// `SourceInfo.none`.
pub fn none_info() -> SourceInfo {
    SourceInfo::from_obj(lean_obj::Obj::boxed(2))
}

/// A node with no info (`mkNode`).
pub fn mk_node(kind: &Name, args: Vec<Syntax>) -> Syntax {
    Syntax::node(none_info(), kind.clone(), LArray::from_vec(args))
}

/// A null node with no info (`mkNullNode`).
pub fn mk_null_node(args: Vec<Syntax>) -> Syntax {
    mk_node(&lean_name!("null"), args)
}

/// `mkOptionalNode stx?`: the syntax in a null node, or an empty one.
pub fn mk_optional_node(stx: Option<Syntax>) -> Syntax {
    mk_null_node(stx.into_iter().collect())
}

/// `stx.isOfKind k`.
pub fn is_of_kind(stx: &Syntax, k: &Name) -> bool {
    slean_init::core_data::init::prelude::syntax_is_of_kind(stx.clone(), k)
}

/// `stx[i]` (`Syntax.getArg`, `missing` out of range).
pub fn arg(stx: &Syntax, i: usize) -> Syntax {
    slean_init::core_data::init::prelude::syntax_get_arg(stx, &Nat::from_u64(i as u64))
}

/// `stx.getArgs`.
pub fn args(stx: &Syntax) -> Vec<Syntax> {
    slean_init::core_data::init::prelude::syntax_get_args(stx)
        .iter()
        .cloned()
        .collect()
}

/// `stx.getOptional?`: the child of a null node with one child.
pub fn get_optional(stx: &Syntax) -> Option<Syntax> {
    let a = args(stx);
    if is_of_kind(stx, &lean_name!("null")) && a.len() == 1 {
        a.into_iter().next()
    } else {
        None
    }
}

/// `[.decl d [], .namespace n₁, …]`: an identifier the quotation resolved to the declaration
/// `d` and the namespaces `nss`.
pub fn decl_namespaces(d: NameLit, nss: &[NameLit]) -> List<Preresolved> {
    let mut v = vec![Preresolved::decl(
        slean_lean::data::names::of(d),
        List::nil(),
    )];
    v.extend(
        nss.iter()
            .map(|n| Preresolved::namespace(slean_lean::data::names::of(*n))),
    );
    List::from_vec(v)
}

/// `Syntax.missing`.
pub fn missing() -> Syntax {
    Syntax::missing()
}
