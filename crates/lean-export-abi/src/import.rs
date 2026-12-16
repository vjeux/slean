//! `lean_obj::import!`'s grammar, shared by the macro (lean-obj-macros) and xtask's `abi-verify`,
//! which checks each import's ownership annotations against the callee's IR (spec 016 FR70).

use syn::parse::{Parse, ParseStream};
use syn::punctuated::Punctuated;
use syn::{Attribute, Ident, LitInt, LitStr, Signature, Token, Visibility, parenthesized};

/// One argument of the compiled function's C call, in compiled order.
#[derive(Clone)]
pub enum CArg {
    /// A parameter of the Rust signature, by name.
    Own(Ident),
    /// An erased argument: `box(0)`.
    Erased,
    /// A monad handle's trailing arguments: `m..N`, optionally `owned(i, ..)` for the slots the
    /// callee takes owned (the rest are borrowed, `@&`) and `scalar(i, ..)` for the slots it takes
    /// as an unboxed `uint8_t` (a scalar reader's value: `ScalarReaderLayer`). `value`: a
    /// value-state handle (`MacroM`, spec 016 FR33): its context, then its state moved out for
    /// the call, which returns an `EStateM.Result` whose state goes back into the handle.
    Slots {
        handle: Ident,
        count: usize,
        owned: Vec<usize>,
        scalar: Vec<usize>,
        value: bool,
    },
}

impl Parse for CArg {
    fn parse(input: ParseStream) -> syn::Result<Self> {
        if input.peek(Token![_]) {
            input.parse::<Token![_]>()?;
            return Ok(CArg::Erased);
        }
        let name: Ident = input.parse()?;
        if !input.peek(Token![..]) {
            return Ok(CArg::Own(name));
        }
        input.parse::<Token![..]>()?;
        let count: LitInt = input.parse()?;
        let mut owned = Vec::new();
        let mut scalar = Vec::new();
        let mut value = false;
        while input.peek(Ident) {
            let kw: Ident = input.parse()?;
            if kw == "value" {
                value = true;
                continue;
            }
            let list = if kw == "owned" {
                &mut owned
            } else if kw == "scalar" {
                &mut scalar
            } else {
                return Err(syn::Error::new(
                    kw.span(),
                    "expected `owned(...)`, `scalar(...)` or `value`",
                ));
            };
            let inner;
            parenthesized!(inner in input);
            for i in Punctuated::<LitInt, Token![,]>::parse_terminated(&inner)? {
                list.push(i.base10_parse()?);
            }
        }
        Ok(CArg::Slots {
            handle: name,
            count: count.base10_parse()?,
            owned,
            scalar,
            value,
        })
    }
}

/// `pub fn name(params) -> R = "symbol"(c args);`, the C argument list optional (then the
/// parameters in order); or `pub pap fn name(params) -> Closure = "symbol" / arity;`, the closure
/// of a partial application of `symbol` (of `arity` object parameters) over the parameters.
pub struct Import {
    pub attrs: Vec<Attribute>,
    pub vis: Visibility,
    pub sig: Signature,
    pub symbol: LitStr,
    pub call: Option<Vec<CArg>>,
    pub pap: Option<LitInt>,
}

impl Parse for Import {
    fn parse(input: ParseStream) -> syn::Result<Self> {
        let attrs = input.call(Attribute::parse_outer)?;
        let vis = input.parse()?;
        let is_pap = input.peek(Ident) && input.fork().parse::<Ident>()? == "pap";
        if is_pap {
            input.parse::<Ident>()?;
        }
        let sig: Signature = input.parse()?;
        input.parse::<Token![=]>()?;
        let symbol = input.parse()?;
        let pap = if is_pap {
            input.parse::<Token![/]>()?;
            Some(input.parse()?)
        } else {
            None
        };
        let call = if !is_pap && input.peek(syn::token::Paren) {
            let inner;
            parenthesized!(inner in input);
            Some(
                Punctuated::<CArg, Token![,]>::parse_terminated(&inner)?
                    .into_iter()
                    .collect(),
            )
        } else {
            None
        };
        input.parse::<Token![;]>()?;
        Ok(Import {
            attrs,
            vis,
            sig,
            symbol,
            call,
            pap,
        })
    }
}

/// An `import!` invocation's items.
pub struct Imports(pub Vec<Import>);

impl Parse for Imports {
    fn parse(input: ParseStream) -> syn::Result<Self> {
        let mut items = Vec::new();
        while !input.is_empty() {
            items.push(input.parse()?);
        }
        Ok(Imports(items))
    }
}

/// How an import passes one C argument: what its ownership annotation says.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Passed {
    /// An object the callee consumes (`T`, an `owned` slot).
    Owned,
    /// An object borrowed for the call (`&T`, a slot not listed `owned`).
    Borrowed,
    /// An unboxed scalar (`bool`, `char`, `u8` … `f64`, a `scalar` slot); also an enumeration
    /// passed by value, which reads as [`Passed::Owned`] (its type alone does not say).
    Scalar,
    /// `_`: `box(0)`.
    Erased,
}

/// The C arguments an import passes, in compiled order (none for a `pap`).
pub fn passed(item: &Import) -> Result<Vec<Passed>, String> {
    let mut params: Vec<(String, &syn::Type)> = Vec::new();
    for input in &item.sig.inputs {
        let syn::FnArg::Typed(pt) = input else {
            return Err("import! functions take no self".into());
        };
        let syn::Pat::Ident(pi) = &*pt.pat else {
            return Err("a parameter is a plain name".into());
        };
        params.push((pi.ident.to_string(), &pt.ty));
    }
    let of_type = |ty: &syn::Type| -> Passed {
        match ty {
            syn::Type::Reference(_) => Passed::Borrowed,
            syn::Type::Path(p)
                if p.path.get_ident().is_some_and(|i| {
                    matches!(
                        i.to_string().as_str(),
                        "bool"
                            | "char"
                            | "u8"
                            | "u16"
                            | "u32"
                            | "u64"
                            | "usize"
                            | "i8"
                            | "i16"
                            | "i32"
                            | "i64"
                            | "isize"
                            | "f32"
                            | "f64"
                    )
                }) =>
            {
                Passed::Scalar
            }
            _ => Passed::Owned,
        }
    };
    let call: Vec<CArg> = match &item.call {
        Some(c) => c.clone(),
        None => item
            .sig
            .inputs
            .iter()
            .filter_map(|a| match a {
                syn::FnArg::Typed(pt) => match &*pt.pat {
                    syn::Pat::Ident(pi) => Some(CArg::Own(pi.ident.clone())),
                    _ => None,
                },
                _ => None,
            })
            .collect(),
    };
    let mut out = Vec::new();
    for a in &call {
        match a {
            CArg::Own(n) => {
                let ty = params
                    .iter()
                    .find(|(p, _)| p == &n.to_string())
                    .map(|(_, t)| *t)
                    .ok_or_else(|| format!("`{n}`: not a parameter"))?;
                out.push(of_type(ty));
            }
            CArg::Erased => out.push(Passed::Erased),
            CArg::Slots {
                count,
                owned,
                scalar,
                value,
                ..
            } => {
                if *value {
                    // The context (owned when listed), then the state, moved out.
                    out.push(if owned.contains(&0) {
                        Passed::Owned
                    } else {
                        Passed::Borrowed
                    });
                    out.push(Passed::Owned);
                    continue;
                }
                for k in 0..*count {
                    out.push(if scalar.contains(&k) {
                        Passed::Scalar
                    } else if owned.contains(&k) {
                        Passed::Owned
                    } else {
                        Passed::Borrowed
                    });
                }
            }
        }
    }
    Ok(out)
}

#[cfg(test)]
mod tests {
    use super::*;

    /// spec 016 FR70: an import's C arguments, as its annotations pass them: parameters in the
    /// call list's order, `_` erased, a handle's slots borrowed unless listed owned.
    #[test]
    fn an_import_passes_what_its_annotations_say() {
        let i: Import = syn::parse_str(
            "pub fn f(m: &mut MetaM<'_>, a: Expr, b: &Name, c: bool) -> MetaResult<Expr> = \"l_f\"(_, a, b, c, m..4 owned(1));",
        )
        .unwrap();
        assert_eq!(
            passed(&i).unwrap(),
            [
                Passed::Erased,
                Passed::Owned,
                Passed::Borrowed,
                Passed::Scalar,
                Passed::Borrowed,
                Passed::Owned,
                Passed::Borrowed,
                Passed::Borrowed
            ]
        );
    }
}
