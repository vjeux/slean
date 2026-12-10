//! Ports of `Formatter.interpretParserDescr` and `Parenthesizer.interpretParserDescr`
//! (`src/Lean/Parser.lean`, Copyright Microsoft Corporation, Apache 2.0; exported as
//! `lean_pretty_printer_{formatter,parenthesizer}_interpret_parser_descr`, the implementations of
//! `interpretParserDescr'`) on lean-obj's safe API: the formatter (parenthesizer) of a
//! `ParserDescr`, as closures over the combinators.

use lean_obj::closure::Closure;
use lean_obj::{Obj, Value};
use lean_types::init::prelude::{Name, ParserDescr, ParserDescrView};
use lean_types::lean::exception::Exception;
use lean_types::monad::{CoreM, FormatterFamily, FormatterM, ParenthesizerFamily, ParenthesizerM};
use lean_types::prelude::*;

type Res<T> = Result<T, Exception>;

lean_obj::import! {
    /// `CombinatorAttribute.runDeclFor attr parserDecl` (`evalConst` of the combinator's
    /// formatter or parenthesizer).
    fn run_decl_for(m: &mut CoreM<'_>, attr: Obj, decl: Name) -> Result<Obj, Exception> =
        "l_Lean_ParserCompiler_CombinatorAttribute_runDeclFor"(_, attr, decl, m..2);
}

/// An `IO` result in `CoreM`: an error becomes `Exception.error ref (toString e)`.
fn lift_io<T>(
    m: &mut CoreM<'_>,
    r: Result<T, lean_types::init::system::io_error::Error>,
) -> Res<T> {
    use lean_types::lean::core_m::ContextApi as _;
    r.map_err(|e| {
        let s = lean_calls::init::system::io_error::to_string(e);
        let msg = slean_core::rt::message::of_format(
            lean_types::init::data::format::basic::Format::text(s),
        );
        Exception::error(m.ctx().r#ref().clone(), msg)
    })
}

fn fclo(f: impl Fn(&mut FormatterM<'_>) -> Res<Obj> + 'static) -> Obj {
    Closure::from_monadic_fn::<FormatterFamily>(0, move |m, _| f(m).map_err(Value::into_obj))
        .into_obj()
}

fn pclo(f: impl Fn(&mut ParenthesizerM<'_>) -> Res<Obj> + 'static) -> Obj {
    Closure::from_monadic_fn::<ParenthesizerFamily>(0, move |m, _| f(m).map_err(Value::into_obj))
        .into_obj()
}

/// `Formatter.interpretParserDescr d`.
pub fn formatter_interpret_parser_descr(m: &mut CoreM<'_>, d: &ParserDescr) -> Res<Obj> {
    use lean_calls::lean::parser::extension as ext;
    use lean_calls::lean::parser::extra as ex;
    use lean_calls::lean::pretty_printer::formatter as fm;
    let aliases = || fm::FORMATTER_ALIASES_REF.get().clone();
    Ok(match d.view() {
        ParserDescrView::Const { name } => {
            let r = ext::get_const_alias::<Obj>(&aliases(), name.clone());
            lift_io(m, r)?
        }
        ParserDescrView::Unary { name, p } => {
            let r = ext::get_unary_alias(&aliases(), name.clone());
            let f = lift_io(m, r)?;
            let p = formatter_interpret_parser_descr(m, p)?;
            Closure::from_obj(f).apply(vec![p])
        }
        ParserDescrView::Binary { name, p1, p2 } => {
            let r = ext::get_binary_alias(&aliases(), name.clone());
            let f = lift_io(m, r)?;
            let a = formatter_interpret_parser_descr(m, p1)?;
            let b = formatter_interpret_parser_descr(m, p2)?;
            Closure::from_obj(f).apply(vec![a, b])
        }
        ParserDescrView::Node { kind, p, .. } => {
            let (k, p) = (kind.clone(), formatter_interpret_parser_descr(m, p)?);
            fclo(move |m| fm::node_formatter(m, k.clone(), p.clone()))
        }
        ParserDescrView::NodeWithAntiquot { name, kind, p } => {
            let (n, k) = (name.clone(), kind.clone());
            let p = formatter_interpret_parser_descr(m, p)?;
            let (n2, k2, k3) = (n.clone(), k.clone(), k.clone());
            let anti =
                fclo(move |m| ex::mk_antiquot_formatter(m, n2.clone(), k2.clone(), true, false));
            let node = fclo(move |m| fm::node_formatter(m, k3.clone(), p.clone()));
            fclo(move |m| fm::with_antiquot_formatter(m, anti.clone(), node.clone()))
        }
        ParserDescrView::SepBy {
            p,
            sep,
            psep,
            allow_trailing_sep,
        } => {
            let p = formatter_interpret_parser_descr(m, p)?;
            let psep = formatter_interpret_parser_descr(m, psep)?;
            let (sep, trail) = (sep.clone(), allow_trailing_sep);
            fclo(move |m| ex::sep_by_formatter(m, p.clone(), sep.clone(), psep.clone(), trail))
        }
        ParserDescrView::SepBy1 {
            p,
            sep,
            psep,
            allow_trailing_sep,
        } => {
            let p = formatter_interpret_parser_descr(m, p)?;
            let psep = formatter_interpret_parser_descr(m, psep)?;
            let (sep, trail) = (sep.clone(), allow_trailing_sep);
            fclo(move |m| ex::sep_by1_formatter(m, p.clone(), sep.clone(), psep.clone(), trail))
        }
        ParserDescrView::TrailingNode {
            kind,
            prec,
            lhs_prec,
            p,
        } => {
            let p = formatter_interpret_parser_descr(m, p)?;
            let (k, prec, lhs) = (kind.clone(), prec.clone(), lhs_prec.clone());
            fclo(move |m| fm::trailing_node_formatter(m, k.clone(), &prec, &lhs, p.clone()))
        }
        ParserDescrView::Symbol { val } => {
            let tk = val.clone();
            fclo(move |m| ex::symbol_formatter(m, tk.clone()))
        }
        ParserDescrView::NonReservedSymbol { val, .. } => {
            // `nonReservedSymbol.formatter tk` (its `includeIdent` defaults to false)
            let tk = val.clone();
            fclo(move |m| ex::non_reserved_symbol_formatter(m, tk.clone(), false))
        }
        ParserDescrView::UnicodeSymbol {
            val,
            ascii_val,
            preserve_for_pp,
        } => {
            let (tk, ascii, preserve) = (val.clone(), ascii_val.clone(), preserve_for_pp);
            fclo(move |m| ex::unicode_symbol_formatter(m, tk.clone(), ascii.clone(), preserve))
        }
        ParserDescrView::Parser { decl_name } => {
            let attr = lean_obj::Value::as_obj(fm::COMBINATOR_FORMATTER_ATTRIBUTE.get()).clone();
            run_decl_for(m, attr, decl_name.clone())?
        }
        ParserDescrView::Cat { cat_name, .. } => {
            let c = cat_name.clone();
            fclo(move |m| fm::category_parser_formatter(m, c.clone()))
        }
        ParserDescrView::_Phantom(..) => unreachable!(),
    })
}

/// `Parenthesizer.interpretParserDescr d`.
pub fn parenthesizer_interpret_parser_descr(m: &mut CoreM<'_>, d: &ParserDescr) -> Res<Obj> {
    use lean_calls::lean::parser::extension as ext;
    use lean_calls::lean::parser::extra as ex;
    use lean_calls::lean::pretty_printer::parenthesizer as pz;
    let aliases = || pz::PARENTHESIZER_ALIASES_REF.get().clone();
    Ok(match d.view() {
        ParserDescrView::Const { name } => {
            let r = ext::get_const_alias::<Obj>(&aliases(), name.clone());
            lift_io(m, r)?
        }
        ParserDescrView::Unary { name, p } => {
            let r = ext::get_unary_alias(&aliases(), name.clone());
            let f = lift_io(m, r)?;
            let p = parenthesizer_interpret_parser_descr(m, p)?;
            Closure::from_obj(f).apply(vec![p])
        }
        ParserDescrView::Binary { name, p1, p2 } => {
            let r = ext::get_binary_alias(&aliases(), name.clone());
            let f = lift_io(m, r)?;
            let a = parenthesizer_interpret_parser_descr(m, p1)?;
            let b = parenthesizer_interpret_parser_descr(m, p2)?;
            Closure::from_obj(f).apply(vec![a, b])
        }
        ParserDescrView::Node { kind, prec, p } => {
            // `leadingNode.parenthesizer k prec p`
            let (k, prec) = (kind.clone(), prec.clone());
            let p = parenthesizer_interpret_parser_descr(m, p)?;
            pclo(move |m| pz::leading_node_parenthesizer(m, k.clone(), prec.clone(), p.clone()))
        }
        ParserDescrView::NodeWithAntiquot { name, kind, p } => {
            let (n, k) = (name.clone(), kind.clone());
            let p = parenthesizer_interpret_parser_descr(m, p)?;
            let (n2, k2, k3) = (n.clone(), k.clone(), k.clone());
            let anti = pclo(move |m| {
                ex::mk_antiquot_parenthesizer(m, n2.clone(), k2.clone(), true, false)
            });
            let node = pclo(move |m| pz::node_parenthesizer(m, k3.clone(), p.clone()));
            pclo(move |m| pz::with_antiquot_parenthesizer(m, anti.clone(), node.clone()))
        }
        ParserDescrView::SepBy {
            p,
            sep,
            psep,
            allow_trailing_sep,
        } => {
            let p = parenthesizer_interpret_parser_descr(m, p)?;
            let psep = parenthesizer_interpret_parser_descr(m, psep)?;
            let (sep, trail) = (sep.clone(), allow_trailing_sep);
            pclo(move |m| ex::sep_by_parenthesizer(m, p.clone(), sep.clone(), psep.clone(), trail))
        }
        ParserDescrView::SepBy1 {
            p,
            sep,
            psep,
            allow_trailing_sep,
        } => {
            let p = parenthesizer_interpret_parser_descr(m, p)?;
            let psep = parenthesizer_interpret_parser_descr(m, psep)?;
            let (sep, trail) = (sep.clone(), allow_trailing_sep);
            pclo(move |m| ex::sep_by1_parenthesizer(m, p.clone(), sep.clone(), psep.clone(), trail))
        }
        ParserDescrView::TrailingNode {
            kind,
            prec,
            lhs_prec,
            p,
        } => {
            let p = parenthesizer_interpret_parser_descr(m, p)?;
            let (k, prec, lhs) = (kind.clone(), prec.clone(), lhs_prec.clone());
            pclo(move |m| {
                pz::trailing_node_parenthesizer(m, k.clone(), prec.clone(), lhs.clone(), p.clone())
            })
        }
        ParserDescrView::Symbol { val } => {
            let tk = val.clone();
            pclo(move |m| ex::symbol_parenthesizer(m, tk.clone()))
        }
        ParserDescrView::NonReservedSymbol { val, include_ident } => {
            let (tk, inc) = (val.clone(), include_ident);
            pclo(move |m| ex::non_reserved_symbol_parenthesizer(m, tk.clone(), inc))
        }
        ParserDescrView::UnicodeSymbol {
            val,
            ascii_val,
            preserve_for_pp,
        } => {
            let (tk, ascii, preserve) = (val.clone(), ascii_val.clone(), preserve_for_pp);
            pclo(move |m| ex::unicode_symbol_parenthesizer(m, tk.clone(), ascii.clone(), preserve))
        }
        ParserDescrView::Parser { decl_name } => {
            let attr =
                lean_obj::Value::as_obj(pz::COMBINATOR_PARENTHESIZER_ATTRIBUTE.get()).clone();
            run_decl_for(m, attr, decl_name.clone())?
        }
        ParserDescrView::Cat { cat_name, rbp } => {
            let (c, prec) = (cat_name.clone(), rbp.clone());
            pclo(move |m| pz::category_parser_parenthesizer(m, c.clone(), prec.clone()))
        }
        ParserDescrView::_Phantom(..) => unreachable!(),
    })
}

/// Port entries.
pub mod entries {
    use super::*;

    /// `Lean.PrettyPrinter.Formatter.interpretParserDescr`.
    pub fn formatter_interpret_parser_descr(m: &mut CoreM<'_>, d: ParserDescr) -> Res<Obj> {
        super::formatter_interpret_parser_descr(m, &d)
    }
    /// `Lean.PrettyPrinter.Parenthesizer.interpretParserDescr`.
    pub fn parenthesizer_interpret_parser_descr(m: &mut CoreM<'_>, d: ParserDescr) -> Res<Obj> {
        super::parenthesizer_interpret_parser_descr(m, &d)
    }
}
