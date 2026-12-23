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

/// `CombinatorAttribute.runDeclFor attr parserDecl` (`evalConst` of the combinator's formatter or
/// parenthesizer): runtime's port in `parser_compiler`.
fn run_decl_for(m: &mut CoreM<'_>, attr: Obj, decl: Name) -> Result<Obj, Exception> {
    crate::pp::parser_compiler::run_decl_for(
        m,
        lean_types::lean::parser_compiler::attribute::CombinatorAttribute::from_obj(attr),
        decl,
    )
}

/// An `IO` result in `CoreM`: an error becomes `Exception.error ref (toString e)`.
fn lift_io<T>(
    m: &mut CoreM<'_>,
    r: Result<T, lean_types::init::system::io_error::Error>,
) -> Res<T> {
    use lean_types::lean::core_m::ContextApi as _;
    r.map_err(|e| {
        let s = slean_init::system::init::system::io_error::to_string(e);
        let msg = crate::core::rt::message::of_format(
            lean_types::init::data::format::basic::Format::text(s),
        );
        Exception::error(m.ctx().r#ref().clone(), msg)
    })
}

// Closures here are stored (the attributes cache the interpreted formatters), so every Lean value
// they use is a capture: the Lean closure's own fixed arguments (`from_monadic_fn_with`), which
// `mark_mt`/`mark_persistent` reach (spec 003 FR13).

fn fclo(
    caps: Vec<Obj>,
    f: impl Fn(&mut FormatterM<'_>, &[Obj]) -> Res<Obj> + Send + Sync + 'static,
) -> Obj {
    Closure::from_monadic_fn_with::<FormatterFamily>(caps, 0, move |m, c, _| {
        f(m, c).map_err(Value::into_obj)
    })
    .into_obj()
}

fn pclo(
    caps: Vec<Obj>,
    f: impl Fn(&mut ParenthesizerM<'_>, &[Obj]) -> Res<Obj> + Send + Sync + 'static,
) -> Obj {
    Closure::from_monadic_fn_with::<ParenthesizerFamily>(caps, 0, move |m, c, _| {
        f(m, c).map_err(Value::into_obj)
    })
    .into_obj()
}

fn nm(o: &Obj) -> Name {
    Name::from_obj(o.clone())
}

fn st(o: &Obj) -> lean_obj::LString {
    lean_obj::LString::from_obj(o.clone())
}

fn nat(o: &Obj) -> lean_obj::Nat {
    lean_obj::Nat::from_obj(o.clone())
}

/// `Formatter.interpretParserDescr d`.
pub fn formatter_interpret_parser_descr(m: &mut CoreM<'_>, d: &ParserDescr) -> Res<Obj> {
    use crate::grammar::gen_pp::extra as ex;
    let aliases = || {
        crate::lean_globals::lean::pretty_printer::formatter::FORMATTER_ALIASES_REF
            .get()
            .clone()
    };
    Ok(match d.view() {
        ParserDescrView::Const { name } => {
            let r = crate::parser::safe::extension::alias_entries::get_const_alias(
                &aliases(),
                name.clone(),
            );
            lift_io(m, r)?
        }
        ParserDescrView::Unary { name, p } => {
            let r = crate::parser::safe::extension::alias_entries::get_unary_alias(
                &aliases(),
                name.clone(),
            );
            let f = lift_io(m, r)?;
            let p = formatter_interpret_parser_descr(m, p)?;
            Closure::from_obj(f).into_apply(vec![p])
        }
        ParserDescrView::Binary { name, p1, p2 } => {
            let r = crate::parser::safe::extension::alias_entries::get_binary_alias(
                &aliases(),
                name.clone(),
            );
            let f = lift_io(m, r)?;
            let a = formatter_interpret_parser_descr(m, p1)?;
            let b = formatter_interpret_parser_descr(m, p2)?;
            Closure::from_obj(f).into_apply(vec![a, b])
        }
        ParserDescrView::Node { kind, p, .. } => {
            let p = formatter_interpret_parser_descr(m, p)?;
            fclo(vec![kind.clone().into_obj(), p], |m, c| {
                crate::pp::entries::node_formatter(m, nm(&c[0]), c[1].clone())
            })
        }
        ParserDescrView::NodeWithAntiquot { name, kind, p } => {
            let p = formatter_interpret_parser_descr(m, p)?;
            let (n, k) = (name.clone().into_obj(), kind.clone().into_obj());
            let anti = fclo(vec![n, k.clone()], |m, c| {
                ex::mk_antiquot_formatter(m, st(&c[0]), nm(&c[1]), true, false)
                    .map(|()| Obj::boxed(0))
            });
            let node = fclo(vec![k, p], |m, c| {
                crate::pp::entries::node_formatter(m, nm(&c[0]), c[1].clone())
            });
            fclo(vec![anti, node], |m, c| {
                crate::pp::entries::with_antiquot_formatter(m, c[0].clone(), c[1].clone())
            })
        }
        ParserDescrView::SepBy {
            p,
            sep,
            psep,
            allow_trailing_sep,
        } => {
            let p = formatter_interpret_parser_descr(m, p)?;
            let psep = formatter_interpret_parser_descr(m, psep)?;
            let trail = allow_trailing_sep;
            fclo(vec![p, sep.clone().into_obj(), psep], move |m, c| {
                ex::sep_by_formatter(m, c[0].clone(), st(&c[1]), c[2].clone(), trail)
                    .map(|()| Obj::boxed(0))
            })
        }
        ParserDescrView::SepBy1 {
            p,
            sep,
            psep,
            allow_trailing_sep,
        } => {
            let p = formatter_interpret_parser_descr(m, p)?;
            let psep = formatter_interpret_parser_descr(m, psep)?;
            let trail = allow_trailing_sep;
            fclo(vec![p, sep.clone().into_obj(), psep], move |m, c| {
                ex::sep_by1_formatter(m, c[0].clone(), st(&c[1]), c[2].clone(), trail)
                    .map(|()| Obj::boxed(0))
            })
        }
        ParserDescrView::TrailingNode {
            kind,
            prec,
            lhs_prec,
            p,
        } => {
            let p = formatter_interpret_parser_descr(m, p)?;
            let caps = vec![
                kind.clone().into_obj(),
                prec.clone().into_obj(),
                lhs_prec.clone().into_obj(),
                p,
            ];
            fclo(caps, |m, c| {
                crate::pp::entries::trailing_node_formatter(
                    m,
                    nm(&c[0]),
                    &nat(&c[1]),
                    &nat(&c[2]),
                    c[3].clone(),
                )
            })
        }
        ParserDescrView::Symbol { val } => fclo(vec![val.clone().into_obj()], |m, c| {
            ex::symbol_formatter(m, st(&c[0])).map(|()| Obj::boxed(0))
        }),
        ParserDescrView::NonReservedSymbol { val, .. } => {
            // `nonReservedSymbol.formatter tk` (its `includeIdent` defaults to false)
            fclo(vec![val.clone().into_obj()], |m, c| {
                ex::non_reserved_symbol_formatter(m, st(&c[0]), false).map(|()| Obj::boxed(0))
            })
        }
        ParserDescrView::UnicodeSymbol {
            val,
            ascii_val,
            preserve_for_pp,
        } => {
            let preserve = preserve_for_pp;
            fclo(
                vec![val.clone().into_obj(), ascii_val.clone().into_obj()],
                move |m, c| {
                    ex::unicode_symbol_formatter(m, st(&c[0]), st(&c[1]), preserve)
                        .map(|()| Obj::boxed(0))
                },
            )
        }
        ParserDescrView::Parser { decl_name } => {
            let attr = lean_obj::Value::as_obj(crate::lean_globals::lean::pretty_printer::formatter::COMBINATOR_FORMATTER_ATTRIBUTE.get()).clone();
            run_decl_for(m, attr, decl_name.clone())?
        }
        ParserDescrView::Cat { cat_name, .. } => fclo(vec![cat_name.clone().into_obj()], |m, c| {
            crate::pp::entries::category_parser_formatter(m, nm(&c[0]))
        }),
        ParserDescrView::_Phantom(..) => unreachable!(),
    })
}

/// `Parenthesizer.interpretParserDescr d`.
pub fn parenthesizer_interpret_parser_descr(m: &mut CoreM<'_>, d: &ParserDescr) -> Res<Obj> {
    use crate::grammar::gen_pp::extra as ex;
    let aliases = || {
        crate::lean_globals::lean::pretty_printer::parenthesizer::PARENTHESIZER_ALIASES_REF
            .get()
            .clone()
    };
    Ok(match d.view() {
        ParserDescrView::Const { name } => {
            let r = crate::parser::safe::extension::alias_entries::get_const_alias(
                &aliases(),
                name.clone(),
            );
            lift_io(m, r)?
        }
        ParserDescrView::Unary { name, p } => {
            let r = crate::parser::safe::extension::alias_entries::get_unary_alias(
                &aliases(),
                name.clone(),
            );
            let f = lift_io(m, r)?;
            let p = parenthesizer_interpret_parser_descr(m, p)?;
            Closure::from_obj(f).into_apply(vec![p])
        }
        ParserDescrView::Binary { name, p1, p2 } => {
            let r = crate::parser::safe::extension::alias_entries::get_binary_alias(
                &aliases(),
                name.clone(),
            );
            let f = lift_io(m, r)?;
            let a = parenthesizer_interpret_parser_descr(m, p1)?;
            let b = parenthesizer_interpret_parser_descr(m, p2)?;
            Closure::from_obj(f).into_apply(vec![a, b])
        }
        ParserDescrView::Node { kind, prec, p } => {
            // `leadingNode.parenthesizer k prec p`
            let p = parenthesizer_interpret_parser_descr(m, p)?;
            pclo(
                vec![kind.clone().into_obj(), prec.clone().into_obj(), p],
                |m, c| {
                    crate::pp::paren_entries::leading_node_parenthesizer(
                        m,
                        nm(&c[0]),
                        nat(&c[1]),
                        c[2].clone(),
                    )
                },
            )
        }
        ParserDescrView::NodeWithAntiquot { name, kind, p } => {
            let p = parenthesizer_interpret_parser_descr(m, p)?;
            let (n, k) = (name.clone().into_obj(), kind.clone().into_obj());
            let anti = pclo(vec![n, k.clone()], |m, c| {
                ex::mk_antiquot_parenthesizer(m, st(&c[0]), nm(&c[1]), true, false)
                    .map(|()| Obj::boxed(0))
            });
            let node = pclo(vec![k, p], |m, c| {
                crate::pp::paren_entries::node_parenthesizer(m, nm(&c[0]), c[1].clone())
            });
            pclo(vec![anti, node], |m, c| {
                crate::pp::paren_entries::with_antiquot_parenthesizer(m, c[0].clone(), c[1].clone())
            })
        }
        ParserDescrView::SepBy {
            p,
            sep,
            psep,
            allow_trailing_sep,
        } => {
            let p = parenthesizer_interpret_parser_descr(m, p)?;
            let psep = parenthesizer_interpret_parser_descr(m, psep)?;
            let trail = allow_trailing_sep;
            pclo(vec![p, sep.clone().into_obj(), psep], move |m, c| {
                ex::sep_by_parenthesizer(m, c[0].clone(), st(&c[1]), c[2].clone(), trail)
                    .map(|()| Obj::boxed(0))
            })
        }
        ParserDescrView::SepBy1 {
            p,
            sep,
            psep,
            allow_trailing_sep,
        } => {
            let p = parenthesizer_interpret_parser_descr(m, p)?;
            let psep = parenthesizer_interpret_parser_descr(m, psep)?;
            let trail = allow_trailing_sep;
            pclo(vec![p, sep.clone().into_obj(), psep], move |m, c| {
                ex::sep_by1_parenthesizer(m, c[0].clone(), st(&c[1]), c[2].clone(), trail)
                    .map(|()| Obj::boxed(0))
            })
        }
        ParserDescrView::TrailingNode {
            kind,
            prec,
            lhs_prec,
            p,
        } => {
            let p = parenthesizer_interpret_parser_descr(m, p)?;
            let caps = vec![
                kind.clone().into_obj(),
                prec.clone().into_obj(),
                lhs_prec.clone().into_obj(),
                p,
            ];
            pclo(caps, |m, c| {
                crate::pp::paren_entries::trailing_node_parenthesizer(
                    m,
                    nm(&c[0]),
                    nat(&c[1]),
                    nat(&c[2]),
                    c[3].clone(),
                )
            })
        }
        ParserDescrView::Symbol { val } => pclo(vec![val.clone().into_obj()], |m, c| {
            ex::symbol_parenthesizer(m, st(&c[0])).map(|()| Obj::boxed(0))
        }),
        ParserDescrView::NonReservedSymbol { val, include_ident } => {
            let inc = include_ident;
            pclo(vec![val.clone().into_obj()], move |m, c| {
                ex::non_reserved_symbol_parenthesizer(m, st(&c[0]), inc).map(|()| Obj::boxed(0))
            })
        }
        ParserDescrView::UnicodeSymbol {
            val,
            ascii_val,
            preserve_for_pp,
        } => {
            let preserve = preserve_for_pp;
            pclo(
                vec![val.clone().into_obj(), ascii_val.clone().into_obj()],
                move |m, c| {
                    ex::unicode_symbol_parenthesizer(m, st(&c[0]), st(&c[1]), preserve)
                        .map(|()| Obj::boxed(0))
                },
            )
        }
        ParserDescrView::Parser { decl_name } => {
            let attr =
                lean_obj::Value::as_obj(crate::lean_globals::lean::pretty_printer::parenthesizer::COMBINATOR_PARENTHESIZER_ATTRIBUTE.get()).clone();
            run_decl_for(m, attr, decl_name.clone())?
        }
        ParserDescrView::Cat { cat_name, rbp } => pclo(
            vec![cat_name.clone().into_obj(), rbp.clone().into_obj()],
            |m, c| {
                crate::pp::parenthesizer::entries2::category_parser_parenthesizer(
                    m,
                    nm(&c[0]),
                    nat(&c[1]),
                )
            },
        ),
        ParserDescrView::_Phantom(..) => unreachable!(),
    })
}

/// Port entries.
pub mod entries {
    use super::*;

    /// `Lean.PrettyPrinter.Formatter.interpretParserDescr`.
    #[lean_obj::lean_export("Lean.PrettyPrinter.Formatter.interpretParserDescr", symbol = "lean_pretty_printer_formatter_interpret_parser_descr", owned_slots = [0, 1], boxed)]
    pub fn formatter_interpret_parser_descr(m: &mut CoreM<'_>, d: ParserDescr) -> Res<Obj> {
        super::formatter_interpret_parser_descr(m, &d)
    }
    /// `Lean.PrettyPrinter.Parenthesizer.interpretParserDescr`.
    #[lean_obj::lean_export("Lean.PrettyPrinter.Parenthesizer.interpretParserDescr", symbol = "lean_pretty_printer_parenthesizer_interpret_parser_descr", owned_slots = [0, 1], boxed)]
    pub fn parenthesizer_interpret_parser_descr(m: &mut CoreM<'_>, d: ParserDescr) -> Res<Obj> {
        super::parenthesizer_interpret_parser_descr(m, &d)
    }
}
