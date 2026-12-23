//! spec 002 FR19: performs a registration of the builtin registry (lean-obj's `builtin`, filled by
//! `#[builtin_term_elab]`, `#[builtin_tactic]`, `#[builtin_doc]` and the like) when a module's
//! `init!` step reaches it, in place of the original's `_regBuiltin…` init entry.

use crate::env::declaration_range::add_builtin_declaration_ranges;
use crate::env::keyed_decls_attribute::add_builtin;
use crate::parser::safe::doc_extension::rest::add_builtin_doc_string;
use lean_obj::builtin::{BuiltinData, BuiltinEntry, BuiltinPos, BuiltinTable};
use lean_obj::{LString, Nat, Obj, Value};
use lean_types::init::prelude::{Name, NameApi};
use lean_types::lean::data::declaration_range::{
    DeclarationRange, DeclarationRangeApi, DeclarationRanges, DeclarationRangesApi,
};
use lean_types::lean::data::position::{Position, PositionApi};
use lean_types::lean::keyed_decls_attribute::KeyedDeclsAttribute;

/// The `Name` of a printed name (a component of digits only is a number, as Lean prints one).
fn name(s: &str) -> Name {
    let mut n = Name::anonymous();
    for p in s.split('.') {
        n = match p.parse::<u64>() {
            Ok(k) if !p.is_empty() => Name::num(n, Nat::from_u64(k)),
            _ => Name::str(n, LString::new(p)),
        };
    }
    n
}

/// The attribute's `KeyedDeclsAttribute`.
fn table(t: BuiltinTable) -> &'static KeyedDeclsAttribute<Obj> {
    match t {
        BuiltinTable::TermElab => {
            crate::lean_globals::lean::elab::term::term_elab_m::TERM_ELAB_ATTRIBUTE.get()
        }
        BuiltinTable::Tactic => crate::lean_globals::lean::elab::tactic::basic::TACTIC_ELAB_ATTRIBUTE.get(),
        BuiltinTable::CommandElab => crate::lean_globals::lean::elab::command::COMMAND_ELAB_ATTRIBUTE.get(),
        BuiltinTable::GrindTactic => {
            crate::lean_globals::lean::elab::tactic::grind::basic::GRIND_TAC_ELAB_ATTRIBUTE.get()
        }
        BuiltinTable::Macro => crate::lean_globals::lean::elab::util::MACRO_ATTRIBUTE.get(),
        BuiltinTable::SymSimproc => {
            crate::lean_globals::lean::elab::tactic::grind::simproc_dsl::SYM_SIMPROC_ELAB_ATTRIBUTE.get()
        }
        BuiltinTable::SymDSimproc => {
            crate::lean_globals::lean::elab::tactic::grind::d_simproc_dsl::SYM_D_SIMPROC_ELAB_ATTRIBUTE.get()
        }
        BuiltinTable::SymDischarger => {
            crate::lean_globals::lean::elab::tactic::grind::simproc_dsl::SYM_DISCHARGER_ELAB_ATTRIBUTE.get()
        }
        BuiltinTable::Formatter => {
            crate::lean_globals::lean::pretty_printer::formatter::FORMATTER_ATTRIBUTE.get()
        }
        BuiltinTable::Parenthesizer => {
            crate::lean_globals::lean::pretty_printer::parenthesizer::PARENTHESIZER_ATTRIBUTE.get()
        }
        BuiltinTable::CategoryParenthesizer => {
            crate::lean_globals::lean::pretty_printer::parenthesizer::CATEGORY_PARENTHESIZER_ATTRIBUTE.get()
        }
        BuiltinTable::Delab => {
            crate::lean_globals::lean::pretty_printer::delaborator::basic::DELAB_ATTRIBUTE.get()
        }
        BuiltinTable::QuotPrecheck => {
            crate::lean_globals::lean::elab::quotation::precheck::PRECHECK_ATTRIBUTE.get()
        }
        BuiltinTable::DoElem => crate::lean_globals::lean::elab::r#do::basic::DO_ELEM_ELAB_ATTRIBUTE.get(),
        BuiltinTable::ControlInfoElem => {
            crate::lean_globals::lean::elab::r#do::infer_control_info::CONTROL_INFO_ELEM_ATTRIBUTE.get()
        }
        BuiltinTable::TryTactic => {
            crate::lean_globals::lean::elab::tactic::r#try::TRY_TACTIC_ELAB_ATTRIBUTE.get()
        }
        BuiltinTable::InductiveElab => {
            // A table of descriptors (`InductiveElabDescr`), read as any table's objects.
            use lean_obj::Value as _;
            KeyedDeclsAttribute::<Obj>::cast_ref(
                crate::lean_globals::lean::elab::mutual_inductive::INDUCTIVE_ELAB_ATTR
                    .get()
                    .as_obj(),
            )
        }
    }
}

/// `{ pos, charUtf16, endPos, endCharUtf16 }` of a range's start and end.
fn range((start, end): (BuiltinPos, BuiltinPos)) -> DeclarationRange {
    let pos = |p: BuiltinPos| Position::mk(Nat::from_u64(p.0), Nat::from_u64(p.1));
    DeclarationRange::mk(
        pos(start),
        Nat::from_u64(start.2),
        pos(end),
        Nat::from_u64(end.2),
    )
}

/// The value with its object graph multi-threaded (`lean_obj::Shared`): what a registration stores
/// in a builtin table is read from every thread, as the originals' closed terms (persistent
/// objects) are.
fn shared<T: Value>(v: T) -> T {
    lean_obj::Shared::new(v).into_inner()
}

/// A simproc key of the registry's form (lean-obj's `BuiltinData::SimprocDecl`) as a
/// `DiscrTree.Key`.
fn simproc_key(k: &str) -> lean_types::lean::meta::discr_tree::types::Key {
    use lean_types::lean::expr::{Literal, LiteralApi as _};
    use lean_types::lean::meta::discr_tree::types::{Key, KeyApi as _};
    let nat = |s: &str| Nat::from_u64(s.parse::<u64>().expect("a simproc key's number"));
    match k {
        "*" => Key::star(),
        "o" => Key::other(),
        "->" => Key::arrow(),
        _ => match k.split_once(':') {
            Some(("c", rest)) => {
                let (n, a) = rest.rsplit_once(':').expect("`c:<name>:<arity>`");
                Key::r#const(name(n), nat(a))
            }
            Some(("n", v)) => Key::lit(Literal::nat_val(nat(v))),
            Some(("s", v)) => Key::lit(Literal::str_val(LString::new(v))),
            Some(("p", rest)) => {
                let mut it = rest.rsplitn(3, ':');
                let (Some(a), Some(i), Some(n)) = (it.next(), it.next(), it.next()) else {
                    panic!("`p:<structure>:<index>:<arity>`")
                };
                Key::proj(name(n), nat(i), nat(a))
            }
            _ => panic!("simproc key `{k}`"),
        },
    }
}

/// A simproc's keys (lean-obj's form) as `Array DiscrTree.Key`, multi-threaded.
fn simproc_keys(keys: &[&str]) -> lean_obj::LArray<lean_types::lean::meta::discr_tree::types::Key> {
    shared(lean_obj::LArray::from_vec(
        keys.iter().map(|k| simproc_key(k)).collect(),
    ))
}

/// Maps a built-in `TermElab` declaration name to its direct Rust function so
/// `elab_using_elab_fns_aux` can call it without packing monad args through `Closure::call`.
fn direct_term_elab_for(decl: &str) -> Option<crate::elab::term::term_elab_m::DirectTermElab> {
    use crate::elab::term::term_elab_m::DirectTermElab;
    Some(match decl {
        "Lean.Elab.Term.elabApp" => crate::elab::app::elab_app as DirectTermElab,
        "Lean.Elab.Term.elabIdent" => crate::elab::app::elab_ident as DirectTermElab,
        "Lean.Elab.Term.elabNamedPattern" => crate::elab::app::elab_named_pattern as DirectTermElab,
        "Lean.Elab.Term.elabDotIdent" => crate::elab::app::elab_dot_ident as DirectTermElab,
        "Lean.Elab.Term.elabExplicitUniv" => crate::elab::app::elab_explicit_univ as DirectTermElab,
        "Lean.Elab.Term.elabChoice" => crate::elab::app::elab_choice as DirectTermElab,
        "Lean.Elab.Term.elabProj" => crate::elab::app::elab_proj as DirectTermElab,
        "Lean.Elab.Term.elabExplicit" => crate::elab::app::elab_explicit as DirectTermElab,
        "Lean.Elab.Term.elabPipeProj" => crate::elab::app::elab_pipe_proj as DirectTermElab,
        "Lean.Elab.Term.elabFun" => crate::elab::binders::elab_fun as DirectTermElab,
        "Lean.Elab.Term.elabArrow" => {
            (|m, s, e| crate::elab::binders::elab_arrow(m, s, &e)) as DirectTermElab
        }
        "Lean.Elab.Term.elabForall" => {
            (|m, s, e| crate::elab::binders::elab_forall(m, s, &e)) as DirectTermElab
        }
        "Lean.Elab.Term.elabLetDecl" => crate::elab::binders::elab_let_decl as DirectTermElab,
        "Lean.Elab.Term.elabHaveDecl" => crate::elab::binders::elab_have_decl as DirectTermElab,
        "Lean.Elab.Term.elabLetFunDecl" => {
            crate::elab::binders::elab_let_fun_decl as DirectTermElab
        }
        "Lean.Elab.Term.elabLetRec" => {
            (|m, s, e| crate::elab::let_rec::elab_let_rec(m, &s, e)) as DirectTermElab
        }
        "Lean.Elab.Term.elabMatch" => crate::elab::match_elab::elab_match as DirectTermElab,
        "Lean.Elab.Term.elabNoMatch" => crate::elab::match_elab::elab_no_match as DirectTermElab,
        "Lean.Elab.Term.elabNoFun" => crate::elab::match_elab::elab_no_fun as DirectTermElab,
        "Lean.Elab.Term.elabDo" => crate::elab_decl::do_::switch::elab_do as DirectTermElab,
        "Lean.Elab.Term.StructInst.elabStructInst" => {
            crate::elab::struct_inst::elab_struct_inst as DirectTermElab
        }
        "Lean.Elab.Term.Op.elabBinOp" => crate::elab::extra::elab_bin_op as DirectTermElab,
        "Lean.Elab.Term.Op.elabBinOpLazy" => crate::elab::extra::elab_bin_op_lazy as DirectTermElab,
        "Lean.Elab.Term.Op.elabBinRel" => crate::elab::extra::elab_bin_rel as DirectTermElab,
        "Lean.Elab.Term.Op.elabBinRelNoProp" => {
            crate::elab::extra::elab_bin_rel_no_prop as DirectTermElab
        }
        "Lean.Elab.Term.Op.elabUnOp" => crate::elab::extra::elab_un_op as DirectTermElab,
        "Lean.Elab.Term.elabNumLit" => crate::elab::builtin_term::elab_num_lit as DirectTermElab,
        "Lean.Elab.Term.elabStrLit" => {
            (|m, s, e| crate::elab::builtin_term::elab_str_lit(m, &s, &e)) as DirectTermElab
        }
        "Lean.Elab.Term.elabRawNatLit" => {
            (|m, s, e| crate::elab::builtin_term::elab_raw_nat_lit(m, &s, &e)) as DirectTermElab
        }
        "Lean.Elab.Term.elabCharLit" => {
            (|m, s, e| crate::elab::builtin_term::elab_char_lit(m, &s, &e)) as DirectTermElab
        }
        "Lean.Elab.Term.elabQuotedName" => {
            (|m, s, e| crate::elab::builtin_term::elab_quoted_name(m, &s, &e)) as DirectTermElab
        }
        "Lean.Elab.Term.elabHole" => crate::elab::builtin_term::elab_hole as DirectTermElab,
        "Lean.Elab.Term.elabSyntheticHole" => {
            crate::elab::builtin_term::elab_synthetic_hole as DirectTermElab
        }
        "Lean.Elab.Term.elabProp" => {
            (|m, s, e| crate::elab::builtin_term::elab_prop(m, &s, &e)) as DirectTermElab
        }
        "Lean.Elab.Term.elabSort" => {
            (|m, s, e| crate::elab::builtin_term::elab_sort(m, &s, &e)) as DirectTermElab
        }
        "Lean.Elab.Term.elabTypeStx" => {
            (|m, s, e| crate::elab::builtin_term::elab_type_stx(m, &s, &e)) as DirectTermElab
        }
        "Lean.Elab.Term.elabByTactic" => {
            crate::elab::builtin_term::elab_by_tactic as DirectTermElab
        }
        "Lean.Elab.Term.elabNoImplicitLambda" => {
            (|m, s, e| crate::elab::builtin_term::elab_no_implicit_lambda(m, &s, e))
                as DirectTermElab
        }
        "Lean.Elab.Term.elabTypeAscription" => {
            crate::elab::builtin_notation::elab_type_ascription as DirectTermElab
        }
        "Lean.Elab.Term.elabAnonymousCtor" => {
            crate::elab::builtin_notation::elab_anonymous_ctor as DirectTermElab
        }
        "Lean.Elab.Term.elabCoe" => {
            (|m, s, e| crate::elab::builtin_notation::elab_coe(m, &s, e)) as DirectTermElab
        }
        "Lean.Elab.Term.elabBorrowed" => {
            crate::elab::builtin_notation::elab_borrowed as DirectTermElab
        }
        "Lean.Elab.Term.elabSorry" => {
            (|m, s, e| crate::elab::builtin_notation::elab_sorry(m, &s, e)) as DirectTermElab
        }
        "Lean.Elab.Term.elabShow" => crate::elab::builtin_notation::elab_show as DirectTermElab,
        _ => return None,
    })
}

/// Performs the entry's registration (`Err`: the `IO.Error`).
pub fn run(e: &BuiltinEntry) -> Result<(), Obj> {
    let decl = shared(name(e.decl));
    let r = match &e.data {
        BuiltinData::Keyed {
            table: t,
            key,
            boxed,
            arity,
        } => {
            // Arity 0: a descriptor table's value, the declaration's constant (its global).
            let value = if *arity == 0 {
                shared(lean_obj::builtin::decl_global(boxed))
            } else {
                shared(lean_obj::builtin::decl_closure(boxed, *arity)).into_obj()
            };
            if matches!(t, BuiltinTable::TermElab)
                && let Some(f) = direct_term_elab_for(e.decl)
            {
                crate::elab::term::term_elab_m::register_direct_term_elab(value.addr(), f);
            }
            add_builtin(table(*t), shared(name(key)), decl, value).map(drop)
        }
        BuiltinData::DocString { doc } => {
            let doc = shared(LString::new(doc));
            add_builtin_doc_string(decl, doc).map(drop)
        }
        BuiltinData::DeclRange {
            range: r,
            selection: s,
        } => {
            let ranges = shared(DeclarationRanges::mk(range(*r), range(*s)));
            add_builtin_declaration_ranges(decl, ranges).map(drop)
        }
        BuiltinData::SimprocDecl {
            dsimproc,
            keys,
            boxed,
            arity,
        } => {
            let keys = simproc_keys(keys);
            let proc = shared(lean_obj::builtin::decl_closure(boxed, *arity)).into_obj();
            if *dsimproc {
                crate::simp::simproc::register_builtin_dsimproc(decl, keys, proc).map(drop)
            } else {
                crate::simp::simproc::register_builtin_simproc(decl, keys, proc).map(drop)
            }
        }
        BuiltinData::SimprocAttr {
            seval,
            post,
            dsimproc,
            boxed,
            arity,
        } => {
            use lean_types::init::core::{Sum, SumApi as _};
            let f = shared(lean_obj::builtin::decl_closure(boxed, *arity)).into_obj();
            let proc = shared(if *dsimproc { Sum::inr(f) } else { Sum::inl(f) });
            if *seval {
                crate::simp::simproc::add_seval_proc_builtin_attr(decl, *post, proc).map(drop)
            } else {
                crate::simp::simproc::add_simproc_builtin_attr(decl, *post, proc).map(drop)
            }
        }
        BuiltinData::BvNormalizeProcAttr { post, boxed, arity } => {
            use lean_types::init::core::{Sum, SumApi as _};
            let f = shared(lean_obj::builtin::decl_closure(boxed, *arity)).into_obj();
            crate::sym::bv_decide::attr::add_bv_normalize_proc_builtin_attr(
                decl,
                *post,
                shared(Sum::inl(f)),
            )
            .map(drop)
        }
        BuiltinData::CbvSimprocDecl { keys, boxed, arity } => {
            let keys = simproc_keys(keys);
            let proc = shared(lean_obj::builtin::decl_closure(boxed, *arity)).into_obj();
            crate::tactic_meta::meta::tactic::cbv::cbv_simproc::exports::register_builtin_cbv_simproc(decl, keys, proc).map(drop)
        }
        BuiltinData::CbvSimprocAttr {
            phase,
            boxed,
            arity,
        } => {
            let proc = shared(lean_obj::builtin::decl_closure(boxed, *arity)).into_obj();
            crate::tactic_meta::meta::tactic::cbv::cbv_simproc::exports::add_cbv_simproc_builtin_attr(
                decl,
                lean_types::lean::meta::tactic::cbv::cbv_simproc::CbvSimprocPhase::from_repr(*phase),
                proc,
            )
            .map(drop)
        }
        BuiltinData::GrindPropagator {
            up,
            key,
            boxed,
            arity,
        } => {
            // Lean's key is the function symbol the propagator handles, not its own name.
            let key = shared(name(key));
            let proc = shared(lean_obj::builtin::decl_closure(boxed, *arity)).into_obj();
            if *up {
                crate::grind::propagator_attr::register_builtin_upward_propagator(key, proc)
                    .map(drop)
            } else {
                crate::grind::propagator_attr::register_builtin_downward_propagator(key, proc)
                    .map(drop)
            }
        }
        BuiltinData::Parser {
            category,
            leading,
            global,
            prio,
        } => {
            use lean_types::lean::parser::types::Parser;
            // The parser constant: its global, which the module's initializer set.
            let p = Parser::from_obj(lean_obj::builtin::decl_global(global));
            let cat = shared(name(category));
            let prio = lean_obj::Nat::from_u64(u64::from(*prio));
            if *leading {
                crate::parser::safe::extension::builtin_entries::add_builtin_leading_parser(
                    cat, decl, p, prio,
                )
                .map(drop)
            } else {
                crate::parser::safe::extension::builtin_entries::add_builtin_trailing_parser(
                    cat, decl, p, prio,
                )
                .map(drop)
            }
        }
        BuiltinData::Call {
            registrar,
            names,
            boxed,
            arity,
            wrap,
            wrap_arity,
        } => {
            use lean_obj::Value as _;
            let n = |i: usize| shared(name(names[i]));
            // The declaration's value: its constant (arity 0) or its closure, in its wrapper's
            // closure when it has one (`SimpleHandler.toHandler D`).
            let value = || {
                let v = if *arity == 0 {
                    shared(lean_obj::builtin::decl_global(boxed))
                } else {
                    shared(lean_obj::builtin::decl_closure(boxed, *arity)).into_obj()
                };
                if wrap.is_empty() {
                    v
                } else {
                    shared(lean_obj::builtin::decl_pap(wrap, *wrap_arity, vec![v])).into_obj()
                }
            };
            match *registrar {
                "Lean.Elab.addBuiltinIncrementalElab" => {
                    crate::elab::term::elab_term::add_builtin_incremental_elab(n(0)).map(drop)
                }
                "Lean.Linter.MissingDocs.addBuiltinHandler" => {
                    crate::elab::linter::missing_docs::entries::add_builtin_handler(
                        n(0),
                        lean_obj::Value::from_obj(value()),
                    )
                    .map(drop)
                }
                "Lean.Server.addBuiltinCodeActionProvider" => {
                    crate::server::server::code_actions::basic::add_builtin_code_action_provider(
                        n(0),
                        lean_obj::Value::from_obj(value()),
                    )
                    .map(drop)
                }
                "Lean.Doc.addBuiltinCodeSuggestion" => {
                    crate::doc::elab::doc_string::add_builtin_code_suggestion(
                        n(0),
                        lean_obj::Value::from_obj(value()),
                    )
                    .map(drop)
                }
                "Lean.Doc.addBuiltinCodeBlockSuggestion" => {
                    crate::doc::elab::doc_string::add_builtin_code_block_suggestion(
                        n(0),
                        lean_obj::Value::from_obj(value()),
                    )
                    .map(drop)
                }
                "Lean.Doc.addBuiltinDocRole" => crate::doc::elab::doc_string::add_builtin_doc_role(
                    n(0),
                    n(1),
                    lean_obj::Value::from_obj(value()),
                )
                .map(drop),
                "Lean.Doc.addBuiltinDocCodeBlock" => {
                    crate::doc::elab::doc_string::add_builtin_doc_code_block(
                        n(0),
                        n(1),
                        lean_obj::Value::from_obj(value()),
                    )
                    .map(drop)
                }
                "Lean.Doc.addBuiltinDocDirective" => {
                    crate::doc::elab::doc_string::add_builtin_doc_directive(
                        n(0),
                        n(1),
                        lean_obj::Value::from_obj(value()),
                    )
                    .map(drop)
                }
                "Lean.Doc.addBuiltinDocCommand" => {
                    crate::doc::elab::doc_string::add_builtin_doc_command(
                        n(0),
                        n(1),
                        lean_obj::Value::from_obj(value()),
                    )
                    .map(drop)
                }
                "Lean.Widget.addBuiltinModule" => {
                    crate::server::widget::user_widget::exports::add_builtin_module(
                        n(0),
                        lean_obj::Value::from_obj(value()),
                    )
                    .map(drop)
                }
                other => {
                    let msg = format!("slean: {}: no builtin registrar {other}", e.decl);
                    slean_base::panic::abort_with(&msg);
                }
            }
        }
    };
    r.map(|_| ()).map_err(|e| e.into_obj())
}
