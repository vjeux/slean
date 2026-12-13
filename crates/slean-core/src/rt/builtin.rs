//! spec 002 FR19: performs a registration of the builtin registry (lean-obj's `builtin`, filled by
//! `#[builtin_term_elab]`, `#[builtin_tactic]`, `#[builtin_doc]` and the like) when a module's
//! `init!` step reaches it, in place of the original's `_regBuiltin…` init entry.

use lean_calls::lean::declaration_range::{BUILTIN_DECL_RANGES, add_builtin_declaration_ranges};
use lean_calls::lean::doc_string::extension::{BUILTIN_DOC_STRINGS, add_builtin_doc_string};
use lean_calls::lean::keyed_decls_attribute::add_builtin;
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
            lean_calls::lean::elab::term::term_elab_m::TERM_ELAB_ATTRIBUTE.get()
        }
        BuiltinTable::Tactic => lean_calls::lean::elab::tactic::basic::TACTIC_ELAB_ATTRIBUTE.get(),
        BuiltinTable::CommandElab => lean_calls::lean::elab::command::COMMAND_ELAB_ATTRIBUTE.get(),
        BuiltinTable::GrindTactic => {
            lean_calls::lean::elab::tactic::grind::basic::GRIND_TAC_ELAB_ATTRIBUTE.get()
        }
        BuiltinTable::Macro => lean_calls::lean::elab::util::MACRO_ATTRIBUTE.get(),
        BuiltinTable::SymSimproc => {
            lean_calls::lean::elab::tactic::grind::simproc_dsl::SYM_SIMPROC_ELAB_ATTRIBUTE.get()
        }
        BuiltinTable::SymDSimproc => {
            lean_calls::lean::elab::tactic::grind::d_simproc_dsl::SYM_D_SIMPROC_ELAB_ATTRIBUTE.get()
        }
        BuiltinTable::SymDischarger => {
            lean_calls::lean::elab::tactic::grind::simproc_dsl::SYM_DISCHARGER_ELAB_ATTRIBUTE.get()
        }
        BuiltinTable::Formatter => {
            lean_calls::lean::pretty_printer::formatter::FORMATTER_ATTRIBUTE.get()
        }
        BuiltinTable::Parenthesizer => {
            lean_calls::lean::pretty_printer::parenthesizer::PARENTHESIZER_ATTRIBUTE.get()
        }
        BuiltinTable::CategoryParenthesizer => {
            lean_calls::lean::pretty_printer::parenthesizer::CATEGORY_PARENTHESIZER_ATTRIBUTE.get()
        }
        BuiltinTable::Delab => {
            lean_calls::lean::pretty_printer::delaborator::basic::DELAB_ATTRIBUTE.get()
        }
        BuiltinTable::QuotPrecheck => {
            lean_calls::lean::elab::quotation::precheck::PRECHECK_ATTRIBUTE.get()
        }
        BuiltinTable::DoElem => lean_calls::lean::elab::r#do::basic::DO_ELEM_ELAB_ATTRIBUTE.get(),
        BuiltinTable::ControlInfoElem => {
            lean_calls::lean::elab::r#do::infer_control_info::CONTROL_INFO_ELEM_ATTRIBUTE.get()
        }
        BuiltinTable::TryTactic => {
            lean_calls::lean::elab::tactic::r#try::TRY_TACTIC_ELAB_ATTRIBUTE.get()
        }
        BuiltinTable::InductiveElab => {
            // A table of descriptors (`InductiveElabDescr`), read as any table's objects.
            use lean_obj::Value as _;
            KeyedDeclsAttribute::<Obj>::cast_ref(
                lean_calls::lean::elab::mutual_inductive::INDUCTIVE_ELAB_ATTR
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

/// What the original registered at `decl` in the builtin `IO.Ref (NameMap _)` global `map`.
fn registered(map: &Obj, decl: &Name) -> Option<Obj> {
    let m = lean_obj::monad::LeanRef::<Obj>::new(map.clone())
        .expect("a builtin IO.Ref")
        .get();
    let cmp =
        |a: &Obj, b: &Obj| lean_containers::name::quick_cmp(Name::cast_ref(a), Name::cast_ref(b));
    lean_containers::tree_map::raw::get_entry(&cmp, &m, decl.as_obj()).map(|(_, v)| v.clone())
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

/// The keys the original registered for `decl` in a builtin simproc declarations ref
/// (`BuiltinSimprocs`' or `BuiltinCbvSimprocs`' `keys` map, the structure's first field).
fn registered_simproc_keys(decls_ref: &Obj, decl: &Name) -> Option<Obj> {
    let s = lean_obj::monad::LeanRef::<Obj>::new(decls_ref.clone())
        .expect("a builtin simproc declarations IO.Ref")
        .get();
    let keys = s
        .ctor()
        .expect("a BuiltinSimprocs structure")
        .field(0)
        .clone();
    let ops = lean_containers::key::Static::<Name>::OPS;
    lean_containers::hash_map::raw::find_entry(&ops, &keys, decl.as_obj()).map(|(_, v)| v.clone())
}

/// The propagators the original registered for the function symbol `key` (`builtinPropagatorsRef`'s
/// `up` map when `up`, else its `down` map: `Std.HashMap Name (List Propagator)`).
fn registered_propagators(up: bool, key: &Name) -> Option<Obj> {
    let r = lean_calls::lean::meta::tactic::grind::propagator_attr::BUILTIN_PROPAGATORS_REF.get();
    let s = lean_obj::monad::LeanRef::<Obj>::new(r.clone())
        .expect("builtinPropagatorsRef: an IO.Ref")
        .get();
    let field = if up { 0 } else { 1 };
    let map = s
        .ctor()
        .expect("a BuiltinPropagators structure")
        .field(field)
        .clone();
    let ops = lean_containers::key::Static::<Name>::OPS;
    lean_containers::hash_map::raw::find_entry(&ops, &map, key.as_obj()).map(|(_, v)| v.clone())
}

/// Performs the entry's registration (`Err`: the `IO.Error`). In check mode
/// (`SLEAN_BUILTIN_CHECK`) a doc string or declaration ranges must equal what the original, run
/// first, registered.
pub fn run(e: &BuiltinEntry) -> Result<(), Obj> {
    let decl = shared(name(e.decl));
    let checking = lean_obj::builtin::checking();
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
            add_builtin(table(*t), shared(name(key)), decl, value)
        }
        BuiltinData::DocString { doc } => {
            let doc = shared(LString::new(doc));
            if checking {
                let original = registered(BUILTIN_DOC_STRINGS.get(), &decl);
                let ours = doc.clone().into_obj();
                lean_obj::builtin::check(e.module, e.decl, "doc string", original.as_ref(), &ours);
            }
            add_builtin_doc_string(decl, doc)
        }
        BuiltinData::DeclRange {
            range: r,
            selection: s,
        } => {
            let ranges = shared(DeclarationRanges::mk(range(*r), range(*s)));
            if checking {
                let original = registered(BUILTIN_DECL_RANGES.get(), &decl);
                let ours = ranges.clone().into_obj();
                let what = "declaration ranges";
                lean_obj::builtin::check(e.module, e.decl, what, original.as_ref(), &ours);
            }
            add_builtin_declaration_ranges(decl, ranges)
        }
        // spec 016 FR44: under check mode the original registered first; a second declaration
        // would throw ("already declared") and a second attribute would add the simproc twice,
        // so the entry compares its keys and registers nothing.
        BuiltinData::SimprocDecl {
            dsimproc,
            keys,
            boxed,
            arity,
        } => {
            use lean_calls::lean::meta::tactic::simp::simproc as sp;
            let keys = simproc_keys(keys);
            if checking {
                let original = registered_simproc_keys(sp::BUILTIN_SIMPROC_DECLS_REF.get(), &decl);
                let ours = keys.clone().into_obj();
                lean_obj::builtin::check(
                    e.module,
                    e.decl,
                    "simproc keys",
                    original.as_ref(),
                    &ours,
                );
                return Ok(());
            }
            let proc = shared(lean_obj::builtin::decl_closure(boxed, *arity)).into_obj();
            if *dsimproc {
                sp::register_builtin_d_simproc(decl, keys, proc)
            } else {
                sp::register_builtin_simproc(decl, keys, proc)
            }
        }
        BuiltinData::SimprocAttr {
            seval,
            post,
            dsimproc,
            boxed,
            arity,
        } => {
            use lean_calls::lean::meta::tactic::simp::simproc as sp;
            use lean_types::init::core::{Sum, SumApi as _};
            if checking {
                return Ok(());
            }
            let f = shared(lean_obj::builtin::decl_closure(boxed, *arity)).into_obj();
            let proc = shared(if *dsimproc { Sum::inr(f) } else { Sum::inl(f) });
            if *seval {
                sp::add_s_evalproc_builtin_attr(decl, *post, proc)
            } else {
                sp::add_simproc_builtin_attr(decl, *post, proc)
            }
        }
        BuiltinData::CbvSimprocDecl { keys, boxed, arity } => {
            use lean_calls::lean::meta::tactic::cbv::cbv_simproc as cbv;
            let keys = simproc_keys(keys);
            if checking {
                let decls = cbv::BUILTIN_CBV_SIMPROC_DECLS_REF.get();
                let original = registered_simproc_keys(decls, &decl);
                let ours = keys.clone().into_obj();
                let what = "cbv simproc keys";
                lean_obj::builtin::check(e.module, e.decl, what, original.as_ref(), &ours);
                return Ok(());
            }
            let proc = shared(lean_obj::builtin::decl_closure(boxed, *arity)).into_obj();
            cbv::register_builtin_cbv_simproc(decl, keys, proc)
        }
        BuiltinData::CbvSimprocAttr {
            phase,
            boxed,
            arity,
        } => {
            if checking {
                return Ok(());
            }
            let proc = shared(lean_obj::builtin::decl_closure(boxed, *arity)).into_obj();
            lean_calls::lean::meta::tactic::cbv::cbv_simproc::add_cbv_simproc_builtin_attr(
                decl, *phase, proc,
            )
        }
        BuiltinData::GrindPropagator {
            up,
            key,
            boxed,
            arity,
        } => {
            use lean_calls::lean::meta::tactic::grind::propagator_attr as pa;
            // Lean's key is the function symbol the propagator handles, not its own name.
            let key = shared(name(key));
            if checking {
                // The original registered first: its map (`BuiltinPropagators`' `up` or `down`)
                // must hold the key.
                let found = registered_propagators(*up, &key);
                if found.is_none() {
                    let what = "grind propagator key";
                    lean_obj::builtin::check(e.module, e.decl, what, None, key.as_obj());
                }
                return Ok(());
            }
            let proc = shared(lean_obj::builtin::decl_closure(boxed, *arity)).into_obj();
            if *up {
                pa::register_builtin_upward_propagator(key, proc)
            } else {
                pa::register_builtin_downward_propagator(key, proc)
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
            // Registered in check mode too: a module's `init!` step runs the original's registration
            // first only for the doc string and declaration-range kinds, not for an attribute's own
            // registration (`Declare`), so nothing else adds the parser to its category.
            let cat = shared(name(category));
            let prio = lean_obj::Nat::from_u64(u64::from(*prio));
            if *leading {
                lean_calls::lean::parser::extension::add_builtin_leading_parser(cat, decl, p, prio)
            } else {
                lean_calls::lean::parser::extension::add_builtin_trailing_parser(cat, decl, p, prio)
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
                    lean_calls::lean::elab::term::add_builtin_incremental_elab(n(0))
                }
                "Lean.Linter.MissingDocs.addBuiltinHandler" => {
                    lean_calls::lean::linter::missing_docs::add_builtin_handler(
                        n(0),
                        lean_obj::Value::from_obj(value()),
                    )
                }
                "Lean.Server.addBuiltinCodeActionProvider" => {
                    lean_calls::lean::server::code_actions::basic::add_builtin_code_action_provider(
                        n(0),
                        lean_obj::Value::from_obj(value()),
                    )
                }
                "Lean.Doc.addBuiltinCodeSuggester" => {
                    slean_version::if_else_ge_4_36!({
                        lean_calls::lean::elab::doc_string::add_builtin_code_suggester(
                            n(0),
                            lean_obj::Value::from_obj(value()),
                        )
                    } else {
                        Ok(lean_obj::Obj::boxed(0))
                    })
                }
                "Lean.Doc.addBuiltinCodeBlockSuggester" => {
                    slean_version::if_else_ge_4_36!({
                        lean_calls::lean::elab::doc_string::add_builtin_code_block_suggester(
                            n(0),
                            lean_obj::Value::from_obj(value()),
                        )
                    } else {
                        Ok(lean_obj::Obj::boxed(0))
                    })
                }
                "Lean.Doc.addBuiltinRoleExpander" => {
                    slean_version::if_else_ge_4_36!({
                        lean_calls::lean::elab::doc_string::add_builtin_role_expander(
                            n(0),
                            n(1),
                            lean_obj::Value::from_obj(value()),
                        )
                    } else {
                        Ok(lean_obj::Obj::boxed(0))
                    })
                }
                "Lean.Doc.addBuiltinCodeBlockExpander" => {
                    slean_version::if_else_ge_4_36!({
                        lean_calls::lean::elab::doc_string::add_builtin_code_block_expander(
                            n(0),
                            n(1),
                            lean_obj::Value::from_obj(value()),
                        )
                    } else {
                        Ok(lean_obj::Obj::boxed(0))
                    })
                }
                "Lean.Doc.addBuiltinDirectiveExpander" => {
                    slean_version::if_else_ge_4_36!({
                        lean_calls::lean::elab::doc_string::add_builtin_directive_expander(
                            n(0),
                            n(1),
                            lean_obj::Value::from_obj(value()),
                        )
                    } else {
                        Ok(lean_obj::Obj::boxed(0))
                    })
                }
                "Lean.Doc.addBuiltinCommandExpander" => {
                    slean_version::if_else_ge_4_36!({
                        lean_calls::lean::elab::doc_string::add_builtin_command_expander(
                            n(0),
                            n(1),
                            lean_obj::Value::from_obj(value()),
                        )
                    } else {
                        Ok(lean_obj::Obj::boxed(0))
                    })
                }
                "Lean.Widget.addBuiltinModule" => {
                    lean_calls::lean::widget::user_widget::add_builtin_module(
                        n(0),
                        lean_obj::Value::from_obj(value()),
                    )
                }
                other => {
                    eprintln!("slean: {}: no builtin registrar {other}", e.decl);
                    std::process::abort();
                }
            }
        }
    };
    r.map(|_| ()).map_err(|e| e.into_obj())
}
