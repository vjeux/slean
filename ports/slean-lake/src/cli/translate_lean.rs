//! Port of Lake's `Lake.CLI.Translate.Lean` (`src/lake/Lake/CLI/Translate/Lean.lean`): a
//! declarative Lake configuration as `lakefile.lean` syntax. Every quotation here runs under
//! `Unhygienic.run` with no reference, so its syntax has no source info and its identifiers no
//! macro scopes. The `mkDeclFields` functions `gen_lean_encoders%` generates are generated
//! (`gen/encoders.rs`, spec 016); the `ToLean` and `ToLean?` instances they read by symbol
//! are the compiled closures (at the end of this file), and the functions generic over those
//! instances run as their `_redArg` forms, translated from their IR (spec 016). Lake code is
//! not under a heartbeat budget.

#![forbid(unsafe_code)]

use crate::dsl::quote;
use lean_obj::{LArray, LString, Nat, Obj, Value};
use lean_types::init::prelude::{Name, Syntax, SyntaxApi, TSyntax};
use slean_base::names::NameLit;

type NameSet = lean_types::lean_std::data::tree_set::basic::TreeSet<Name>;
type LeanOptionValue = lean_types::lean::util::lean_options::LeanOptionValue;
type LeanOption = lean_types::lean::util::lean_options::LeanOption;

fn ts(s: Syntax) -> TSyntax {
    TSyntax::from_obj(s.into_obj())
}

fn none_info() -> lean_types::init::prelude::SourceInfo {
    quote::none_info()
}

/// A node with no info.
fn node(kind: NameLit, args: Vec<Syntax>) -> Syntax {
    Syntax::node(
        none_info(),
        slean_lean::data::names::of(kind),
        LArray::from_vec(args),
    )
}

/// An atom with no info.
fn atom(s: &str) -> Syntax {
    Syntax::atom(none_info(), LString::new(s))
}

/// `mkIdent n`.
fn mk_ident(n: Name) -> Syntax {
    Syntax::from_obj(slean_init::core_data::init::meta::defs::mk_ident(n).into_obj())
}

/// `mkCIdent c`.
fn mk_c_ident(c: NameLit) -> Syntax {
    Syntax::from_obj(
        slean_init::core_data::init::meta::defs::mk_c_ident_from(
            &quote::missing(),
            slean_lean::data::names::of(c),
            false,
        )
        .into_obj(),
    )
}

/// `Syntax.mkStrLit s` with no info.
fn str_lit(s: LString) -> Syntax {
    Syntax::from_obj(
        slean_init::core_data::init::meta::defs::syntax_mk_str_lit(s, none_info()).into_obj(),
    )
}

/// `quote n` of a name: `` `n `` when its parts need no escaping (`Init`'s
/// `getEscapedNameParts?`), else the `Name.mkStr…` term.
fn quote_name(n: Name) -> Syntax {
    slean_init::core_data::init::meta::defs::quote_name(&n)
}

/// `_private.Lake.CLI.Translate.Lean.0.Lake.addDeclFieldCore name val fs`: `fs` with
/// `$(mkIdent name) := $val`.
#[lean_obj::lean_export("_private.Lake.CLI.Translate.Lean.0.Lake.addDeclFieldCore")]
pub fn add_decl_field_core(n: Name, val: TSyntax, fs: LArray<TSyntax>) -> LArray<TSyntax> {
    let field = node(
        name!("Lake.DSL.declField"),
        vec![mk_ident(n), atom(":="), Syntax::from_obj(val.into_obj())],
    );
    fs.push(ts(field))
}

/// `_private.Lake.CLI.Translate.Lean.0.Lake.mkDeclValWhere? fields`: `where $fields*`, none
/// without fields.
#[lean_obj::lean_export("_private.Lake.CLI.Translate.Lean.0.Lake.mkDeclValWhere?", boxed)]
pub fn mk_decl_val_where_q(fields: &LArray<TSyntax>) -> lean_types::Option<TSyntax> {
    use lean_types::containers::OptionApi;
    if fields.is_empty() {
        return lean_types::Option::none();
    }
    let elems: Vec<Syntax> = fields
        .iter()
        .map(|f| Syntax::cast_ref(f.as_obj()).clone())
        .collect();
    let fields = node(
        name!("Lean.Parser.Term.structInstFields"),
        vec![node(name!("null"), quote::sep_array("", &elems))],
    );
    lean_types::Option::some(ts(node(
        name!("Lake.DSL.declValWhere"),
        vec![atom("where"), fields, node(name!("null"), vec![])],
    )))
}

/// `_private.Lake.CLI.Translate.Lean.0.Lake.BuildType.toLean`: the build type's constant.
#[lean_obj::lean_export("_private.Lake.CLI.Translate.Lean.0.Lake.BuildType.toLean", boxed)]
pub fn build_type_to_lean(t: u8) -> TSyntax {
    ts(mk_c_ident(match t {
        0 => name!("Lake.BuildType.debug"),
        1 => name!("Lake.BuildType.relWithDebInfo"),
        2 => name!("Lake.BuildType.minSizeRel"),
        _ => name!("Lake.BuildType.release"),
    }))
}

/// `_private.Lake.CLI.Translate.Lean.0.Lake.Backend.toLean`: the backend's constant.
#[lean_obj::lean_export("_private.Lake.CLI.Translate.Lean.0.Lake.Backend.toLean", boxed)]
pub fn backend_to_lean(b: u8) -> TSyntax {
    ts(mk_c_ident(match b {
        0 => name!("Lake.Backend.c"),
        1 => name!("Lake.Backend.llvm"),
        _ => name!("Lake.Backend.default"),
    }))
}

/// `_private.Lake.CLI.Translate.Lean.0.Lake.quoteLeanOptionValue`: the string, `true`/`false` or
/// number.
#[lean_obj::lean_export("_private.Lake.CLI.Translate.Lean.0.Lake.quoteLeanOptionValue")]
pub fn quote_lean_option_value(v: LeanOptionValue) -> TSyntax {
    let v = v.into_obj();
    let c = v.ctor().expect("a LeanOptionValue");
    ts(match c.tag() {
        0 => str_lit(LString::cast_ref(c.field(0)).clone()),
        1 => mk_ident(slean_lean::data::names::of(if c.u8(0) != 0 {
            name!("true")
        } else {
            name!("false")
        })),
        _ => Syntax::from_obj(
            slean_init::core_data::init::meta::defs::syntax_mk_num_lit(
                LString::new(&Nat::cast_ref(c.field(0)).to_string()),
                none_info(),
            )
            .into_obj(),
        ),
    })
}

/// `_private.Lake.CLI.Translate.Lean.0.Lake.quoteLeanOption opt`: `⟨name, value⟩`.
#[lean_obj::lean_export("_private.Lake.CLI.Translate.Lean.0.Lake.quoteLeanOption")]
pub fn quote_lean_option(opt: LeanOption) -> TSyntax {
    let opt = opt.into_obj();
    let c = opt.ctor().expect("a LeanOption");
    let n = quote_name(Name::cast_ref(c.field(0)).clone());
    let v = Syntax::from_obj(
        quote_lean_option_value(LeanOptionValue::cast_ref(c.field(1)).clone()).into_obj(),
    );
    ts(node(
        name!("Lean.Parser.Term.anonymousCtor"),
        vec![
            atom("⟨"),
            node(name!("null"), vec![n, atom(","), v]),
            atom("⟩"),
        ],
    ))
}

/// `_private.Lake.CLI.Translate.Lean.0.Lake.LeanVer.toLean v`: `v!"…"`.
#[lean_obj::lean_export("_private.Lake.CLI.Translate.Lean.0.Lake.LeanVer.toLean")]
pub fn lean_ver_to_lean(v: Obj) -> TSyntax {
    let s = crate::util::version::std_ver_to_string(v);
    let quoted = slean_init::core_data::init::data::repr::string_quote(s);
    let lit = Syntax::from_obj(
        slean_init::core_data::init::meta::defs::syntax_mk_lit(
            lean_name!("interpolatedStrLitKind"),
            quoted,
            none_info(),
        )
        .into_obj(),
    );
    let interp = quote::mk_node(&lean_name!("interpolatedStrKind"), vec![lit]);
    ts(node(name!("Lake.DSL.verLit"), vec![atom("v!"), interp]))
}

/// `_private.Lake.CLI.Translate.Lean.0.Lake.getEscapedNameParts? acc n`: the escaped string
/// parts of `n` before `acc`, none for an anonymous or numeric name.
#[lean_obj::lean_export("_private.Lake.CLI.Translate.Lean.0.Lake.getEscapedNameParts?")]
pub fn get_escaped_name_parts_q(
    acc: lean_types::List<LString>,
    n: Name,
) -> lean_types::Option<lean_types::List<LString>> {
    slean_init::core_data::init::meta::defs::get_escaped_name_parts_q(acc, n)
}

/// `_private.Lake.CLI.Translate.Lean.0.Lake.mkNameLit? n`: `` `n `` when its parts need no
/// escaping beyond `«»`.
#[lean_obj::lean_export("_private.Lake.CLI.Translate.Lean.0.Lake.mkNameLit?")]
pub fn mk_name_lit_q(n: Name) -> lean_types::Option<TSyntax> {
    use lean_types::containers::OptionApi;
    lean_types::Option::from_option(slean_init::core_data::init::meta::defs::name_literal(&n))
}

/// The syntax kind of Lake's glob notation `op` (`".+"` or `".*"`): Lake.Config.Glob's
/// `scoped macro:max n:name noWs ".+" : term` names it `Lake.«term__.+»`, one component after
/// `Lake` (a dotted string would split it into `Lake.term__.«+»`, a kind with no formatter).
fn glob_kind(op: &str) -> Name {
    use lean_types::init::prelude::NameApi;
    Name::str(lean_name!("Lake"), LString::new(&glob_notation(op)))
}

/// [`glob_kind`]'s last part.
fn glob_notation(op: &str) -> String {
    format!("term__{op}")
}

/// `_private.Lake.CLI.Translate.Lean.0.Lake.Glob.toLean`: `` `Mod ``, `` `Mod.+ ``,
/// `` `Mod.* `` (or `Glob.submodules`/`Glob.andSubmodules` of the quoted name).
#[lean_obj::lean_export("_private.Lake.CLI.Translate.Lean.0.Lake.Glob.toLean")]
pub fn glob_to_lean(g: Obj) -> TSyntax {
    use lean_types::containers::OptionApi;
    let c = g.ctor().expect("a Glob");
    let n = Name::cast_ref(c.field(0)).clone();
    let (op, ctor) = match c.tag() {
        0 => return ts(quote_name(n)),
        1 => (".+", name!("Lake.Glob.submodules")),
        _ => (".*", name!("Lake.Glob.andSubmodules")),
    };
    let kind = glob_kind(op);
    match mk_name_lit_q(n.clone()).get() {
        Some(lit) => ts(Syntax::node(
            none_info(),
            kind,
            LArray::from_vec(vec![
                Syntax::cast_ref(lit.as_obj()).clone(),
                node(name!("group"), vec![]),
                atom(op),
            ]),
        )),
        None => ts(crate::dsl::package::mk_c_app(ctor, vec![quote_name(n)])),
    }
}

/// `.$(mkIdent n) $a`: the dot-identifier `n` applied to `a`.
fn dot_app(n: NameLit, a: Syntax) -> Syntax {
    let dot = node(
        name!("Lean.Parser.Term.dotIdent"),
        vec![atom("."), mk_ident(slean_lean::data::names::of(n))],
    );
    node(
        name!("Lean.Parser.Term.app"),
        vec![dot, node(name!("null"), vec![a])],
    )
}

/// `#[$xs,*]`.
fn array_lit(xs: Vec<Syntax>) -> Syntax {
    node(
        name!("«term#[_,]»"),
        vec![
            atom("#["),
            node(name!("null"), quote::sep_array(",", &xs)),
            atom("]"),
        ],
    )
}

/// `_private.Lake.CLI.Translate.Lean.0.Lake.StrPatDescr.toLean`: `∅`, `#["…", …]`,
/// `.startsWith "…"` or `.endsWith "…"`.
#[lean_obj::lean_export("_private.Lake.CLI.Translate.Lean.0.Lake.StrPatDescr.toLean")]
pub fn str_pat_descr_to_lean(p: Obj) -> TSyntax {
    let c = p.ctor().expect("a StrPatDescr");
    match c.tag() {
        0 => {
            let xs = LArray::<LString>::cast_ref(c.field(0));
            if xs.is_empty() {
                ts(node(name!("«term∅»"), vec![atom("∅")]))
            } else {
                ts(array_lit(xs.iter().map(|s| str_lit(s.clone())).collect()))
            }
        }
        1 => ts(dot_app(
            name!("startsWith"),
            str_lit(LString::cast_ref(c.field(0)).clone()),
        )),
        _ => ts(dot_app(
            name!("endsWith"),
            str_lit(LString::cast_ref(c.field(0)).clone()),
        )),
    }
}

/// `_private.Lake.CLI.Translate.Lean.0.Lake.PartialBuildKey.toLean.mkSuffixes facets`: `:f` for
/// each facet.
#[lean_obj::lean_export(
    "_private.Lake.CLI.Translate.Lean.0.Lake.PartialBuildKey.toLean.mkSuffixes"
)]
pub fn partial_build_key_to_lean_mk_suffixes(facets: lean_types::List<Name>) -> LArray<TSyntax> {
    use lean_types::ListApi;
    LArray::from_vec(
        facets
            .iter()
            .map(|f| {
                ts(node(
                    name!("Lake.DSL.facetSuffix"),
                    vec![atom(":"), mk_ident(f.clone())],
                ))
            })
            .collect(),
    )
}

/// `_private.Lake.CLI.Translate.Lean.0.Lake.PartialBuildKey.toLean.go k fs`: the key literal of
/// `k` with the facets `fs`.
#[lean_obj::lean_export("_private.Lake.CLI.Translate.Lean.0.Lake.PartialBuildKey.toLean.go")]
pub fn partial_build_key_to_lean_go(k: Obj, fs: lean_types::List<Name>) -> TSyntax {
    use lean_types::ListApi;
    let c = k.ctor().expect("a BuildKey");
    let nm = |i: usize| Name::cast_ref(c.field(i)).clone();
    let suffixes = |fs: lean_types::List<Name>| {
        node(
            name!("null"),
            partial_build_key_to_lean_mk_suffixes(fs)
                .iter()
                .map(|s| Syntax::cast_ref(s.as_obj()).clone())
                .collect(),
        )
    };
    let is_anon = |n: &Name| n.as_obj().unbox() == Some(0);
    // `` `+$mod$suffixes* ``
    let module_lit = |m: Name, fs| {
        node(
            name!("Lake.DSL.moduleTargetKeyLit"),
            vec![atom("`+"), mk_ident(m), suffixes(fs)],
        )
    };
    let package_lit = |p: Name, tgt: Vec<Syntax>, fs| {
        let pkg = if is_anon(&p) {
            node(name!("null"), vec![])
        } else {
            node(name!("null"), vec![mk_ident(p)])
        };
        node(
            name!("Lake.DSL.packageTargetKeyLit"),
            vec![atom("`@"), pkg, node(name!("null"), tgt), suffixes(fs)],
        )
    };
    let stx = match c.tag() {
        // `module n`
        0 => module_lit(nm(0), fs),
        // `package n`
        1 => package_lit(nm(0), vec![], fs),
        // `packageModule p m`
        2 => {
            let (p, m) = (nm(0), nm(1));
            if is_anon(&p) {
                module_lit(m, fs)
            } else {
                let tgt = node(
                    name!("Lake.DSL.packageTargetLit"),
                    vec![node(name!("null"), vec![atom("+")]), mk_ident(m)],
                );
                package_lit(p, vec![atom("/"), tgt], fs)
            }
        }
        // `packageTarget p t`
        3 => {
            let (p, t) = (nm(0), nm(1));
            let tgt = node(
                name!("Lake.DSL.packageTargetLit"),
                vec![node(name!("null"), vec![]), mk_ident(t)],
            );
            package_lit(p, vec![atom("/"), tgt], fs)
        }
        // `facet k f`
        _ => {
            let f = nm(1);
            return partial_build_key_to_lean_go(c.field(0).clone(), lean_types::List::cons(f, fs));
        }
    };
    ts(stx)
}

/// `_private.Lake.CLI.Translate.Lean.0.Lake.PartialBuildKey.toLean k`: the key's literal.
#[lean_obj::lean_export("_private.Lake.CLI.Translate.Lean.0.Lake.PartialBuildKey.toLean")]
pub fn partial_build_key_to_lean(k: Obj) -> TSyntax {
    use lean_types::ListApi;
    partial_build_key_to_lean_go(k, lean_types::List::nil())
}

/// `quoteSingleton? name a` with `a` already encoded: `.$(mkIdent name) $a`.
fn quote_singleton(n: NameLit, a: Option<Syntax>) -> Option<Syntax> {
    a.map(|a| dot_app(n, a))
}

/// `PatternDescr.toLean?` of a string pattern description (`ToLean? StrPatDescr` at the leaves).
fn str_pattern_descr_to_lean(p: &Obj) -> Option<Syntax> {
    let c = p.ctor().expect("a PatternDescr");
    match c.tag() {
        0 => quote_singleton(name!("not"), str_pattern_to_lean(c.field(0))),
        1 => quote_singleton(name!("all"), str_pattern_array_to_lean(c.field(0))),
        2 => quote_singleton(name!("any"), str_pattern_array_to_lean(c.field(0))),
        _ => Some(Syntax::from_obj(
            str_pat_descr_to_lean(c.field(0).clone()).into_obj(),
        )),
    }
}

/// `toLean?` of an array of string patterns (`quoteArray?`).
fn str_pattern_array_to_lean(xs: &Obj) -> Option<Syntax> {
    let xs = LArray::<Obj>::cast_ref(xs);
    let vs: Option<Vec<Syntax>> = xs.iter().map(str_pattern_to_lean).collect();
    vs.map(array_lit)
}

/// `Pattern.toLean?` of a string pattern: its description (anonymous), none (`default`), or
/// `.name` for a named pattern.
fn str_pattern_to_lean(p: &Obj) -> Option<Syntax> {
    use lean_types::containers::OptionApi;
    let c = p.ctor().expect("a Pattern");
    let n = Name::cast_ref(c.field(1));
    if n.as_obj().unbox() == Some(0) {
        return lean_types::Option::<Obj>::cast_ref(c.field(2))
            .get()
            .and_then(str_pattern_descr_to_lean);
    }
    if *n == lean_name!("default") {
        return None;
    }
    Some(node(
        name!("Lean.Parser.Term.dotIdent"),
        vec![atom("."), mk_ident(n.clone())],
    ))
}

/// `_private.Lake.CLI.Translate.Lean.0.Lake.PathPatDescr.toLean?`: `.path $p`, `.extension $p`
/// or `.fileName $p` of the string pattern, none when it has no encoding.
#[lean_obj::lean_export("_private.Lake.CLI.Translate.Lean.0.Lake.PathPatDescr.toLean?")]
pub fn path_pat_descr_to_lean_q(p: Obj) -> lean_types::Option<TSyntax> {
    use lean_types::containers::OptionApi;
    let c = p.ctor().expect("a PathPatDescr");
    let n = match c.tag() {
        0 => name!("path"),
        1 => name!("extension"),
        _ => name!("fileName"),
    };
    match quote_singleton(n, str_pattern_to_lean(c.field(0))) {
        Some(s) => lean_types::Option::some(ts(s)),
        None => lean_types::Option::none(),
    }
}

/// `_private.Lake.CLI.Translate.Lean.0.Lake.Dependency.mkRequire cfg`:
/// `require $[$scope? /]? $name $[@ $ver?]? $[from $src?]? $[with $opts?]?`.
#[lean_obj::lean_export("_private.Lake.CLI.Translate.Lean.0.Lake.Dependency.mkRequire")]
pub fn dependency_mk_require(cfg: Obj) -> TSyntax {
    use lean_types::containers::OptionApi;
    let c = cfg.ctor().expect("a Dependency");
    let s = |o: &Obj| str_lit(LString::cast_ref(o).clone());
    let opt = |o: &Obj| lean_types::Option::<Obj>::cast_ref(o).get().cloned();
    let empty = || node(name!("null"), vec![]);
    // `src?`: the source as `fromSource` syntax.
    let src = opt(c.field(3)).map(|src| {
        let sc = src.ctor().expect("a DependencySrc");
        let inner = if sc.tag() == 0 {
            // `.path dir copy`
            let copy = if sc.u8(0) != 0 {
                node(name!("null"), vec![atom("copy")])
            } else {
                empty()
            };
            node(name!("Lake.DSL.fromPath"), vec![copy, s(sc.field(0))])
        } else {
            // `.git url rev? subDir?`
            let part = |sep: &str, o: &Obj| match opt(o) {
                Some(v) => node(name!("null"), vec![atom(sep), s(&v)]),
                None => empty(),
            };
            node(
                name!("Lake.DSL.fromGit"),
                vec![
                    atom("git"),
                    s(sc.field(0)),
                    part("@", sc.field(1)),
                    part("/", sc.field(2)),
                ],
            )
        };
        node(name!("Lake.DSL.fromSource"), vec![inner])
    });
    // `ver?`
    let git_ver = |rev: &Obj| {
        node(
            name!("Lake.DSL.verSpec"),
            vec![node(name!("null"), vec![atom("git")]), s(rev)],
        )
    };
    let version = c.field(2);
    let ver = match version.ctor() {
        None => None,
        Some(v) if v.tag() == 1 => {
            let rev = v.field(0);
            // The revision a Git source already names derives the version.
            let derived = opt(c.field(3)).is_some_and(|src| {
                let sc = src.ctor().expect("a DependencySrc");
                sc.tag() == 1
                    && opt(sc.field(1)).is_some_and(|g| {
                        LString::cast_ref(&g).as_bytes() == LString::cast_ref(rev).as_bytes()
                    })
            });
            if derived { None } else { Some(git_ver(rev)) }
        }
        Some(v) => {
            // `.ver ver`: `ver.toString`, the range's string.
            let range = v.field(0);
            let text = range.ctor().expect("a VerRange").field(0);
            Some(node(name!("Lake.DSL.verSpec"), vec![empty(), s(text)]))
        }
    };
    let scope = LString::cast_ref(c.field(1));
    let scope = (!scope.as_str().is_empty()).then(|| str_lit(scope.clone()));
    // `opts?`: `NameMap.empty |>.insert opt val …`
    let opts_map = c.field(4);
    let opts = (!crate::cli::translate_lean::name_map_is_empty(opts_map)).then(|| {
        let q = crate::dsl::quote::Quot::unhygienic();
        let insert = q.ident(
            "insert",
            &lean_name!("insert"),
            quote::decl(name!("Insert.insert")),
        );
        let mut stx = mk_c_ident(name!("Lake.NameMap.empty"));
        for (k, v) in name_map_entries(opts_map) {
            stx = node(
                name!("Lean.Parser.Term.pipeProj"),
                vec![
                    stx,
                    atom("|>."),
                    insert.clone(),
                    node(name!("null"), vec![]),
                    node(
                        name!("null"),
                        vec![quote_name(Name::cast_ref(&k).clone()), s(&v)],
                    ),
                ],
            );
        }
        stx
    });
    let clause = |kind: NameLit, kw: &str, x: Option<Syntax>| match x {
        Some(x) => node(name!("null"), vec![node(kind, vec![atom(kw), x])]),
        None => empty(),
    };
    let scope_part = match scope {
        Some(sc) => node(name!("null"), vec![sc, atom("/")]),
        None => empty(),
    };
    let dep_name = node(
        name!("Lake.DSL.depName"),
        vec![
            scope_part,
            node(
                name!("Lake.DSL.identOrStr"),
                vec![mk_ident(Name::cast_ref(c.field(0)).clone())],
            ),
        ],
    );
    let spec = node(
        name!("Lake.DSL.depSpec"),
        vec![
            dep_name,
            clause(name!("Lake.DSL.verClause"), "@", ver),
            clause(name!("Lake.DSL.fromClause"), "from", src),
            clause(name!("Lake.DSL.withClause"), "with", opts),
        ],
    );
    ts(node(
        name!("Lake.DSL.requireDecl"),
        vec![empty(), atom("require"), spec],
    ))
}

/// `_private.Lake.CLI.Translate.Lean.0.Lake.mkCacheServiceCommand name service` (new in v4.37):
/// `cache_service $(mkIdent name):ident := $defn`, `defn` a Reservoir service's
/// `.reservoirService "<apiEndpoint>"`, or an S3 service's `.downloadService "<artifactEndpoint>"
/// "<revisionEndpoint>" (hasPackageScopes := <bool>)`.
#[lean_obj::lean_export("_private.Lake.CLI.Translate.Lean.0.Lake.mkCacheServiceCommand")]
pub fn mk_cache_service_command(n: Name, service: Obj) -> TSyntax {
    use crate::config::cache as cc;
    use lean_types::ListApi;
    let q = quote::Quot::unhygienic();
    let empty = || node(name!("null"), vec![]);
    // `.f` (the quotation's identifier, nothing preresolved).
    let dot_ident = |f: NameLit| {
        node(
            name!("Lean.Parser.Term.dotIdent"),
            vec![
                atom("."),
                q.ident(f.text(), &lean_types::names::of(f), lean_types::List::nil()),
            ],
        )
    };
    let defn = if cc::cache_service_kind(&service) == 0 {
        // `.reservoir`
        node(
            name!("Lean.Parser.Term.app"),
            vec![
                dot_ident(name!("reservoirService")),
                node(
                    name!("null"),
                    vec![str_lit(cc::cache_service_api_endpoint(&service))],
                ),
            ],
        )
    } else {
        // `.s3`: `toLean hasPackageScopes` is `mkIdent` of `true` or `false`.
        let scopes = cc::cache_service_has_package_scopes(&service);
        let named = node(
            name!("Lean.Parser.Term.namedArgument"),
            vec![
                atom("("),
                q.ident(
                    "hasPackageScopes",
                    &lean_name!("hasPackageScopes"),
                    lean_types::List::nil(),
                ),
                atom(":="),
                mk_ident(if scopes {
                    lean_name!("true")
                } else {
                    lean_name!("false")
                }),
                atom(")"),
            ],
        );
        node(
            name!("Lean.Parser.Term.app"),
            vec![
                dot_ident(name!("downloadService")),
                node(
                    name!("null"),
                    vec![
                        str_lit(cc::cache_service_artifact_endpoint(&service)),
                        str_lit(cc::cache_service_revision_endpoint(&service)),
                        named,
                    ],
                ),
            ],
        )
    };
    let decl_val = node(
        name!("Lean.Parser.Command.declValSimple"),
        vec![
            atom(":="),
            defn,
            node(
                name!("Lean.Parser.Termination.suffix"),
                vec![empty(), empty()],
            ),
            empty(),
        ],
    );
    ts(node(
        name!("Lake.DSL.cacheServiceCommand"),
        vec![
            empty(),
            empty(),
            atom("cache_service"),
            node(
                name!("null"),
                vec![node(name!("Lake.DSL.identOrStr"), vec![mk_ident(n)])],
            ),
            decl_val,
        ],
    ))
}

/// Whether a `NameMap` (a `Std.TreeMap`) is empty.
fn name_map_is_empty(m: &Obj) -> bool {
    // `Std.DTreeMap.Internal.Impl.leaf` is the boxed constructor 1.
    m.ctor().is_none()
}

/// The entries of a `NameMap` in order.
fn name_map_entries(m: &Obj) -> Vec<(Obj, Obj)> {
    // `Impl.inner size k v l r`
    fn go(m: &Obj, out: &mut Vec<(Obj, Obj)>) {
        if let Some(c) = m.ctor() {
            go(c.field(3), out);
            out.push((c.field(1).clone(), c.field(2).clone()));
            go(c.field(4), out);
        }
    }
    let mut out = Vec::new();
    go(m, &mut out);
    out
}

use crate::config::encoding::{
    input_dir_config_mk_decl_fields, input_file_config_mk_decl_fields,
    lean_exe_config_mk_decl_fields, lean_lib_config_mk_decl_fields,
};

/// `optConfig` of `$[$declVal?]?`.
fn opt_config(decl_val: lean_types::Option<TSyntax>) -> Syntax {
    use lean_types::containers::OptionApi;
    let v: Vec<Syntax> = decl_val
        .get()
        .map(|d| Syntax::cast_ref(d.as_obj()).clone())
        .into_iter()
        .collect();
    node(name!("Lake.DSL.optConfig"), vec![node(name!("null"), v)])
}

/// `_private.Lake.CLI.Translate.Lean.0.Lake.PackageConfig.mkCommand n cfg`:
/// `package $n $[$declVal?]?`.
#[lean_obj::lean_export(
    "_private.Lake.CLI.Translate.Lean.0.Lake.PackageConfig.mkCommand",
    boxed,
    red_arg(x1, x2)
)]
pub fn package_config_mk_command(_p: &Name, n: Name, cfg: Obj) -> TSyntax {
    let decl_val = mk_decl_val_where_q(&package_config_mk_decl_fields(cfg, LArray::new()));
    ts(node(
        name!("Lake.DSL.packageCommand"),
        vec![
            node(name!("null"), vec![]),
            node(name!("null"), vec![]),
            atom("package"),
            node(
                name!("null"),
                vec![node(name!("Lake.DSL.identOrStr"), vec![mk_ident(n)])],
            ),
            opt_config(decl_val),
        ],
    ))
}

/// `@[default_target]`.
fn default_target_attrs() -> Syntax {
    let q = crate::dsl::quote::Quot::unhygienic();
    let id = q.ident("default_target", &lean_name!("default_target"), {
        use lean_types::ListApi;
        lean_types::List::nil()
    });
    let inst = node(
        name!("Lean.Parser.Term.attrInstance"),
        vec![
            node(
                name!("Lean.Parser.Term.attrKind"),
                vec![node(name!("null"), vec![])],
            ),
            node(
                name!("Lean.Parser.Attr.simple"),
                vec![id, node(name!("null"), vec![])],
            ),
        ],
    );
    node(
        name!("Lean.Parser.Term.attributes"),
        vec![atom("@["), node(name!("null"), vec![inst]), atom("]")],
    )
}

/// A target command: `$[$attrs?:attributes]? $kw $n $[$declVal?]?`.
fn target_command(
    kind: NameLit,
    kw: &str,
    n: Name,
    fields: LArray<TSyntax>,
    default_target: bool,
) -> TSyntax {
    let decl_val = mk_decl_val_where_q(&fields);
    let attrs = if default_target {
        vec![default_target_attrs()]
    } else {
        vec![]
    };
    ts(node(
        kind,
        vec![
            node(name!("null"), vec![]),
            node(name!("null"), attrs),
            atom(kw),
            node(
                name!("null"),
                vec![node(name!("Lake.DSL.identOrStr"), vec![mk_ident(n)])],
            ),
            opt_config(decl_val),
        ],
    ))
}

/// `_private.Lake.CLI.Translate.Lean.0.Lake.LeanLibConfig.mkCommand cfg defaultTarget`.
#[lean_obj::lean_export(
    "_private.Lake.CLI.Translate.Lean.0.Lake.LeanLibConfig.mkCommand",
    boxed
)]
pub fn lean_lib_config_mk_command(n: Name, cfg: Obj, default_target: bool) -> TSyntax {
    let fields = lean_lib_config_mk_decl_fields(n.clone(), cfg, LArray::new());
    target_command(
        name!("Lake.DSL.leanLibCommand"),
        "lean_lib",
        n,
        fields,
        default_target,
    )
}

/// `_private.Lake.CLI.Translate.Lean.0.Lake.LeanExeConfig.mkCommand cfg defaultTarget`.
#[lean_obj::lean_export(
    "_private.Lake.CLI.Translate.Lean.0.Lake.LeanExeConfig.mkCommand",
    boxed
)]
pub fn lean_exe_config_mk_command(n: Name, cfg: Obj, default_target: bool) -> TSyntax {
    let fields = lean_exe_config_mk_decl_fields(n.clone(), cfg, LArray::new());
    target_command(
        name!("Lake.DSL.leanExeCommand"),
        "lean_exe",
        n,
        fields,
        default_target,
    )
}

/// `_private.Lake.CLI.Translate.Lean.0.Lake.InputFileConfig.mkCommand cfg defaultTarget`.
#[lean_obj::lean_export(
    "_private.Lake.CLI.Translate.Lean.0.Lake.InputFileConfig.mkCommand",
    boxed
)]
pub fn input_file_config_mk_command(n: Name, cfg: Obj, default_target: bool) -> TSyntax {
    let fields = input_file_config_mk_decl_fields(n.clone(), cfg, LArray::new());
    target_command(
        name!("Lake.DSL.inputFileCommand"),
        "input_file",
        n,
        fields,
        default_target,
    )
}

/// `_private.Lake.CLI.Translate.Lean.0.Lake.InputDirConfig.mkCommand cfg defaultTarget`.
#[lean_obj::lean_export(
    "_private.Lake.CLI.Translate.Lean.0.Lake.InputDirConfig.mkCommand",
    boxed
)]
pub fn input_dir_config_mk_command(n: Name, cfg: Obj, default_target: bool) -> TSyntax {
    let fields = input_dir_config_mk_decl_fields(n.clone(), cfg, LArray::new());
    target_command(
        name!("Lake.DSL.inputDirCommand"),
        "input_dir",
        n,
        fields,
        default_target,
    )
}

/// The commands `mk` makes of the package's targets of `kind`.
fn target_commands(
    pkg: &Obj,
    default_targets: &Obj,
    kind: NameLit,
    mk: impl Fn(Name, Obj, bool) -> TSyntax,
) -> Vec<Syntax> {
    let decls = LArray::<Obj>::cast_ref(pkg.ctor().expect("a Package").field(15));
    let kind = slean_lean::data::names::of(kind);
    decls
        .iter()
        .filter_map(|t| {
            let c = t.ctor().expect("a ConfigDecl");
            if *Name::cast_ref(c.field(2)) != kind {
                return None;
            }
            let n = Name::cast_ref(c.field(1)).clone();
            let default = slean_lean::data::data::name_map::basic::name_set_contains(
                NameSet::cast_ref(default_targets),
                &n,
            );
            Some(Syntax::from_obj(
                mk(n, c.field(3).clone(), default).into_obj(),
            ))
        })
        .collect()
}

/// `_private.Lake.CLI.Translate.Lean.0.Lake.Package.mkTargetCommands pkg defaultTargets kind
/// mkCommand`: `mkCommand` of each target of `kind`, with whether it is a default target.
#[lean_obj::lean_export("_private.Lake.CLI.Translate.Lean.0.Lake.Package.mkTargetCommands")]
pub fn package_mk_target_commands(
    pkg: Obj,
    default_targets: NameSet,
    kind: Name,
    mk_command: Obj,
) -> LArray<TSyntax> {
    let decls = LArray::<Obj>::cast_ref(pkg.ctor().expect("a Package").field(15));
    let mut out = Vec::new();
    for t in decls.iter() {
        let c = t.ctor().expect("a ConfigDecl");
        if *Name::cast_ref(c.field(2)) != kind {
            continue;
        }
        let n = Name::cast_ref(c.field(1)).clone();
        let default =
            slean_lean::data::data::name_map::basic::name_set_contains(&default_targets, &n);
        let cmd = lean_obj::closure::Closure::cast_ref(&mk_command).apply3(
            n.into_obj(),
            c.field(3).clone(),
            Obj::boxed(default as usize),
        );
        out.push(TSyntax::from_obj(cmd));
    }
    LArray::from_vec(out)
}

/// `Lake.Package.mkLeanConfig pkg`: a Lean module that encodes the package's declarative
/// configuration.
#[lean_obj::lean_export("Lake.Package.mkLeanConfig")]
pub fn package_mk_lean_config(pkg: Obj) -> TSyntax {
    let c = pkg.ctor().expect("a Package");
    // `{pkg.config with testDriver := pkg.testDriver, lintDriver := pkg.lintDriver}`
    let mut pkg_config = c.field(6).copy_ctor().expect("a PackageConfig");
    {
        let mut m = pkg_config.make_mut().expect("a PackageConfig");
        m.set(13, c.field(23).clone());
        m.set(15, c.field(24).clone());
    }
    let mut default_targets = slean_lean::lean_globals::lean::data::name_map::basic::NAME_SET_EMPTY
        .get()
        .clone();
    for t in LArray::<Name>::cast_ref(c.field(17)).iter() {
        default_targets =
            slean_lean::data::data::name_map::basic::name_set_insert(default_targets, t.clone());
    }
    let default_targets = default_targets.into_obj();
    let import = node(
        name!("Lean.Parser.Module.import"),
        vec![
            node(name!("null"), vec![]),
            node(name!("null"), vec![]),
            atom("import"),
            node(name!("null"), vec![]),
            mk_ident(lean_name!("Lake")),
            node(name!("null"), vec![]),
        ],
    );
    let header = node(
        name!("Lean.Parser.Module.header"),
        vec![
            node(name!("null"), vec![]),
            node(name!("null"), vec![]),
            node(name!("null"), vec![import]),
        ],
    );
    let open = node(
        name!("Lean.Parser.Command.open"),
        vec![
            atom("open"),
            node(
                name!("Lean.Parser.Command.openSimple"),
                vec![node(
                    name!("null"),
                    vec![
                        mk_ident(lean_name!("System")),
                        mk_ident(lean_name!("Lake")),
                        mk_ident(lean_name!("DSL")),
                    ],
                )],
            ),
        ],
    );
    let mut cmds = vec![
        open,
        Syntax::from_obj(
            package_config_mk_command(
                Name::cast_ref(c.field(4)),
                Name::cast_ref(c.field(3)).clone(),
                pkg_config,
            )
            .into_obj(),
        ),
    ];
    for dep in LArray::<Obj>::cast_ref(c.field(12)).iter() {
        cmds.push(Syntax::from_obj(
            dependency_mk_require(dep.clone()).into_obj(),
        ));
    }
    // v4.37: a `cache_service` command per cache service, in the map's order (`cacheServices`,
    // the package's field 18).
    for (k, s) in name_map_entries(c.field(18)) {
        cmds.push(Syntax::from_obj(
            mk_cache_service_command(Name::cast_ref(&k).clone(), s).into_obj(),
        ));
    }
    cmds.extend(target_commands(
        &pkg,
        &default_targets,
        name!("lean_lib"),
        lean_lib_config_mk_command,
    ));
    cmds.extend(target_commands(
        &pkg,
        &default_targets,
        name!("lean_exe"),
        lean_exe_config_mk_command,
    ));
    cmds.extend(target_commands(
        &pkg,
        &default_targets,
        name!("input_file"),
        input_file_config_mk_command,
    ));
    cmds.extend(target_commands(
        &pkg,
        &default_targets,
        name!("input_dir"),
        input_dir_config_mk_command,
    ));
    ts(node(
        name!("Lean.Parser.Module.module"),
        vec![header, node(name!("null"), cmds)],
    ))
}

/// `PackageConfig.mkDeclFields cfg fs` (the generated declaration; its two leading arguments are
/// unused).
fn package_config_mk_decl_fields(cfg: Obj, fs: LArray<TSyntax>) -> LArray<TSyntax> {
    let unused = Obj::boxed(0);
    crate::config::encoding::package_config_mk_decl_fields(
        Name::cast_ref(&unused),
        Name::cast_ref(&unused),
        cfg,
        fs,
    )
}

// ----- The instances the generated `mkDeclFields` (`gen/encoders.rs`) read by symbol. Each is
// its compiled closure: over the instance's function, its lambda (translated from its IR, spec
// 016 FR53) or, for the instances over `Pattern.toLean?` and `PatternDescr.toLean?`, their
// `_redArg` forms with the instance argument (what the compiled closure, over the declaration
// with its erased type arguments fixed, calls).

lean_obj::import! {
    pap fn beq_file_path_lam() -> lean_obj::closure::Closure = "l___private_Lake_CLI_Translate_Lean_0__Lake_instBEqFilePath__lake___lam__0___boxed" / 2;
    pap fn to_lean_array_lam_0(inst: Obj) -> lean_obj::closure::Closure = "l___private_Lake_CLI_Translate_Lean_0__Lake_instToLeanArrayMkStr1___redArg___lam__0" / 2;
    pap fn to_lean_array_lam_1(f: Obj) -> lean_obj::closure::Closure = "l___private_Lake_CLI_Translate_Lean_0__Lake_instToLeanArrayMkStr1___redArg___lam__1" / 2;
    pap fn backend_to_lean_pap() -> lean_obj::closure::Closure = "l___private_Lake_CLI_Translate_Lean_0__Lake_Backend_toLean___boxed" / 1;
    pap fn to_lean_bool_lam() -> lean_obj::closure::Closure = "l___private_Lake_CLI_Translate_Lean_0__Lake_instToLeanBoolMkStr1___lam__0___boxed" / 1;
    pap fn build_type_to_lean_pap() -> lean_obj::closure::Closure = "l___private_Lake_CLI_Translate_Lean_0__Lake_BuildType_toLean___boxed" / 1;
    pap fn to_lean_file_path_lam() -> lean_obj::closure::Closure = "l___private_Lake_CLI_Translate_Lean_0__Lake_instToLeanFilePathMkStr1___lam__0" / 1;
    pap fn glob_to_lean_pap() -> lean_obj::closure::Closure = "l___private_Lake_CLI_Translate_Lean_0__Lake_Glob_toLean" / 1;
    pap fn quote_lean_option_pap() -> lean_obj::closure::Closure = "l___private_Lake_CLI_Translate_Lean_0__Lake_quoteLeanOption" / 1;
    pap fn lean_ver_to_lean_pap() -> lean_obj::closure::Closure = "l___private_Lake_CLI_Translate_Lean_0__Lake_LeanVer_toLean" / 1;
    pap fn partial_build_key_to_lean_pap() -> lean_obj::closure::Closure = "l___private_Lake_CLI_Translate_Lean_0__Lake_PartialBuildKey_toLean" / 1;
    pap fn str_pat_descr_to_lean_pap() -> lean_obj::closure::Closure = "l___private_Lake_CLI_Translate_Lean_0__Lake_StrPatDescr_toLean" / 1;
    pap fn to_lean_target_lam() -> lean_obj::closure::Closure = "l___private_Lake_CLI_Translate_Lean_0__Lake_instToLeanTargetMkStr1___redArg___lam__0" / 1;
    pap fn to_lean_q_of_to_lean_lam(inst: Obj) -> lean_obj::closure::Closure = "l___private_Lake_CLI_Translate_Lean_0__Lake_instToLean_x3fOfToLeanMkStr1___redArg___lam__0" / 2;
    pap fn path_pat_descr_to_lean_q_pap() -> lean_obj::closure::Closure = "l___private_Lake_CLI_Translate_Lean_0__Lake_PathPatDescr_toLean_x3f" / 1;
    pap fn pattern_descr_to_lean_q_pap(inst: Obj) -> lean_obj::closure::Closure = "l___private_Lake_CLI_Translate_Lean_0__Lake_PatternDescr_toLean_x3f___redArg" / 2;
    pap fn pattern_to_lean_q_pap(inst: Obj) -> lean_obj::closure::Closure = "l___private_Lake_CLI_Translate_Lean_0__Lake_Pattern_toLean_x3f___redArg" / 2;
}

/// `instBEqFilePath_lake` (the local `BEq FilePath`: `a.normalize == b.normalize`).
#[lean_obj::lean_export(
    "_private.Lake.CLI.Translate.Lean.0.Lake.instBEqFilePath_lake",
    module = "Lake.CLI.Translate.Lean"
)]
pub fn inst_beq_file_path() -> Obj {
    beq_file_path_lam().into_obj()
}

/// `instToLeanArrayMkStr1` (`toLean xs := `(#[$(xs.map toLean),*])`), over the element's.
#[lean_obj::lean_export("_private.Lake.CLI.Translate.Lean.0.Lake.instToLeanArrayMkStr1", erased = [0], red_arg(x1))]
pub fn inst_to_lean_array(inst: Obj) -> Obj {
    to_lean_array_lam_1(to_lean_array_lam_0(inst).into_obj()).into_obj()
}

/// `instToLeanBackendMkStr1` (`⟨Backend.toLean⟩`).
#[lean_obj::lean_export(
    "_private.Lake.CLI.Translate.Lean.0.Lake.instToLeanBackendMkStr1",
    module = "Lake.CLI.Translate.Lean"
)]
pub fn inst_to_lean_backend() -> Obj {
    backend_to_lean_pap().into_obj()
}

/// `instToLeanBoolMkStr1` (`mkIdent` of `true` or `false`).
#[lean_obj::lean_export(
    "_private.Lake.CLI.Translate.Lean.0.Lake.instToLeanBoolMkStr1",
    module = "Lake.CLI.Translate.Lean"
)]
pub fn inst_to_lean_bool() -> Obj {
    to_lean_bool_lam().into_obj()
}

/// `instToLeanBuildTypeMkStr1` (`⟨BuildType.toLean⟩`).
#[lean_obj::lean_export(
    "_private.Lake.CLI.Translate.Lean.0.Lake.instToLeanBuildTypeMkStr1",
    module = "Lake.CLI.Translate.Lean"
)]
pub fn inst_to_lean_build_type() -> Obj {
    build_type_to_lean_pap().into_obj()
}

/// `instToLeanFilePathMkStr1` (`toLean path.toString`).
#[lean_obj::lean_export(
    "_private.Lake.CLI.Translate.Lean.0.Lake.instToLeanFilePathMkStr1",
    module = "Lake.CLI.Translate.Lean"
)]
pub fn inst_to_lean_file_path() -> Obj {
    to_lean_file_path_lam().into_obj()
}

/// `instToLeanGlobMkStr1` (`⟨Glob.toLean⟩`).
#[lean_obj::lean_export(
    "_private.Lake.CLI.Translate.Lean.0.Lake.instToLeanGlobMkStr1",
    module = "Lake.CLI.Translate.Lean"
)]
pub fn inst_to_lean_glob() -> Obj {
    glob_to_lean_pap().into_obj()
}

/// `instToLeanLeanOptionMkStr1` (`⟨quoteLeanOption⟩`).
#[lean_obj::lean_export(
    "_private.Lake.CLI.Translate.Lean.0.Lake.instToLeanLeanOptionMkStr1",
    module = "Lake.CLI.Translate.Lean"
)]
pub fn inst_to_lean_lean_option() -> Obj {
    quote_lean_option_pap().into_obj()
}

/// `instToLeanLeanVerMkStr1` (`⟨LeanVer.toLean⟩`).
#[lean_obj::lean_export(
    "_private.Lake.CLI.Translate.Lean.0.Lake.instToLeanLeanVerMkStr1",
    module = "Lake.CLI.Translate.Lean"
)]
pub fn inst_to_lean_lean_ver() -> Obj {
    lean_ver_to_lean_pap().into_obj()
}

/// `instToLeanOfQuote` (`toLean := quote`): the `Quote` instance itself.
#[lean_obj::lean_export("_private.Lake.CLI.Translate.Lean.0.Lake.instToLeanOfQuote", erased = [0], boxed, red_arg(x2 borrowed), red_arg_boxed)]
pub fn inst_to_lean_of_quote(_k: &Name, inst: &lean_types::init::meta::defs::Quote<Obj>) -> Obj {
    inst.as_obj().clone()
}

/// `instToLeanPartialBuildKeyMkStr1` (`⟨PartialBuildKey.toLean⟩`).
#[lean_obj::lean_export(
    "_private.Lake.CLI.Translate.Lean.0.Lake.instToLeanPartialBuildKeyMkStr1",
    module = "Lake.CLI.Translate.Lean"
)]
pub fn inst_to_lean_partial_build_key() -> Obj {
    partial_build_key_to_lean_pap().into_obj()
}

/// `instToLeanStrPatDescrMkStr1` (`⟨StrPatDescr.toLean⟩`).
#[lean_obj::lean_export(
    "_private.Lake.CLI.Translate.Lean.0.Lake.instToLeanStrPatDescrMkStr1",
    module = "Lake.CLI.Translate.Lean"
)]
pub fn inst_to_lean_str_pat_descr() -> Obj {
    str_pat_descr_to_lean_pap().into_obj()
}

/// `instToLeanTargetMkStr1` (`⟨(·.key.toLean)⟩`).
#[lean_obj::lean_export("_private.Lake.CLI.Translate.Lean.0.Lake.instToLeanTargetMkStr1", erased = [0], red_arg(void), red_arg_boxed)]
pub fn inst_to_lean_target() -> Obj {
    to_lean_target_lam().into_obj()
}

/// `instToLean?OfToLeanMkStr1` (`toLean? a := some (toLean a)`), over the `ToLean` instance.
#[lean_obj::lean_export("_private.Lake.CLI.Translate.Lean.0.Lake.instToLean?OfToLeanMkStr1", erased = [0], red_arg(x1))]
pub fn inst_to_lean_q_of_to_lean(inst: Obj) -> Obj {
    to_lean_q_of_to_lean_lam(inst).into_obj()
}

/// `instToLean?PathPatDescr` (`⟨PathPatDescr.toLean?⟩`).
#[lean_obj::lean_export(
    "_private.Lake.CLI.Translate.Lean.0.Lake.instToLean?PathPatDescr",
    module = "Lake.CLI.Translate.Lean"
)]
pub fn inst_to_lean_q_path_pat_descr() -> Obj {
    path_pat_descr_to_lean_q_pap().into_obj()
}

/// `instToLean?PatternDescr` (`⟨PatternDescr.toLean?⟩`), over the `ToLean? β` instance.
#[lean_obj::lean_export("_private.Lake.CLI.Translate.Lean.0.Lake.instToLean?PatternDescr", erased = [0, 1], red_arg(x2))]
pub fn inst_to_lean_q_pattern_descr(inst: Obj) -> Obj {
    pattern_descr_to_lean_q_pap(inst).into_obj()
}

/// `instToLean?PatternOfPatternDescr` (`⟨Pattern.toLean?⟩`), over the description's instance.
#[lean_obj::lean_export("_private.Lake.CLI.Translate.Lean.0.Lake.instToLean?PatternOfPatternDescr", erased = [0, 1], red_arg(x2))]
pub fn inst_to_lean_q_pattern_of_pattern_descr(inst: Obj) -> Obj {
    pattern_to_lean_q_pap(inst).into_obj()
}

/// `_private.Lake.CLI.Translate.Lean.0.Lake.Pattern.toLean? p`, over the description's
/// `ToLean?` instance `inst` (a closure): the description's encoding (an anonymous pattern), none
/// (`default`), or `.name` for a named pattern (`str_pattern_to_lean`'s, generic).
#[lean_obj::lean_export("_private.Lake.CLI.Translate.Lean.0.Lake.Pattern.toLean?", erased = [0, 1], red_arg(x2, x3))]
pub fn pattern_to_lean_q(inst: Obj, p: Obj) -> lean_types::Option<TSyntax> {
    use lean_types::containers::OptionApi;
    let c = p.ctor().expect("a Pattern");
    let n = Name::cast_ref(c.field(1));
    if n.as_obj().unbox() == Some(0) {
        return match lean_types::Option::<Obj>::cast_ref(c.field(2)).get() {
            Some(d) => lean_types::Option::from_obj(
                lean_obj::closure::Closure::from_obj(inst).into_apply1(d.clone()),
            ),
            None => lean_types::Option::none(),
        };
    }
    if *n == lean_name!("default") {
        return lean_types::Option::none();
    }
    lean_types::Option::some(ts(node(
        name!("Lean.Parser.Term.dotIdent"),
        vec![atom("."), mk_ident(n.clone())],
    )))
}

// ----- The instances' closures (`_lam_0`s of the private `instToLean…` instances) and
// `PatternDescr.toLean?`, ported (spec 016) and exported for the paps above: an image's
// closure finds its function by symbol.

/// `instBEqFilePath_lake`'s `beq` (this module's and Translate/Toml.lean's alike): the paths are
/// equal once normalized.
#[lean_obj::lean_export(
    "_private.Lake.CLI.Translate.Toml.0.Lake.instBEqFilePath_lake._lam_0",
    boxed
)]
#[lean_obj::lean_export(
    "_private.Lake.CLI.Translate.Lean.0.Lake.instBEqFilePath_lake._lam_0",
    boxed
)]
pub fn beq_file_path(a: Obj, b: Obj) -> u8 {
    use lean_types::init::system::file_path::FilePath;
    let normal = |p: Obj| {
        slean_init::system::init::system::file_path::normalize(FilePath::from_obj(p)).into_obj()
    };
    let (a, b) = (normal(a), normal(b));
    (LString::cast_ref(&a).as_bytes() == LString::cast_ref(&b).as_bytes()) as u8
}

/// `instToLean?OfToLeanMkStr1`'s `toLean? a`: `some (toLean a)`.
#[lean_obj::lean_export(
    "_private.Lake.CLI.Translate.Lean.0.Lake.instToLean?OfToLeanMkStr1._redArg._lam_0"
)]
pub fn to_lean_q_of_to_lean(inst: Obj, a: Obj) -> Obj {
    let t = lean_obj::closure::Closure::from_obj(inst).into_apply1(a);
    Obj::new_ctor(1, [t], 0).finish()
}

/// `instToLeanArrayMkStr1`'s encoding of an element: `toLean x`.
#[lean_obj::lean_export(
    "_private.Lake.CLI.Translate.Lean.0.Lake.instToLeanArrayMkStr1._redArg._lam_0"
)]
pub fn to_lean_array_elem(inst: Obj, x: Obj) -> Obj {
    lean_obj::closure::Closure::from_obj(inst).into_apply1(x)
}

/// `instToLeanArrayMkStr1`'s `toLean xs`: `#[$(xs.map toLean),*]`.
#[lean_obj::lean_export(
    "_private.Lake.CLI.Translate.Lean.0.Lake.instToLeanArrayMkStr1._redArg._lam_1"
)]
pub fn to_lean_array(f: Obj, xs: Obj) -> Obj {
    let f = lean_obj::closure::Closure::from_obj(f);
    let items: Vec<Syntax> = LArray::<Obj>::from_obj(xs)
        .iter()
        .map(|x| Syntax::from_obj(f.clone().into_apply1(x.clone())))
        .collect();
    array_lit(items).into_obj()
}

/// `instToLeanBoolMkStr1`'s `toLean b`: `mkIdent` of `true` or `false`.
#[lean_obj::lean_export(
    "_private.Lake.CLI.Translate.Lean.0.Lake.instToLeanBoolMkStr1._lam_0",
    boxed
)]
pub fn to_lean_bool(b: u8) -> Obj {
    mk_ident(slean_lean::data::names::of(if b != 0 {
        name!("true")
    } else {
        name!("false")
    }))
    .into_obj()
}

/// `instToLeanFilePathMkStr1`'s `toLean path`: its string literal.
#[lean_obj::lean_export("_private.Lake.CLI.Translate.Lean.0.Lake.instToLeanFilePathMkStr1._lam_0")]
pub fn to_lean_file_path(path: Obj) -> Obj {
    str_lit(LString::from_obj(path)).into_obj()
}

/// `instToLeanTargetMkStr1`'s `toLean t`: its key's encoding (`(·.key.toLean)`; a `Target` is its
/// key).
#[lean_obj::lean_export(
    "_private.Lake.CLI.Translate.Lean.0.Lake.instToLeanTargetMkStr1._redArg._lam_0"
)]
pub fn to_lean_target(key: Obj) -> Obj {
    use lean_types::ListApi;
    partial_build_key_to_lean_go(key, lean_types::List::nil()).into_obj()
}

/// `_private.Lake.CLI.Translate.Lean.0.Lake.PatternDescr.toLean? p` (`_redArg`), over the
/// `ToLean? β` instance: `.not`, `.all` or `.any` of its patterns' encodings (`Pattern.toLean?`
/// over this very function, arrays by `quoteArray?`), or the underlying description's.
#[lean_obj::lean_export("_private.Lake.CLI.Translate.Lean.0.Lake.PatternDescr.toLean?._redArg")]
pub fn pattern_descr_to_lean_q(inst: Obj, p: Obj) -> Obj {
    use lean_types::containers::OptionApi;
    let descr_inst = pattern_descr_to_lean_q_pap(inst.clone()).into_obj();
    let pattern = |x: &Obj| -> Option<Syntax> {
        pattern_to_lean_q(descr_inst.clone(), x.clone())
            .get()
            .map(|t| Syntax::from_obj(t.clone().into_obj()))
    };
    // `quoteArray?`: every element's encoding, or none.
    let patterns = |xs: &Obj| -> Option<Syntax> {
        let vs: Option<Vec<Syntax>> = LArray::<Obj>::cast_ref(xs).iter().map(pattern).collect();
        vs.map(array_lit)
    };
    let c = p.ctor().expect("a PatternDescr");
    let r = match c.tag() {
        0 => quote_singleton(name!("not"), pattern(c.field(0))),
        1 => quote_singleton(name!("all"), patterns(c.field(0))),
        2 => quote_singleton(name!("any"), patterns(c.field(0))),
        _ => return lean_obj::closure::Closure::from_obj(inst).into_apply1(c.field(0).clone()),
    };
    match r {
        Some(t) => Obj::new_ctor(1, [t.into_obj()], 0).finish(),
        None => Obj::boxed(0),
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// spec 031 FR11: `lake translate-config lean` prints a `` `A.+ `` or `` `A.* `` glob through
    /// the glob macro's own syntax kind, `Lake.«term__.+»`/`Lake.«term__.*»` (two components:
    /// the operator stays inside the last one). Built from the dotted string `Lake.term__.*`,
    /// the kind was `Lake.term__.«*»` and the pretty printer failed with "Unknown constant
    /// `Lake.term__.«*»`" (Lake's compiled code names it with the one string `"term__.*"`).
    #[test]
    fn glob_notations_carry_their_macros_kinds() {
        assert_eq!(glob_notation(".+"), "term__.+");
        assert_eq!(glob_notation(".*"), "term__.*");
    }
}
