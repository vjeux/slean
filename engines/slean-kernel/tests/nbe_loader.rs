//! The evaluation-based kernel with constants loaded on demand (spec 014 FR15): a worker
//! whose environment holds only the declaration it checks gets every other constant from
//! its loader, the way the kernel on `addDecl` decodes from Lean's environment only what a
//! check touches.
//!
//! The exports are `eta_struct_major.rs`'s: theorems about `And.rec`, its projections and
//! constructor, proved by `Eq.refl`.

use std::cell::RefCell;
use std::collections::{HashMap, HashSet};

use slean_kernel::nbe::{Buffers, Worker};
use slean_kernel::{Env, EnvLoader, Failure, Loading};
use slean_term::decl::{AxiomVal, ConstantInfo, ConstantVal, ExportDecl, TheoremVal};
use slean_term::{ExprId, ExprView, LevelId, LevelsId, Local, NameId, NatValue, Terms, TermsMut};
use slean_test_env::on_threads;

const AND: &str = include_str!("data/eta-struct-major-and.ndjson");
const AND_NO_WHNF: &str = include_str!("data/eta-struct-major-and-no-whnf.ndjson");

/// Serves the constants of `env`, their terms copied into the worker's overlay (as the kernel
/// on `addDecl` decodes Lean's), and records the names it was asked for. `refuse` has no
/// constant; loading `fail` fails. With `lazy`, definitions, theorems and opaque constants come
/// without their values, which it serves when asked (recording the names in `values`).
struct Copying<'e> {
    env: &'e Env<'e>,
    asked: RefCell<Vec<NameId>>,
    refuse: Option<NameId>,
    fail: Option<NameId>,
    lazy: bool,
    values: RefCell<Vec<NameId>>,
}

/// A copy of `e` in the overlay `l` (its leaves shared with the store).
fn copy(l: &mut Local<'_>, e: ExprId, memo: &mut HashMap<ExprId, ExprId>) -> ExprId {
    if e == ExprId::NONE {
        return e;
    }
    if let Some(&r) = memo.get(&e) {
        return r;
    }
    let r = match l.expr_view(e) {
        ExprView::App(f, a) => {
            let (f, a) = (copy(l, f, memo), copy(l, a, memo));
            l.mk_app(f, a)
        }
        ExprView::Lam(n, t, b, bi) => {
            let (t, b) = (copy(l, t, memo), copy(l, b, memo));
            l.mk_lam(n, t, b, bi)
        }
        ExprView::Pi(n, t, b, bi) => {
            let (t, b) = (copy(l, t, memo), copy(l, b, memo));
            l.mk_pi(n, t, b, bi)
        }
        ExprView::Let(n, t, v, b, nd) => {
            let (t, v, b) = (copy(l, t, memo), copy(l, v, memo), copy(l, b, memo));
            l.mk_let(n, t, v, b, nd)
        }
        ExprView::MData(m, x) => {
            let x = copy(l, x, memo);
            l.mk_mdata(m, x)
        }
        ExprView::Proj(s, i, x) => {
            let x = copy(l, x, memo);
            l.mk_proj(s, i, x)
        }
        _ => e,
    };
    memo.insert(e, r);
    r
}

impl EnvLoader for Copying<'_> {
    fn load(&self, name: NameId, local: &mut Local<'_>) -> Result<Option<ConstantInfo>, String> {
        self.asked.borrow_mut().push(name);
        if self.fail == Some(name) {
            return Err("refused by the test".into());
        }
        if self.refuse == Some(name) {
            return Ok(None);
        }
        let Some(e) = self.env.get(name) else {
            return Ok(None);
        };
        let mut c = e.info.clone();
        let mut memo = HashMap::new();
        let mut m = |t: &mut ExprId| *t = copy(local, *t, &mut memo);
        match &mut c {
            ConstantInfo::Axiom(v) => m(&mut v.cval.ty),
            ConstantInfo::Defn(v) => {
                m(&mut v.cval.ty);
                m(&mut v.value);
            }
            ConstantInfo::Thm(v) => {
                m(&mut v.cval.ty);
                m(&mut v.value);
            }
            ConstantInfo::Opaque(v) => {
                m(&mut v.cval.ty);
                m(&mut v.value);
            }
            ConstantInfo::Quot(v) => m(&mut v.cval.ty),
            ConstantInfo::Induct(v) => m(&mut v.cval.ty),
            ConstantInfo::Ctor(v) => m(&mut v.cval.ty),
            ConstantInfo::Rec(v) => {
                m(&mut v.cval.ty);
                for r in &mut v.rules {
                    m(&mut r.rhs);
                }
            }
        }
        if self.lazy {
            match &mut c {
                ConstantInfo::Defn(v) => v.value = ExprId::NONE,
                ConstantInfo::Thm(v) => v.value = ExprId::NONE,
                ConstantInfo::Opaque(v) => v.value = ExprId::NONE,
                _ => {}
            }
        }
        Ok(Some(c))
    }

    fn value(&self, name: NameId, local: &mut Local<'_>) -> Result<ExprId, String> {
        self.values.borrow_mut().push(name);
        let v = self
            .env
            .get(name)
            .and_then(|e| e.info.value())
            .ok_or("no value")?;
        Ok(copy(local, v, &mut HashMap::new()))
    }
}

type Verdict = Result<(), (Failure, String)>;

/// Has of the constants that `all` gives only these.
struct Among<'e> {
    all: Copying<'e>,
    names: HashSet<NameId>,
}

impl EnvLoader for Among<'_> {
    fn load(&self, name: NameId, local: &mut Local<'_>) -> Result<Option<ConstantInfo>, String> {
        match self.names.contains(&name) {
            true => self.all.load(name, local),
            false => Ok(None),
        }
    }
    fn value(&self, name: NameId, local: &mut Local<'_>) -> Result<ExprId, String> {
        self.all.value(name, local)
    }
}

/// spec 014 FR16: what a constant rests on ([`slean_term::RestsOn`]) has all that a check of it goes by: each declaration of three exports, an
/// inductive type's, the quotient package's and some with numbers and texts among them, gets the same verdict where nothing is there but what it
/// rests on, what that rests on, and so on. So whoever asks whether a module sees these has asked for all.
#[test]
fn a_check_goes_by_what_its_constant_rests_on() {
    use slean_base::hash::table::FxHashSet;
    let literals = include_bytes!("data/bad-prelude/nat-native.ndjson.zst");
    let literals = zstd::decode_all(literals.as_slice()).expect("decompress the export");
    let quotients = include_bytes!("data/quot-package.ndjson");
    for (text, need) in [
        (AND.as_bytes(), "And.intro"),
        (quotients, "Eq"),
        (&literals, "Nat"),
    ] {
        let ex = slean_olean::ndjson::read_bytes(text).expect("read the export");
        let full = slean_kernel::build_env(&ex.store, &ex.decls).expect("the environment");
        let is_declared = |n| full.get(n).is_some();
        let rests_on = slean_term::RestsOn::new(&mut ex.store.local(), is_declared);
        let of = |c: &ConstantInfo| {
            let mut names = FxHashSet::default();
            rests_on.of(&ex.store, c, &mut FxHashSet::default(), &mut names);
            names
        };
        let every: HashSet<NameId> = full.iter().map(|e| e.info.name()).collect();
        let is_needed = |n: &NameId| ex.store.name_to_string(*n) == need;
        let mut without = 0;
        for (k, d) in ex.decls.iter().enumerate() {
            let own = d.constants();
            let verdict = |names: HashSet<NameId>| {
                let mut env = Env::new();
                own.iter().for_each(|c| _ = env.add(c.clone(), k as u32));
                let all = Copying {
                    env: &full,
                    asked: RefCell::default(),
                    refuse: None,
                    fail: None,
                    lazy: false,
                    values: RefCell::default(),
                };
                let loading = Loading::new(Among { all, names });
                let mut w = Worker::<true, false, Among>::with_loader(
                    &ex.store,
                    &env,
                    Buffers::new(),
                    &loading,
                );
                w.set_stack_room(64 << 20);
                w.check(&ex.decls, k)
                    .map_err(|e| (e.failure(), e.to_string()))
            };
            let mut rests: HashSet<NameId> = own.iter().flat_map(of).collect();
            let mut todo: Vec<NameId> = rests.iter().copied().collect();
            while let Some(n) = todo.pop() {
                let its = full.get(n).map(|e| of(e.info)).unwrap_or_default();
                todo.extend(its.into_iter().filter(|n| rests.insert(*n)));
            }
            let name = ex.store.name_to_string(own[0].name());
            let whole = verdict(every.clone());
            assert_eq!(verdict(rests.clone()), whole, "{name}");
            // (and it asks for something: without this one of them some checks go otherwise)
            rests.retain(|n| !is_needed(n));
            without += usize::from(verdict(rests) != whole);
        }
        assert!(without > 0, "{need}");
    }
}

/// spec 014 FR16: a declaration that nobody says to come behind `String.ofList` and `Char.ofNat` gets no verdict where its check has to take a text
/// apart, whatever the checks before it on the same thread have found out about that text; and the others get theirs.
#[test]
fn a_text_is_taken_apart_only_where_that_is_declared_before() {
    use slean_kernel::builtins::NO_TEXTS;
    use slean_kernel::names::Names;
    let literals = include_bytes!("data/bad-prelude/nat-native.ndjson.zst");
    let literals = zstd::decode_all(literals.as_slice()).expect("decompress the export");
    let ex = slean_olean::ndjson::read_bytes(&literals).expect("read the export");
    let mut decls = ex.decls;
    let store = ex
        .store
        .thaw()
        .unwrap_or_else(|_| panic!("a store that can grow"));
    let first = decls.len();
    {
        // `"a" = String.ofList [Char.ofNat 97]`, by `rfl`, three times; and `"a" = "a"`, which asks for neither
        let mut t = store.builder();
        let n = Names::new(&mut t);
        let one = t.mk_succ(LevelId::ZERO);
        let (zero, one) = (t.intern_levels(&[LevelId::ZERO]), t.intern_levels(&[one]));
        let [string, char_] = [n.string, n.char_].map(|c| t.mk_const(c, LevelsId::EMPTY));
        let word = t.intern_str("a");
        let text = t.intern_expr(ExprView::Str(word));
        let number = t.intern_expr(ExprView::Nat(NatValue::Small(97)));
        let of_nat = t.mk_const(n.char_of_nat, LevelsId::EMPTY);
        let a = t.mk_app(of_nat, number);
        let nil = t.mk_const(n.list_nil, zero);
        let nil = t.mk_app(nil, char_);
        let cons = t.mk_const(n.list_cons, zero);
        let list = t.mk_apps(cons, &[char_, a, nil]);
        let of_list = t.mk_const(n.string_of_list, LevelsId::EMPTY);
        let made = t.mk_app(of_list, list);
        let eq = t.mk_const(n.eq, one);
        let refl = t.mk_name_from_dotted("Eq.refl");
        let refl = t.mk_const(refl, one);
        let value = t.mk_apps(refl, &[string, text]);
        for (k, side) in [made, made, text, made].into_iter().enumerate() {
            let name = t.mk_name_from_dotted(&format!("text{k}"));
            let ty = t.mk_apps(eq, &[string, text, side]);
            decls.push(ExportDecl::Constant(ConstantInfo::Thm(TheoremVal {
                cval: ConstantVal {
                    name,
                    level_params: Vec::new(),
                    ty,
                },
                value,
                all: vec![name],
            })));
        }
    }
    let store = store.freeze();
    let full = slean_kernel::build_env(&store, &decls).expect("the environment");
    let make = || Copying {
        env: &full,
        asked: RefCell::default(),
        refuse: None,
        fail: None,
        lazy: false,
        values: RefCell::default(),
    };
    let none = Default::default();
    for (no_texts, want) in [
        (vec![], vec![]),
        (vec![0], vec!["text0"]),
        (vec![1], vec!["text1"]),
        (vec![2], vec![]),
        (vec![1, 2, 3], vec!["text1", "text3"]),
        (vec![0, 1, 2, 3], vec!["text0", "text1", "text3"]),
    ] {
        for threads in [1, 4] {
            let said = on_threads(threads, || {
                slean_kernel::kcheck::olean_check::check_records_loading(
                    &store,
                    &decls,
                    (first..first + 4).collect(),
                    &none,
                    None,
                    [vec![], no_texts.iter().map(|k| first + k).collect()],
                    Some(&make),
                )
            });
            let errors = said.expect("the environment").errors;
            let names: Vec<&str> = errors.iter().map(|e| e.name.as_str()).collect();
            assert_eq!(names, want, "{no_texts:?} on {threads}");
            for e in &errors {
                assert_eq!(e.error.failure(), Failure::Decline);
                assert!(e.error.to_string().contains(NO_TEXTS), "{}", e.error);
            }
        }
    }
}

/// What makes the kernel ask for a constant that no term need name.
#[derive(Clone, Copy, Debug)]
enum Asker {
    Number,
    Text,
    /// A term with this constant, or for one of the quotient package that constant's own check.
    Constant(&'static str),
}

/// spec 014 FR16: of each name that the kernel's own code has ([`slean_kernel::names::Names`]) it's said here what makes it ask for a constant of
/// that name, or that it only compares with it. What a constant rests on has them all, from each of these askers alone. A name that's new is neither,
/// and turns this red.
#[test]
fn every_name_of_the_kernels_own_is_rested_on_or_only_compared() {
    use Asker::{Constant, Number, Text};
    use slean_base::hash::table::FxHashSet;
    use slean_kernel::builtins::asked_for;
    use slean_kernel::names::Names;
    // What a term's names are compared with, or a new constant or a binder is called: the kernel makes no constant of these in a term.
    let compared = "optParam autoParam outParam semiOutParam eagerReduce _nested rec motive t u v α β r a b f q mk _ih";
    let asks = [
        (Number, "Nat Nat.zero Nat.succ"),
        (
            Text,
            "String String.ofByteArray ByteArray ByteArray.mk Array UInt8 ByteArray.IsValidUTF8 ByteArray.IsValidUTF8.intro List.utf8Encode String.ofList List List.nil List.cons Char Char.ofNat Nat Nat.zero Nat.succ",
        ),
        // (an operation is itself what a term names, and its type names what it gives)
        (Constant("Nat.add"), "Nat"),
        (Constant("Nat.sub"), "Nat Nat.pred"),
        (Constant("Nat.mul"), "Nat"),
        (Constant("Nat.pow"), "Nat"),
        (Constant("Nat.gcd"), "Nat"),
        (Constant("Nat.mod"), "Nat"),
        (Constant("Nat.div"), "Nat"),
        (Constant("Nat.beq"), "Nat Bool Bool.true Bool.false"),
        (Constant("Nat.ble"), "Nat Bool Bool.true Bool.false"),
        (Constant("Nat.land"), "Nat"),
        (Constant("Nat.lor"), "Nat"),
        (Constant("Nat.xor"), "Nat"),
        (Constant("Nat.shiftLeft"), "Nat"),
        (Constant("Nat.shiftRight"), "Nat"),
        // (what their arguments' compiled code gives; which constants that code calls is nothing to a run that has none, as `leanchecker`'s, and the replay
        // goes in Lean's order)
        (Constant("Lean.reduceBool"), "Bool Bool.true Bool.false"),
        (Constant("Lean.reduceNat"), "Nat"),
        (Constant("Quot"), "Eq Eq.refl"),
        (Constant("Quot.mk"), "Eq Eq.refl Quot"),
        (Constant("Quot.lift"), "Eq Eq.refl Quot"),
        (Constant("Quot.ind"), "Eq Eq.refl Quot Quot.mk"),
    ];
    let mut said: HashSet<&str> = compared.split(' ').collect();
    for (asker, its) in asks {
        said.extend(its.split(' '));
        if let Constant(name) = asker {
            said.insert(name);
        }
    }
    let literals = include_bytes!("data/bad-prelude/nat-native.ndjson.zst");
    let literals = zstd::decode_all(literals.as_slice()).expect("decompress the export");
    let quotients = include_bytes!("data/quot-package.ndjson");
    let mut asked = 0;
    for text in [&literals[..], &quotients[..]] {
        let ex = slean_olean::ndjson::read_bytes(text).expect("read the export");
        let full = slean_kernel::build_env(&ex.store, &ex.decls).expect("the environment");
        let mut t = ex.store.local();
        let names = Names::new(&mut t);
        let of_term = |ty: ExprId| {
            let cval = ConstantVal {
                name: NameId::ANONYMOUS,
                level_params: Vec::new(),
                ty,
            };
            ConstantInfo::Axiom(AxiomVal {
                cval,
                is_unsafe: false,
            })
        };
        let word = t.intern_str("a");
        let number = of_term(t.intern_expr(ExprView::Nat(NatValue::Small(5))));
        let word = of_term(t.intern_expr(ExprView::Str(word)));
        let rests_on = slean_term::RestsOn::new(&mut t, |n| full.get(n).is_some());
        for (asker, its) in asks {
            let c = match asker {
                Number if full.get(names.nat).is_some() => number.clone(),
                Text if full.get(names.string).is_some() => word.clone(),
                // (none of the exports declares them; what Lean does is `opaque Lean.reduceBool (b : Bool) : Bool`, and so for `Nat`)
                Constant("Lean.reduceBool" | "Lean.reduceNat") => {
                    let of = if its == "Nat" { names.nat } else { names.bool_ };
                    if full.get(of).is_none() {
                        continue;
                    }
                    let of = t.mk_const(of, LevelsId::EMPTY);
                    of_term(t.mk_pi(NameId::ANONYMOUS, of, of, slean_term::BinderInfo::Default))
                }
                Constant(name) => {
                    let mut its = full.iter().map(|e| e.info);
                    match its.find(|c| t.name_to_string(c.name()) == name) {
                        // (one of the package that somebody wrote needn't name the others in its type)
                        Some(ConstantInfo::Quot(q)) => {
                            let mut q = q.clone();
                            q.cval.ty = t.mk_sort(LevelId::ZERO);
                            ConstantInfo::Quot(q)
                        }
                        Some(c) => c.clone(),
                        None => continue,
                    }
                }
                _ => continue,
            };
            asked += 1;
            let mut all = FxHashSet::default();
            let mut todo = vec![c];
            while let Some(c) = todo.pop() {
                let mut names = FxHashSet::default();
                rests_on.of(&t, &c, &mut FxHashSet::default(), &mut names);
                let new = names.into_iter().filter(|n| all.insert(*n));
                todo.extend(new.filter_map(|n| full.get(n)).map(|e| e.info.clone()));
            }
            let all: HashSet<String> = all.into_iter().map(|n| t.name_to_string(n)).collect();
            for name in its.split(' ') {
                assert!(all.contains(name), "{asker:?} doesn't rest on `{name}`");
            }
        }
        // Where nothing declares what a text is taken apart into, it still has a type.
        for (c, name) in [(&number, names.nat), (&word, names.string)] {
            let rests_on = slean_term::RestsOn::new(&mut t, |n| n == name);
            let mut its = FxHashSet::default();
            rests_on.of(&t, c, &mut FxHashSet::default(), &mut its);
            assert_eq!(its.into_iter().collect::<Vec<_>>(), [name]);
        }
        // (the kernel's own list has nothing that's only compared)
        for name in asked_for(&names).iter().map(|n| t.name_to_string(*n)) {
            assert!(!compared.split(' ').any(|n| n == name), "{name}");
        }
    }
    assert_eq!(asked, asks.len());
    let t = Names::new_store().freeze();
    for n in Names::new(&mut t.local()).all() {
        let name = t.name_to_string(n).replace(['«', '»'], "");
        assert!(
            said.contains(&&*name),
            "the kernel's own code has `{name}`: what makes it ask for a constant of that name?"
        );
    }
}

/// The verdicts on the export's declarations (with `blocks`, its inductive blocks and quotient
/// package too, which its block checker checks): with every constant in the environment, and
/// with only the declaration's own there and the others from a loader (`refuse` and `fail` as
/// for [`Copying`]); and the names each loader was asked for.
fn verdicts(
    text: &'static str,
    refuse: Option<&'static str>,
    fail: Option<&'static str>,
    blocks: bool,
    lazy: bool,
) -> Vec<(Verdict, Verdict, Vec<NameId>, Vec<NameId>)> {
    std::thread::Builder::new()
        .stack_size(64 << 20)
        .spawn(move || {
            let mut ex = slean_olean::ndjson::read_bytes(text.as_bytes()).expect("read the export");
            // Drop the final DEC-13-only `And.rec` theorem so the export holds stock-valid decls.
            ex.decls.pop();
            let full = slean_kernel::build_env(&ex.store, &ex.decls).expect("the environment");
            let named = |s: Option<&str>| {
                s.map(|s| {
                    full.iter()
                        .map(|e| e.info.name())
                        .find(|&n| ex.store.name_to_string(n) == s)
                        .expect("a constant of the export")
                })
            };
            let (refuse, fail) = (named(refuse), named(fail));
            let mut out = Vec::new();
            for (k, d) in ex.decls.iter().enumerate() {
                let own = match d {
                    ExportDecl::Constant(ConstantInfo::Quot(_)) if !blocks => continue,
                    ExportDecl::Constant(c) => vec![c.clone()],
                    ExportDecl::Inductive { .. } if !blocks => continue,
                    ExportDecl::Inductive { types, ctors, recs } => {
                        let mut own: Vec<ConstantInfo> =
                            types.iter().cloned().map(ConstantInfo::Induct).collect();
                        own.extend(ctors.iter().cloned().map(ConstantInfo::Ctor));
                        own.extend(recs.iter().cloned().map(ConstantInfo::Rec));
                        own
                    }
                };
                let holding = Loading::new(slean_kernel::NoLoader);
                let mut w = Worker::<true>::with_loader(&ex.store, &full, Buffers::new(), &holding);
                w.set_stack_room(64 << 20);
                let want = w
                    .check(&ex.decls, k)
                    .map_err(|e| (e.failure(), e.to_string()));
                let mut env = Env::new();
                for c in own {
                    env.add(c, k as u32);
                }
                let loading = Loading::new(Copying {
                    env: &full,
                    asked: RefCell::new(Vec::new()),
                    refuse,
                    fail,
                    lazy,
                    values: RefCell::new(Vec::new()),
                });
                let mut w = Worker::<true, false, Copying>::with_loader(
                    &ex.store,
                    &env,
                    Buffers::new(),
                    &loading,
                );
                w.set_stack_room(64 << 20);
                let got = w
                    .check(&ex.decls, k)
                    .map_err(|e| (e.failure(), e.to_string()));
                let asked = loading.loader().asked.borrow().clone();
                let values = loading.loader().values.borrow().clone();
                out.push((want, got, asked, values));
            }
            out
        })
        .expect("spawn")
        .join()
        .expect("the check thread")
}

/// spec 014 FR15: a worker whose environment holds only the declaration it checks gets the
/// constants that declaration names from its loader, each asked for once, and gives the
/// verdicts of a worker whose environment holds them all: on its constants, and through its
/// block checker (which loads from the same loader) on its inductive blocks and quotient
/// package.
#[test]
fn a_loader_serves_the_constants_the_environment_lacks() {
    let mut max_asked = 0;
    for text in [AND, AND_NO_WHNF] {
        let vs = verdicts(text, None, None, true, false);
        for (want, got, asked, _) in vs {
            max_asked = max_asked.max(asked.len());
            assert_eq!(want, Ok(()));
            assert_eq!(got, want);
            let distinct: HashSet<NameId> = asked.iter().copied().collect();
            assert_eq!(distinct.len(), asked.len(), "each name asked for once");
        }
    }
    assert!(max_asked > 4);
}

/// spec 014 FR15: a constant the loader does not have is unknown to the check, which rejects
/// the declaration as the environment's own lookup would; a constant the loader cannot load
/// leaves the check without a verdict (a decline).
#[test]
fn a_constant_the_loader_lacks_is_unknown_and_one_it_cannot_load_declines() {
    for (want, got, _, _) in verdicts(AND, Some("And"), None, false, false) {
        assert_eq!(want, Ok(()));
        let (failure, msg) = got.expect_err("And is unknown");
        assert_eq!(failure, Failure::Reject, "{msg}");
        assert_eq!(msg, "unknownConstant");
    }
    for (want, got, _, _) in verdicts(AND, None, Some("And"), false, false) {
        assert_eq!(want, Ok(()));
        let (failure, msg) = got.expect_err("And cannot be loaded");
        assert_eq!(failure, Failure::Decline, "{msg}");
        assert!(msg.contains("could not be loaded"), "{msg}");
    }
}

/// spec 014 FR15: with a loader, an unsafe definition is checked loading what it names from the
/// loader, with the verdict of a full environment.
#[test]
fn an_unsafe_declaration_is_checked_with_a_loader() {
    for lazy in [false, true] {
        let (want, got, _) = unsafe_check(lazy);
        assert_eq!(want, Ok(()), "accepted with every constant");
        assert_eq!(got, want);
    }
}

/// The verdicts on `andConst` made unsafe: with every constant in the environment, and with the
/// others from a loader (`lazy` as for [`Copying`]); and the number of values asked for.
fn unsafe_check(lazy: bool) -> (Verdict, Verdict, usize) {
    std::thread::Builder::new()
        .stack_size(64 << 20)
        .spawn(move || {
            let mut ex =
                slean_olean::ndjson::read_bytes(AND_NO_WHNF.as_bytes()).expect("read the export");
            // `andConst`, which names `And`, made unsafe.
            let k = ex
                .decls
                .iter()
                .position(|d| {
                    matches!(d, ExportDecl::Constant(ConstantInfo::Defn(v))
                        if ex.store.name_to_string(v.cval.name) == "andConst")
                })
                .expect("andConst");
            let ExportDecl::Constant(ConstantInfo::Defn(v)) = &mut ex.decls[k] else {
                unreachable!()
            };
            v.safety = slean_term::decl::DefinitionSafety::Unsafe;
            let full = slean_kernel::build_env(&ex.store, &ex.decls).expect("the environment");
            let holding = Loading::new(slean_kernel::NoLoader);
            let mut w = Worker::<true>::with_loader(&ex.store, &full, Buffers::new(), &holding);
            w.set_stack_room(64 << 20);
            let want = w
                .check(&ex.decls, k)
                .map_err(|e| (e.failure(), e.to_string()));
            let ExportDecl::Constant(c) = &ex.decls[k] else {
                unreachable!()
            };
            let mut env = Env::new();
            env.add(c.clone(), k as u32);
            let loading = Loading::new(Copying {
                env: &full,
                asked: RefCell::new(Vec::new()),
                refuse: None,
                fail: None,
                lazy,
                values: RefCell::new(Vec::new()),
            });
            let mut w = Worker::<true, false, Copying>::with_loader(
                &ex.store,
                &env,
                Buffers::new(),
                &loading,
            );
            w.set_stack_room(64 << 20);
            let got = w
                .check(&ex.decls, k)
                .map_err(|e| (e.failure(), e.to_string()));
            (want, got, loading.loader().values.borrow().len())
        })
        .expect("spawn")
        .join()
        .expect("the check thread")
}

/// spec 014 FR15: a constant the environment holds brings, from the loader, the constants its
/// record names that the environment lacks (a loader may have stored the record alone): with
/// `Eq` held without `Eq.refl`, the quotient package's check of `Eq` finds its constructor.
#[test]
fn a_held_inductive_brings_its_constructors_from_the_loader() {
    let r = std::thread::Builder::new()
        .stack_size(64 << 20)
        .spawn(|| {
            let ex = slean_olean::ndjson::read_bytes(AND.as_bytes()).expect("read the export");
            let full = slean_kernel::build_env(&ex.store, &ex.decls).expect("the environment");
            let eq = full
                .iter()
                .find(|e| ex.store.name_to_string(e.info.name()) == "Eq")
                .expect("Eq")
                .info
                .clone();
            let holding = Loading::new(slean_kernel::NoLoader);
            let mut w = Worker::<true>::with_loader(&ex.store, &full, Buffers::new(), &holding);
            w.set_stack_room(64 << 20);
            let want = w
                .add_quot()
                .map(|_| ())
                .map_err(|e| (e.failure(), e.to_string()));
            let mut env = Env::new();
            env.add(eq, 0);
            let loading = Loading::new(Copying {
                env: &full,
                asked: RefCell::new(Vec::new()),
                refuse: None,
                fail: None,
                lazy: false,
                values: RefCell::new(Vec::new()),
            });
            let mut w = Worker::<true, false, Copying>::with_loader(
                &ex.store,
                &env,
                Buffers::new(),
                &loading,
            );
            w.set_stack_room(64 << 20);
            let got = w
                .add_quot()
                .map(|_| ())
                .map_err(|e| (e.failure(), e.to_string()));
            (want, got)
        })
        .expect("spawn")
        .join()
        .expect("the check thread");
    let (want, got) = r;
    assert_eq!(want, Ok(()));
    assert_eq!(got, want);
}

/// `d` with its terms copied into the overlay `l`.
fn copy_decl(l: &mut Local<'_>, d: &ExportDecl) -> ExportDecl {
    let mut memo = HashMap::new();
    let mut m = |t: &mut ExprId| *t = copy(l, *t, &mut memo);
    let mut d = d.clone();
    match &mut d {
        ExportDecl::Constant(c) => match c {
            ConstantInfo::Axiom(v) => m(&mut v.cval.ty),
            ConstantInfo::Defn(v) => {
                m(&mut v.cval.ty);
                m(&mut v.value);
            }
            ConstantInfo::Thm(v) => {
                m(&mut v.cval.ty);
                m(&mut v.value);
            }
            ConstantInfo::Opaque(v) => {
                m(&mut v.cval.ty);
                m(&mut v.value);
            }
            ConstantInfo::Quot(v) => m(&mut v.cval.ty),
            ConstantInfo::Induct(v) => m(&mut v.cval.ty),
            ConstantInfo::Ctor(v) => m(&mut v.cval.ty),
            ConstantInfo::Rec(v) => {
                m(&mut v.cval.ty);
                for r in &mut v.rules {
                    m(&mut r.rhs);
                }
            }
        },
        ExportDecl::Inductive { types, ctors, recs } => {
            for t in types {
                m(&mut t.cval.ty);
            }
            for c in ctors {
                m(&mut c.cval.ty);
            }
            for r in recs {
                m(&mut r.cval.ty);
                for x in &mut r.rules {
                    m(&mut x.rhs);
                }
            }
        }
    }
    d
}

/// The verdict of `check_decoded` on every declaration of `text` (each at its order, entry 0
/// a copy of the first, never checked), decoded into the worker's overlay with nothing in
/// its environment and a loader that has nothing; and the number of times it decoded. The
/// first decoding leaves out the value of theorem `hole`, which the evaluation-based checker
/// then declines.
fn decoded_verdict(text: Vec<u8>, hole: Option<&'static str>) -> (Verdict, usize) {
    std::thread::Builder::new()
        .stack_size(512 << 20)
        .spawn(move || {
            let mut ex = slean_olean::ndjson::read_bytes(&text).expect("read the export");
            ex.decls.pop();
            let empty = Env::new();
            let loading = Loading::new(Copying {
                env: &empty,
                asked: RefCell::new(Vec::new()),
                refuse: None,
                fail: None,
                lazy: false,
                values: RefCell::new(Vec::new()),
            });
            let mut w = Worker::<true, false, Copying>::with_loader(
                &ex.store,
                &empty,
                Buffers::new(),
                &loading,
            );
            w.set_stack_room(512 << 20);
            let mut calls = 0;
            let r = w
                .check_decoded(false, |l| {
                    calls += 1;
                    let mut out = vec![copy_decl(l, &ex.decls[0])];
                    out.extend(ex.decls.iter().map(|d| copy_decl(l, d)));
                    if calls == 1 {
                        for d in &mut out {
                            if let ExportDecl::Constant(ConstantInfo::Thm(t)) = d
                                && Some(ex.store.name_to_string(t.cval.name).as_str()) == hole
                            {
                                t.value = ExprId::NONE;
                            }
                        }
                    }
                    out
                })
                .map_err(|e| (e.failure(), e.to_string()));
            (r, calls)
        })
        .expect("spawn")
        .join()
        .expect("the check thread")
}

/// spec 014 FR15: a worker checks declarations decoded into its overlay for the check (the
/// kernel on `addDecl` keeps no declaration resident): each at its order, seen by the later
/// ones (own constants before the environment and the loader), inductive blocks by its block
/// checker from that checker's own decoded copy, with a full environment's verdicts.
#[test]
fn a_worker_checks_declarations_decoded_into_its_overlay() {
    for text in [AND, AND_NO_WHNF] {
        let (r, calls) = decoded_verdict(text.as_bytes().to_vec(), None);
        assert_eq!(r, Ok(()));
        // Once for the evaluation-based checker, once for its block checker (the inductive blocks).
        assert_eq!(calls, 2);
    }
}

/// spec 014 FR15: a declaration the evaluation-based checker declines (a theorem decoded without
/// its value) stops the check without a verdict: no second checker takes it (vjeux, Dec 17,
/// 2026), and nothing is decoded again for it.
#[test]
fn a_declined_declaration_stops_the_check_without_a_verdict() {
    let (r, calls) = decoded_verdict(AND.as_bytes().to_vec(), Some("And.left"));
    assert!(matches!(&r, Err((Failure::Decline, _))), "{r:?}");
    // The evaluation-based checker's copy and its block checker's (`And`'s block), none after the
    // decline.
    assert_eq!(calls, 2);
}

/// spec 014 FR15: a loader may return definitions, theorems and opaque constants without
/// their values; the worker (and its block checker) asks for a value only when a check
/// unfolds the constant, once a session, and gives the verdicts of a full environment. A
/// check that only needs a constant's type never asks for its value.
#[test]
fn a_loader_serves_definition_values_when_a_check_unfolds_them() {
    let (mut loaded_defs, mut asked_values) = (0, 0);
    for text in [AND, AND_NO_WHNF] {
        let ex = slean_olean::ndjson::read_bytes(text.as_bytes()).expect("read the export");
        let full = slean_kernel::build_env(&ex.store, &ex.decls).expect("the environment");
        let has_value = |n: &NameId| full.get(*n).is_some_and(|e| e.info.value().is_some());
        for (want, got, asked, values) in verdicts(text, None, None, true, true) {
            assert_eq!(want, Ok(()));
            assert_eq!(got, want);
            let distinct: HashSet<NameId> = values.iter().copied().collect();
            assert_eq!(distinct.len(), values.len(), "each value asked for once");
            assert!(
                values.iter().all(|n| asked.contains(n)),
                "values of loaded constants"
            );
            loaded_defs += asked.iter().filter(|n| has_value(n)).count();
            asked_values += values.len();
        }
    }
    assert!(asked_values > 0, "some check unfolds a loaded definition");
    assert!(
        asked_values < loaded_defs,
        "some loaded definition is never unfolded ({asked_values} of {loaded_defs})"
    );
}

/// spec 014 FR15: a value the loader cannot serve leaves the check without a verdict.
#[test]
fn a_value_the_loader_cannot_serve_declines() {
    let r = std::thread::Builder::new()
        .stack_size(64 << 20)
        .spawn(|| {
            let ex =
                slean_olean::ndjson::read_bytes(AND_NO_WHNF.as_bytes()).expect("read the export");
            let full = slean_kernel::build_env(&ex.store, &ex.decls).expect("the environment");
            let (k, c) = ex
                .decls
                .iter()
                .enumerate()
                .find_map(|(k, d)| match d {
                    ExportDecl::Constant(c @ ConstantInfo::Thm(t))
                        if ex.store.name_to_string(t.cval.name) == "andMajorNoWhnf" =>
                    {
                        Some((k, c.clone()))
                    }
                    _ => None,
                })
                .expect("andMajorNoWhnf");
            let mut env = Env::new();
            env.add(c, k as u32);
            // Values are left out and the loader has none to give.
            struct NoValues<'e>(Copying<'e>);
            impl EnvLoader for NoValues<'_> {
                fn load(
                    &self,
                    name: NameId,
                    local: &mut Local<'_>,
                ) -> Result<Option<ConstantInfo>, String> {
                    self.0.load(name, local)
                }
            }
            let loading = Loading::new(NoValues(Copying {
                env: &full,
                asked: RefCell::new(Vec::new()),
                refuse: None,
                fail: None,
                lazy: true,
                values: RefCell::new(Vec::new()),
            }));
            let mut w = Worker::<true, false, NoValues>::with_loader(
                &ex.store,
                &env,
                Buffers::new(),
                &loading,
            );
            w.set_stack_room(64 << 20);
            w.check(&ex.decls, k)
                .map_err(|e| (e.failure(), e.to_string()))
        })
        .expect("spawn")
        .join()
        .expect("the check thread");
    let (failure, msg) =
        r.expect_err("andMajorNoWhnf unfolds definitions whose values are missing");
    assert_eq!(failure, Failure::Decline, "{msg}");
}

/// spec 014 FR15: a worker with a loader that leaves values out asks for a value when it unfolds
/// the constant (here every constant declaration of both exports), with the verdicts of a full
/// environment.
#[test]
fn a_worker_loads_values_when_it_unfolds() {
    let mut asked_values = 0;
    for text in [AND, AND_NO_WHNF] {
        let (verdicts, values) = std::thread::Builder::new()
            .stack_size(64 << 20)
            .spawn(move || {
                let mut ex =
                    slean_olean::ndjson::read_bytes(text.as_bytes()).expect("read the export");
                ex.decls.pop();
                let full = slean_kernel::build_env(&ex.store, &ex.decls).expect("the environment");
                let mut out = Vec::new();
                let mut values = 0;
                for (k, d) in ex.decls.iter().enumerate() {
                    let ExportDecl::Constant(c) = d else {
                        continue;
                    };
                    if matches!(c, ConstantInfo::Quot(_)) {
                        continue;
                    }
                    let holding = Loading::new(slean_kernel::NoLoader);
                    let mut w =
                        Worker::<true>::with_loader(&ex.store, &full, Buffers::new(), &holding);
                    w.set_stack_room(64 << 20);
                    let want = w
                        .check(&ex.decls, k)
                        .map_err(|e| (e.failure(), e.to_string()));
                    let mut env = Env::new();
                    env.add(c.clone(), k as u32);
                    let loading = Loading::new(Copying {
                        env: &full,
                        asked: RefCell::new(Vec::new()),
                        refuse: None,
                        fail: None,
                        lazy: true,
                        values: RefCell::new(Vec::new()),
                    });
                    let mut w = Worker::<true, false, Copying>::with_loader(
                        &ex.store,
                        &env,
                        Buffers::new(),
                        &loading,
                    );
                    w.set_stack_room(64 << 20);
                    let got = w
                        .check(&ex.decls, k)
                        .map_err(|e| (e.failure(), e.to_string()));
                    values += loading.loader().values.borrow().len();
                    out.push((want, got));
                }
                (out, values)
            })
            .expect("spawn")
            .join()
            .expect("the check thread");
        for (want, got) in verdicts {
            assert_eq!(want, Ok(()));
            assert_eq!(got, want);
        }
        asked_values += values;
    }
    assert!(asked_values > 0, "a check unfolds some loaded definition");
}

/// `And`'s block of the `AND` export as Lean's elaborator gives it to the kernel (an
/// `inductive_decl`), its terms copied into the overlay `l`; with `break_ctor`, its constructor's
/// type ill-typed (`And a b` applied to one more argument).
fn and_block(
    l: &mut Local<'_>,
    ex: &slean_olean::ndjson::Export,
    k: usize,
    break_ctor: bool,
) -> slean_kernel::nbe::inductive::IndDecl {
    use slean_kernel::nbe::inductive::{IndCtor, IndDecl, IndType};
    let ExportDecl::Inductive {
        types: ind_types,
        ctors,
        ..
    } = &ex.decls[k]
    else {
        unreachable!()
    };
    let mut memo = HashMap::new();
    let types = ind_types
        .iter()
        .map(|t| IndType {
            name: t.cval.name,
            ty: copy(l, t.cval.ty, &mut memo),
            ctors: t
                .ctors
                .iter()
                .map(|&cn| {
                    let c = ctors
                        .iter()
                        .find(|c| c.cval.name == cn)
                        .expect("a constructor");
                    let mut ty = copy(l, c.cval.ty, &mut memo);
                    if break_ctor {
                        // The innermost result, applied to one more argument.
                        let mut binders = Vec::new();
                        while let ExprView::Pi(n, d, b, bi) = l.expr_view(ty) {
                            binders.push((n, d, bi));
                            ty = b;
                        }
                        let extra = l.mk_bvar(0);
                        ty = l.mk_app(ty, extra);
                        for (n, d, bi) in binders.into_iter().rev() {
                            ty = l.mk_pi(n, d, ty, bi);
                        }
                    }
                    IndCtor { name: cn, ty }
                })
                .collect(),
        })
        .collect();
    let first = &ind_types[0];
    IndDecl {
        lparams: first.cval.level_params.clone(),
        nparams: Some(first.num_params as usize),
        types,
        is_unsafe: false,
    }
}

/// spec 014 FR9: Lean's `add_inductive` on a worker with a loader (the kernel on `addDecl`): the
/// block is decoded into the overlay of the worker's block checker, which builds what it generates
/// on the evaluation-based kernel. `And`'s block, out of the environment: the export's constants
/// generated; its constructor made ill-typed, rejected with Lean's exception.
#[test]
fn a_worker_adds_an_inductive_block_its_evaluation_based_checker_decides() {
    std::thread::Builder::new()
        .stack_size(64 << 20)
        .spawn(|| {
            let ex = slean_olean::ndjson::read_bytes(AND.as_bytes()).expect("read the export");
            let k = ex
                .decls
                .iter()
                .position(|d| {
                    matches!(d, ExportDecl::Inductive { types, .. }
                        if ex.store.name_to_string(types[0].cval.name) == "And")
                })
                .expect("And's block");
            let others: Vec<ExportDecl> = ex
                .decls
                .iter()
                .enumerate()
                .filter(|&(i, _)| i != k)
                .map(|(_, d)| d.clone())
                .collect();
            let env = slean_kernel::build_env(&ex.store, &others).expect("the environment");
            let loader = || Copying {
                env: &env,
                asked: RefCell::new(Vec::new()),
                refuse: None,
                fail: None,
                lazy: false,
                values: RefCell::new(Vec::new()),
            };
            let empty = Env::new();
            for break_ctor in [false, true] {
                let loading = Loading::new(loader());
                let mut w = Worker::<true, false, Copying>::with_loader(
                    &ex.store,
                    &empty,
                    Buffers::new(),
                    &loading,
                );
                w.set_stack_room(64 << 20);
                let got = w.add_inductive_decoded(|l| and_block(l, &ex, k, break_ctor));
                if break_ctor {
                    let got = got.expect_err("rejected");
                    assert_eq!(got.failure(), Failure::Reject);
                    assert!(got.held().is_some(), "Lean's exception: {got}");
                } else {
                    let got = got.expect("accepted");
                    let st = w.block_terms();
                    let names: Vec<String> =
                        got.iter().map(|c| st.name_to_string(c.name())).collect();
                    assert_eq!(names, vec!["And", "And.intro", "And.rec"]);
                }
            }
        })
        .expect("spawn")
        .join()
        .expect("the check thread");
}

/// spec 014 FR15: `BlockTc::whnf` during `add_inductive` preserves `MData` inside unfolded
/// definitions and constructor arguments (`Bar : IdxTy (@& Nat)`) and reduces a recursor's major
/// premise before structure-eta (`Box.rec ... ((fun b => b) (Box.mk 0))`), so generated
/// `RecursorVal` terms match Lean v4.36.0's kernel syntactically (`Expr.eqv`).
#[test]
fn add_inductive_preserves_mdata_and_reduces_major_before_eta() {
    use slean_kernel::nbe::inductive::{IndCtor, IndDecl, IndType};
    use slean_term::decl::{DefinitionSafety, DefinitionVal, ReducibilityHints};
    use slean_term::{BinderInfo, DataValue, LevelId, LevelsId, Store};

    fn has_mdata<T: Terms>(st: &T, e: ExprId) -> bool {
        match st.expr_view(e) {
            ExprView::MData(..) => true,
            ExprView::App(f, a) => has_mdata(st, f) || has_mdata(st, a),
            ExprView::Lam(_, d, b, _) | ExprView::Pi(_, d, b, _) => {
                has_mdata(st, d) || has_mdata(st, b)
            }
            ExprView::Let(_, t, v, b, _) => {
                has_mdata(st, t) || has_mdata(st, v) || has_mdata(st, b)
            }
            ExprView::Proj(_, _, x) => has_mdata(st, x),
            _ => false,
        }
    }

    fn has_proj<T: Terms>(st: &T, e: ExprId) -> bool {
        match st.expr_view(e) {
            ExprView::Proj(..) => true,
            ExprView::App(f, a) => has_proj(st, f) || has_proj(st, a),
            ExprView::Lam(_, d, b, _) | ExprView::Pi(_, d, b, _) => {
                has_proj(st, d) || has_proj(st, b)
            }
            ExprView::Let(_, t, v, b, _) => has_proj(st, t) || has_proj(st, v) || has_proj(st, b),
            _ => false,
        }
    }

    std::thread::Builder::new()
        .stack_size(64 << 20)
        .spawn(|| {
            let n = |b: &mut slean_term::Builder<'_>, parts: &[&str]| {
                let mut id = NameId::ANONYMOUS;
                for p in parts {
                    id = b.mk_name_str(id, p);
                }
                id
            };
            let no_load = Loading::new(slean_kernel::NoLoader);

            // Part 1: `Bar : IdxTy (@& Nat) | mk : Bar 0` — `Bar.rec` must preserve `MData`.
            {
                let store = Store::new();
                let mut b = store.builder();
                let l1 = b.mk_succ(LevelId::ZERO);
                let l2 = b.mk_succ(l1);
                let type0 = b.mk_sort(l1);
                let type1 = b.mk_sort(l2);
                let b0 = b.mk_bvar(0);
                let n_nat = n(&mut b, &["Nat"]);
                let n_zero = n(&mut b, &["Nat", "zero"]);
                let n_idx_ty = n(&mut b, &["IdxTy"]);
                let n_bar = n(&mut b, &["Bar"]);
                let n_bar_mk = n(&mut b, &["Bar", "mk"]);
                let n_borrowed = n(&mut b, &["borrowed"]);
                let nat_c = b.mk_const(n_nat, LevelsId::EMPTY);
                let zero_c = b.mk_const(n_zero, LevelsId::EMPTY);
                let idx_ty_c = b.mk_const(n_idx_ty, LevelsId::EMPTY);
                let bar_c = b.mk_const(n_bar, LevelsId::EMPTY);
                let mdata_id = b.intern_mdata(slean_term::KVMap(vec![(
                    n_borrowed,
                    DataValue::Bool(true),
                )]));
                let mdata_nat = b.mk_mdata(mdata_id, nat_c);
                let idx_ty_type = b.mk_pi(NameId::ANONYMOUS, type0, type1, BinderInfo::Default);
                let idx_ty_val = {
                    let ret = b.mk_pi(NameId::ANONYMOUS, b0, type0, BinderInfo::Default);
                    b.mk_lam(NameId::ANONYMOUS, type0, ret, BinderInfo::Default)
                };
                let bar_ty = b.mk_app(idx_ty_c, mdata_nat);
                let bar_mk_ty = b.mk_app(bar_c, zero_c);
                let base_decls = vec![
                    ConstantInfo::Axiom(slean_term::decl::AxiomVal {
                        cval: slean_term::decl::ConstantVal {
                            name: n_nat,
                            level_params: vec![],
                            ty: type0,
                        },
                        is_unsafe: false,
                    }),
                    ConstantInfo::Axiom(slean_term::decl::AxiomVal {
                        cval: slean_term::decl::ConstantVal {
                            name: n_zero,
                            level_params: vec![],
                            ty: nat_c,
                        },
                        is_unsafe: false,
                    }),
                    ConstantInfo::Defn(DefinitionVal {
                        cval: slean_term::decl::ConstantVal {
                            name: n_idx_ty,
                            level_params: vec![],
                            ty: idx_ty_type,
                        },
                        value: idx_ty_val,
                        hints: ReducibilityHints::Regular(1),
                        safety: DefinitionSafety::Safe,
                        all: vec![n_idx_ty],
                    }),
                ];
                let frozen = store.freeze();
                let mut env = Env::new();
                for c in base_decls {
                    env.add(c, 0);
                }
                let mut w = Worker::<true, false, slean_kernel::NoLoader>::with_loader(
                    &frozen,
                    &env,
                    Buffers::new(),
                    &no_load,
                );
                w.set_stack_room(64 << 20);
                let bar_res = w
                    .add_inductive_decoded(|_| IndDecl {
                        lparams: vec![],
                        nparams: Some(0),
                        types: vec![IndType {
                            name: n_bar,
                            ty: bar_ty,
                            ctors: vec![IndCtor {
                                name: n_bar_mk,
                                ty: bar_mk_ty,
                            }],
                        }],
                        is_unsafe: false,
                    })
                    .expect("Bar inductive accepted");
                let bar_rec = bar_res
                    .iter()
                    .find(|c| matches!(c, ConstantInfo::Rec(_)))
                    .expect("Bar.rec");
                assert!(
                    has_mdata(w.block_terms(), bar_rec.cval().ty),
                    "Bar.rec must preserve MData (@& Nat) through BlockTc::whnf"
                );
            }

            // Part 2: `Box.rec ... ((fun b => b) (Box.mk 0))` — `Foo.rec` must reduce the major
            // premise before structure-eta, leaving no `Box.0` projection.
            {
                let store_box = Store::new();
                let mut bb = store_box.builder();
                let l0 = LevelId::ZERO;
                let l1 = bb.mk_succ(l0);
                let l2 = bb.mk_succ(l1);
                let n_u = n(&mut bb, &["u"]);
                let lu = bb.mk_param(n_u);
                let type0 = bb.mk_sort(l1);
                let sort_u = bb.mk_sort(lu);
                let b0 = bb.mk_bvar(0);
                let b1 = bb.mk_bvar(1);
                let b2 = bb.mk_bvar(2);
                let n_nat = n(&mut bb, &["Nat"]);
                let n_zero = n(&mut bb, &["Nat", "zero"]);
                let n_box = n(&mut bb, &["Box"]);
                let n_box_mk = n(&mut bb, &["Box", "mk"]);
                let n_box_rec = n(&mut bb, &["Box", "rec"]);
                let n_foo = n(&mut bb, &["Foo"]);
                let n_foo_base = n(&mut bb, &["Foo", "base"]);
                let n_foo_step = n(&mut bb, &["Foo", "step"]);
                let nat_c = bb.mk_const(n_nat, LevelsId::EMPTY);
                let zero_c = bb.mk_const(n_zero, LevelsId::EMPTY);
                let box_c = bb.mk_const(n_box, LevelsId::EMPTY);
                let box_mk_c = bb.mk_const(n_box_mk, LevelsId::EMPTY);
                let ls_l2 = bb.intern_levels(&[l2]);
                let box_rec_c = bb.mk_const(n_box_rec, ls_l2);
                let foo_c = bb.mk_const(n_foo, LevelsId::EMPTY);
                let box_mk_ty = bb.mk_pi(NameId::ANONYMOUS, nat_c, box_c, BinderInfo::Default);
                let box_rec_ty = {
                    let mot_ty = bb.mk_pi(NameId::ANONYMOUS, box_c, sort_u, BinderInfo::Default);
                    let mk_v = bb.mk_app(box_mk_c, b0);
                    let mot_mk_v = bb.mk_app(b1, mk_v);
                    let minor_ty =
                        bb.mk_pi(NameId::ANONYMOUS, nat_c, mot_mk_v, BinderInfo::Default);
                    let ret = bb.mk_app(b2, b0);
                    let p_t = bb.mk_pi(NameId::ANONYMOUS, box_c, ret, BinderInfo::Default);
                    let p_m = bb.mk_pi(NameId::ANONYMOUS, minor_ty, p_t, BinderInfo::Default);
                    bb.mk_pi(NameId::ANONYMOUS, mot_ty, p_m, BinderInfo::Default)
                };
                let box_rec_rhs = {
                    let mot_ty = bb.mk_pi(NameId::ANONYMOUS, box_c, sort_u, BinderInfo::Default);
                    let mk_v = bb.mk_app(box_mk_c, b0);
                    let mot_mk_v = bb.mk_app(b1, mk_v);
                    let minor_ty =
                        bb.mk_pi(NameId::ANONYMOUS, nat_c, mot_mk_v, BinderInfo::Default);
                    let body = bb.mk_app(b1, b0);
                    let l3 = bb.mk_lam(NameId::ANONYMOUS, nat_c, body, BinderInfo::Default);
                    let l2 = bb.mk_lam(NameId::ANONYMOUS, minor_ty, l3, BinderInfo::Default);
                    bb.mk_lam(NameId::ANONYMOUS, mot_ty, l2, BinderInfo::Default)
                };
                let foo_ty = bb.mk_pi(NameId::ANONYMOUS, nat_c, type0, BinderInfo::Default);
                let foo_base_ty = bb.mk_app(foo_c, zero_c);
                let foo_step_ty = {
                    let mot = bb.mk_lam(NameId::ANONYMOUS, box_c, type0, BinderInfo::Default);
                    let foo_v = bb.mk_app(foo_c, b0);
                    let minor = bb.mk_lam(NameId::ANONYMOUS, nat_c, foo_v, BinderInfo::Default);
                    let id_box = bb.mk_lam(NameId::ANONYMOUS, box_c, b0, BinderInfo::Default);
                    let box_zero = bb.mk_app(box_mk_c, zero_c);
                    let major = bb.mk_app(id_box, box_zero);
                    let dom = bb.mk_apps(box_rec_c, &[mot, minor, major]);
                    bb.mk_pi(NameId::ANONYMOUS, dom, foo_base_ty, BinderInfo::Default)
                };
                let box_env_decls = vec![
                    ConstantInfo::Axiom(slean_term::decl::AxiomVal {
                        cval: slean_term::decl::ConstantVal {
                            name: n_nat,
                            level_params: vec![],
                            ty: type0,
                        },
                        is_unsafe: false,
                    }),
                    ConstantInfo::Axiom(slean_term::decl::AxiomVal {
                        cval: slean_term::decl::ConstantVal {
                            name: n_zero,
                            level_params: vec![],
                            ty: nat_c,
                        },
                        is_unsafe: false,
                    }),
                    ConstantInfo::Induct(slean_term::decl::InductiveVal {
                        cval: slean_term::decl::ConstantVal {
                            name: n_box,
                            level_params: vec![],
                            ty: type0,
                        },
                        num_params: 0,
                        num_indices: 0,
                        all: vec![n_box],
                        ctors: vec![n_box_mk],
                        num_nested: 0,
                        is_rec: false,
                        is_unsafe: false,
                        is_reflexive: false,
                    }),
                    ConstantInfo::Ctor(slean_term::decl::ConstructorVal {
                        cval: slean_term::decl::ConstantVal {
                            name: n_box_mk,
                            level_params: vec![],
                            ty: box_mk_ty,
                        },
                        induct: n_box,
                        cidx: 0,
                        num_params: 0,
                        num_fields: 1,
                        is_unsafe: false,
                    }),
                    ConstantInfo::Rec(slean_term::decl::RecursorVal {
                        cval: slean_term::decl::ConstantVal {
                            name: n_box_rec,
                            level_params: vec![n_u],
                            ty: box_rec_ty,
                        },
                        all: vec![n_box],
                        num_params: 0,
                        num_indices: 0,
                        num_motives: 1,
                        num_minors: 1,
                        rules: vec![slean_term::decl::RecursorRule {
                            ctor: n_box_mk,
                            nfields: 1,
                            rhs: box_rec_rhs,
                        }],
                        k: false,
                        is_unsafe: false,
                    }),
                ];
                let frozen_box = store_box.freeze();
                let mut env_box = Env::new();
                for c in box_env_decls {
                    env_box.add(c, 0);
                }
                let mut w2 = Worker::<true, false, slean_kernel::NoLoader>::with_loader(
                    &frozen_box,
                    &env_box,
                    Buffers::new(),
                    &no_load,
                );
                w2.set_stack_room(64 << 20);
                let foo_res = w2
                    .add_inductive_decoded(|_| IndDecl {
                        lparams: vec![],
                        nparams: Some(0),
                        types: vec![IndType {
                            name: n_foo,
                            ty: foo_ty,
                            ctors: vec![
                                IndCtor {
                                    name: n_foo_base,
                                    ty: foo_base_ty,
                                },
                                IndCtor {
                                    name: n_foo_step,
                                    ty: foo_step_ty,
                                },
                            ],
                        }],
                        is_unsafe: false,
                    })
                    .expect("Foo inductive accepted");
                let foo_rec = foo_res
                    .iter()
                    .find(|c| matches!(c, ConstantInfo::Rec(_)))
                    .expect("Foo.rec");
                assert!(
                    !has_proj(w2.block_terms(), foo_rec.cval().ty),
                    "Foo.rec must reduce major premise before structure-eta, leaving no Box.0 projection"
                );
            }
        })
        .expect("spawn")
        .join()
        .expect("the check thread");
}

/// spec 014 FR15: `BlockTc::whnf` preserves `MData` across ALL head reductions — `Proj`,
/// `Quot.lift`, and delta chains deeper than 64 steps — so generated `RecursorVal` types match
/// official Lean's kernel (`leanchecker`).
#[test]
fn add_inductive_whnf_preserves_mdata_through_proj_quot_and_deep_delta() {
    use slean_kernel::env::Env;
    use slean_kernel::loader::{EnvLoader, Loading};
    use slean_kernel::nbe::inductive::{IndCtor, IndDecl, IndType};
    use slean_kernel::nbe::{Buffers, Worker};
    use slean_term::decl::{
        AxiomVal, ConstantInfo, ConstantVal, ConstructorVal, DefinitionSafety, DefinitionVal,
        InductiveVal, QuotKind, QuotVal, ReducibilityHints,
    };
    use slean_term::{
        BinderInfo, DataValue, ExprId, ExprView, KVMap, LevelId, LevelsId, Local, NameId, Store,
        Terms as _, TermsMut as _,
    };

    struct MapLoader(std::collections::HashMap<NameId, ConstantInfo>);
    impl EnvLoader for MapLoader {
        fn load(
            &self,
            name: NameId,
            _local: &mut Local<'_>,
        ) -> Result<Option<ConstantInfo>, String> {
            Ok(self.0.get(&name).cloned())
        }
    }

    let store = Store::new();
    let mut b = store.builder();
    let l0 = LevelId::ZERO;
    let l1 = b.mk_succ(l0);
    let l2 = b.mk_succ(l1);
    let prop = b.mk_sort(l0);
    let type0 = b.mk_sort(l1);
    let type1 = b.mk_sort(l2);
    let type0_to_type0 = b.mk_pi(NameId::ANONYMOUS, type0, type0, BinderInfo::Default);

    let n_nat = b.mk_name_str(NameId::ANONYMOUS, "Nat");
    let n_unit = b.mk_name_str(NameId::ANONYMOUS, "Unit");
    let n_unit_mk = b.mk_name_str(n_unit, "unit");
    let n_pair = b.mk_name_str(NameId::ANONYMOUS, "Pair");
    let n_pair_mk = b.mk_name_str(n_pair, "mk");
    let n_quot = b.mk_name_str(NameId::ANONYMOUS, "Quot");
    let n_quot_mk = b.mk_name_str(n_quot, "mk");
    let n_quot_lift = b.mk_name_str(n_quot, "lift");
    let n_p = b.mk_name_str(NameId::ANONYMOUS, "p");
    let n_q = b.mk_name_str(NameId::ANONYMOUS, "q");

    let e_nat = b.mk_const(n_nat, LevelsId::EMPTY);
    let e_unit = b.mk_const(n_unit, LevelsId::EMPTY);
    let e_unit_mk = b.mk_const(n_unit_mk, LevelsId::EMPTY);
    let e_pair = b.mk_const(n_pair, LevelsId::EMPTY);
    let e_pair_mk = b.mk_const(n_pair_mk, LevelsId::EMPTY);
    let e_quot_mk = b.mk_const(n_quot_mk, LevelsId::EMPTY);
    let e_quot_lift = b.mk_const(n_quot_lift, LevelsId::EMPTY);

    let k_borrowed = b.mk_name_str(NameId::ANONYMOUS, "borrowed");
    let m_borrowed = b.intern_mdata(KVMap(vec![(k_borrowed, DataValue::Bool(true))]));
    let mdata_nat = b.mk_mdata(m_borrowed, e_nat);

    let bvar0 = b.mk_bvar(0);
    let fn_ty = b.mk_pi(NameId::ANONYMOUS, bvar0, prop, BinderInfo::Default);
    let fn_val = b.mk_lam(NameId::ANONYMOUS, type0, fn_ty, BinderInfo::Default);

    let p_val = b.mk_apps(e_pair_mk, &[fn_val, e_unit_mk]);
    let pair_mk_ty = {
        let t1 = b.mk_pi(NameId::ANONYMOUS, e_unit, e_pair, BinderInfo::Default);
        b.mk_pi(NameId::ANONYMOUS, type0_to_type0, t1, BinderInfo::Default)
    };

    let r_inner = b.mk_lam(NameId::ANONYMOUS, e_unit, prop, BinderInfo::Default);
    let r_const = b.mk_lam(NameId::ANONYMOUS, e_unit, r_inner, BinderInfo::Default);
    let f_lift = b.mk_lam(NameId::ANONYMOUS, e_unit, fn_val, BinderInfo::Default);
    let qmk_app = b.mk_apps(e_quot_mk, &[e_unit, r_const, e_unit_mk]);
    let q_val = b.mk_apps(
        e_quot_lift,
        &[e_unit, r_const, type0_to_type0, f_lift, prop, qmk_app],
    );

    let mut map = std::collections::HashMap::new();
    map.insert(
        n_nat,
        ConstantInfo::Axiom(AxiomVal {
            cval: ConstantVal {
                name: n_nat,
                level_params: vec![],
                ty: type0,
            },
            is_unsafe: false,
        }),
    );
    map.insert(
        n_unit,
        ConstantInfo::Induct(InductiveVal {
            cval: ConstantVal {
                name: n_unit,
                level_params: vec![],
                ty: type0,
            },
            num_params: 0,
            num_indices: 0,
            all: vec![n_unit],
            ctors: vec![n_unit_mk],
            num_nested: 0,
            is_rec: false,
            is_unsafe: false,
            is_reflexive: false,
        }),
    );
    map.insert(
        n_unit_mk,
        ConstantInfo::Ctor(ConstructorVal {
            cval: ConstantVal {
                name: n_unit_mk,
                level_params: vec![],
                ty: e_unit,
            },
            induct: n_unit,
            cidx: 0,
            num_params: 0,
            num_fields: 0,
            is_unsafe: false,
        }),
    );
    map.insert(
        n_pair,
        ConstantInfo::Induct(InductiveVal {
            cval: ConstantVal {
                name: n_pair,
                level_params: vec![],
                ty: type1,
            },
            num_params: 0,
            num_indices: 0,
            all: vec![n_pair],
            ctors: vec![n_pair_mk],
            num_nested: 0,
            is_rec: false,
            is_unsafe: false,
            is_reflexive: false,
        }),
    );
    map.insert(
        n_pair_mk,
        ConstantInfo::Ctor(ConstructorVal {
            cval: ConstantVal {
                name: n_pair_mk,
                level_params: vec![],
                ty: pair_mk_ty,
            },
            induct: n_pair,
            cidx: 0,
            num_params: 0,
            num_fields: 2,
            is_unsafe: false,
        }),
    );
    map.insert(
        n_quot_mk,
        ConstantInfo::Quot(QuotVal {
            cval: ConstantVal {
                name: n_quot_mk,
                level_params: vec![],
                ty: type0,
            },
            kind: QuotKind::Ctor,
        }),
    );
    map.insert(
        n_quot_lift,
        ConstantInfo::Quot(QuotVal {
            cval: ConstantVal {
                name: n_quot_lift,
                level_params: vec![],
                ty: type0,
            },
            kind: QuotKind::Lift,
        }),
    );
    map.insert(
        n_p,
        ConstantInfo::Defn(DefinitionVal {
            cval: ConstantVal {
                name: n_p,
                level_params: vec![],
                ty: e_pair,
            },
            value: p_val,
            hints: ReducibilityHints::Regular(1),
            safety: DefinitionSafety::Safe,
            all: vec![n_p],
        }),
    );
    map.insert(
        n_q,
        ConstantInfo::Defn(DefinitionVal {
            cval: ConstantVal {
                name: n_q,
                level_params: vec![],
                ty: type0_to_type0,
            },
            value: q_val,
            hints: ReducibilityHints::Regular(1),
            safety: DefinitionSafety::Safe,
            all: vec![n_q],
        }),
    );

    let mut prev_name = b.mk_name_str(NameId::ANONYMOUS, "D0");
    map.insert(
        prev_name,
        ConstantInfo::Defn(DefinitionVal {
            cval: ConstantVal {
                name: prev_name,
                level_params: vec![],
                ty: type0_to_type0,
            },
            value: fn_val,
            hints: ReducibilityHints::Regular(1),
            safety: DefinitionSafety::Safe,
            all: vec![prev_name],
        }),
    );
    for k in 1..=70u32 {
        let nm = b.mk_name_str(NameId::ANONYMOUS, &format!("D{k}"));
        let prev_e = b.mk_const(prev_name, LevelsId::EMPTY);
        map.insert(
            nm,
            ConstantInfo::Defn(DefinitionVal {
                cval: ConstantVal {
                    name: nm,
                    level_params: vec![],
                    ty: type0_to_type0,
                },
                value: prev_e,
                hints: ReducibilityHints::Regular(k + 1),
                safety: DefinitionSafety::Safe,
                all: vec![nm],
            }),
        );
        prev_name = nm;
    }

    let n_bar_proj = b.mk_name_str(NameId::ANONYMOUS, "BarProj");
    let n_bar_proj_mk = b.mk_name_str(n_bar_proj, "mk");
    let n_bar_quot = b.mk_name_str(NameId::ANONYMOUS, "BarQuot");
    let n_bar_quot_mk = b.mk_name_str(n_bar_quot, "mk");
    let n_bar_d70 = b.mk_name_str(NameId::ANONYMOUS, "BarDelta70");
    let n_bar_d70_mk = b.mk_name_str(n_bar_d70, "mk");
    let ep = b.mk_const(n_p, LevelsId::EMPTY);
    let proj_e = b.mk_proj(n_pair, 0, ep);
    let bar_proj_ty = b.mk_app(proj_e, mdata_nat);
    let eq = b.mk_const(n_q, LevelsId::EMPTY);
    let bar_quot_ty = b.mk_app(eq, mdata_nat);
    let ed70 = b.mk_const(prev_name, LevelsId::EMPTY);
    let bar_d70_ty = b.mk_app(ed70, mdata_nat);
    let cases: Vec<(&str, NameId, NameId, ExprId)> = vec![
        ("proj", n_bar_proj, n_bar_proj_mk, bar_proj_ty),
        ("quot", n_bar_quot, n_bar_quot_mk, bar_quot_ty),
        ("delta70", n_bar_d70, n_bar_d70_mk, bar_d70_ty),
    ];

    let has_mdata = |st: &Local<'_>, root: ExprId| -> bool {
        let mut stack = vec![root];
        let mut seen = std::collections::HashSet::new();
        while let Some(e) = stack.pop() {
            if !seen.insert(e) {
                continue;
            }
            match st.expr_view(e) {
                ExprView::MData(..) => return true,
                ExprView::App(f, a) | ExprView::Lam(_, f, a, _) | ExprView::Pi(_, f, a, _) => {
                    stack.extend([f, a])
                }
                ExprView::Let(_, t, v, body, _) => stack.extend([t, v, body]),
                ExprView::Proj(_, _, x) => stack.push(x),
                _ => {}
            }
        }
        false
    };

    let built: Vec<(&str, IndDecl)> = cases
        .into_iter()
        .map(|(label, n_bar, n_mk, bar_ty)| {
            let e_bar = b.mk_const(n_bar, LevelsId::EMPTY);
            let bv0 = b.mk_bvar(0);
            let bar_n = b.mk_app(e_bar, bv0);
            let mk_ty = b.mk_pi(NameId::ANONYMOUS, e_nat, bar_n, BinderInfo::Default);
            let decl = IndDecl {
                lparams: vec![],
                nparams: Some(0),
                types: vec![IndType {
                    name: n_bar,
                    ty: bar_ty,
                    ctors: vec![IndCtor {
                        name: n_mk,
                        ty: mk_ty,
                    }],
                }],
                is_unsafe: false,
            };
            (label, decl)
        })
        .collect();
    let frozen = store.freeze();
    let env = Env::new();
    let loading = Loading::new(MapLoader(map));

    for (label, decl) in built {
        let mut w: Worker<'_, true, false, MapLoader> =
            Worker::with_loader(&frozen, &env, Buffers::small(), &loading);
        let res = w
            .add_inductive_decoded(|_| decl)
            .unwrap_or_else(|e| panic!("{label}: inductive rejected: {e:?}"));
        let rec = res
            .iter()
            .find(|c| matches!(c, ConstantInfo::Rec(_)))
            .expect("RecursorVal");
        assert!(
            has_mdata(w.block_terms(), rec.cval().ty),
            "{label}: generated RecursorVal.ty lost MData annotation during BlockTc::whnf"
        );
    }
}

/// Gives the two constants `T : Prop` and `t : T`, and says at its end how many it gave.
struct Counting<'c> {
    constants: [ConstantInfo; 2],
    gave: std::cell::Cell<usize>,
    said: &'c std::sync::Mutex<Vec<usize>>,
}

impl EnvLoader for Counting<'_> {
    fn load(&self, name: NameId, _: &mut Local<'_>) -> Result<Option<ConstantInfo>, String> {
        let c = self.constants.iter().find(|c| c.name() == name).cloned();
        self.gave.set(self.gave.get() + usize::from(c.is_some()));
        Ok(c)
    }
}

impl Drop for Counting<'_> {
    fn drop(&mut self) {
        self.said.lock().unwrap().push(self.gave.get());
    }
}

/// spec 014 FR15, FR17: what a check loads goes with it, however many checks a run's worker has before it: no loader gives
/// constants to two of them. And every check is made once.
#[test]
fn what_a_check_loads_goes_with_it() {
    use slean_term::decl::{AxiomVal, ConstantVal, TheoremVal};
    let store = slean_term::Store::new();
    let mut b = store.builder();
    let prop = b.mk_sort(slean_term::LevelId::ZERO);
    let [of_t, t, wrong] = ["T", "t", "wrong"].map(|n| b.mk_name_from_dotted(n));
    let [ty, value] = [of_t, t].map(|n| b.mk_const(n, slean_term::LevelsId::EMPTY));
    let axiom = |name, ty| {
        ConstantInfo::Axiom(AxiomVal {
            cval: ConstantVal {
                name,
                level_params: vec![],
                ty,
            },
            is_unsafe: false,
        })
    };
    let constants = [axiom(of_t, prop), axiom(t, ty)];
    const CHECKS: usize = 300;
    let mut decls: Vec<ExportDecl> = (0..CHECKS)
        .map(|i| {
            let name = b.mk_name_from_dotted(&format!("T.x{i}"));
            ExportDecl::Constant(ConstantInfo::Thm(TheoremVal {
                cval: ConstantVal {
                    name,
                    level_params: vec![],
                    ty,
                },
                value,
                all: vec![name],
            }))
        })
        .collect();
    // (the last one says that `T` is in `T`, and names nothing else)
    if let Some(ExportDecl::Constant(ConstantInfo::Thm(last))) = decls.last_mut() {
        (last.cval.name, last.value) = (wrong, ty);
    }
    let store = store.freeze();
    for threads in [1, 3] {
        let said = std::sync::Mutex::new(Vec::new());
        let make = || Counting {
            constants: constants.clone(),
            gave: 0.into(),
            said: &said,
        };
        let none = Default::default();
        let report = on_threads(threads, || {
            slean_kernel::kcheck::olean_check::check_records_loading(
                &store,
                &decls,
                (0..CHECKS).collect(),
                &none,
                None,
                Default::default(),
                Some(&make),
            )
        });
        let report = report.expect("the environment");
        let wrong: Vec<&str> = report.errors.iter().map(|e| e.name.as_str()).collect();
        assert_eq!(wrong, ["wrong"]);
        let mut said = said.into_inner().unwrap();
        said.sort_unstable();
        // (a thread's last loader is there when no check is left)
        said.retain(|&n| n > 0);
        assert_eq!(said.len(), CHECKS);
        assert_eq!((said[0], said[1], said[CHECKS - 1]), (1, 2, 2), "{said:?}");
    }
}
