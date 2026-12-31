//! `cargo xtask unsafe-report --check`'s ownership check of the ports (spec 002 FR34): a port hands on what
//! it owns, as Lean's compiled code does.
//!
//! A function a port was given, and what a closure captured, are often the program's whole state: the array
//! a loop builds, the map it fills. One reference kept while the rest of the program runs gives that state
//! two owners, and every step after it copies the state: 20,000 pushes in a monad took 0.6 s and 3 GB for
//! stock Lean's 11 ms (Dec 22). Rust has nothing against it: `apply1` borrows its function, and
//! `c[0].clone()` is a value like another. This check has. In `ports/*/src` it finds
//!
//! - **a function applied and kept:** `Closure::from_obj(f).apply1(a)`, whose `f` lives until the call is
//!   over. `into_apply1` gives it up to the call;
//! - **a capture copied that is used once:** `c[0].clone()`, or `Closure::cast_ref(&c[0]).apply1(a)`, where
//!   the function of `Closure::from_fn_with`, `from_monadic_fn_with`, `bind_with`… ([`WITH_CAPTURES`])
//!   that has the captures `c` uses `c[0]` nowhere else, in no loop and in no closure of its own. The
//!   captures are the application's, to take: `c[0].take()`;
//! - **a value read after it was taken.** `take` leaves `box(0)` behind, which is no `Expr` and no `Array`.
//!   So nothing of a slice of captures or of a vector of arguments is read on a path that took it: not the
//!   slot again, not in the next turn of a loop, nor the whole slice;
//! - **a field copied for a function that's applied, of a value that's done with:** `f.into_apply1(s.state().clone())` and
//!   then `s.with_state(x)`, or no more of `s`. The function gets a state that `s` holds, too, and copies it: a loop that
//!   changes an extension's array by `modifyState` took 1.1 s for 40,000 steps, stock Lean 16 ms (Dec 30). `s.update_state(|x|
//!   f.into_apply1(x))` takes the field out first, and so does a pair's `into_pair`.
//!
//! Not seen: a Rust closure inside that takes a capture and runs twice, and slots taken by another name than
//! the slice's: `let d = c`, `let [f, x] = c`, `c.iter_mut()`, `c.get_mut(0)`, a function given all of `c`. Nor a field
//! that was copied before the function is applied (`let x = s.state().clone();`), or that's given to a function of the
//! port's which applies one.

use rayon::prelude::*;
use std::collections::{BTreeSet, HashMap};
use std::path::{Path, PathBuf};
use syn::punctuated::Punctuated;
use syn::spanned::Spanned;
use syn::visit::{self, Visit};
use syn::{Expr, Pat};

/// The functions whose last argument is a function of the captures handed to them, and the captures'
/// place among its parameters.
const WITH_CAPTURES: &[(&str, usize)] = &[
    ("from_fn_with", 0),
    ("from_monadic_fn_with", 1),
    ("bind_with", 0),
    ("map_with", 0),
    ("continuation", 0),
    ("bind_task", 0),
    ("k1", 0),
    ("kn", 0),
];

/// The calls that keep the function they apply.
const KEEPS: &[&str] = &["apply", "apply1", "apply2", "apply3", "apply4", "call"];

/// The errors (`file:line: …`) of the ports under `root`.
pub fn check(root: &Path) -> Result<Vec<String>, String> {
    let mut files: Vec<PathBuf> = Vec::new();
    let ports = root.join("ports");
    for port in std::fs::read_dir(&ports).map_err(|e| format!("{}: {e}", ports.display()))? {
        let port = port.map_err(|e| format!("{}: {e}", ports.display()))?;
        crate::util::walk(&port.path().join("src"), &mut files);
    }
    files.retain(|f| f.extension().is_some_and(|e| e == "rs"));
    files.sort();
    let found: Vec<Vec<String>> = files
        .par_iter()
        .map(|f| {
            let text = std::fs::read_to_string(f).map_err(|e| format!("{}: {e}", f.display()))?;
            let kept = kept(&text).map_err(|e| format!("{}: {e}", f.display()))?;
            let rel = f.strip_prefix(root).unwrap_or(f).display();
            Ok(kept
                .iter()
                .map(|(l, what)| format!("{rel}:{l}: {what} (spec 002 FR34)"))
                .collect())
        })
        .collect::<Result<_, String>>()?;
    let errors = found.concat();
    println!(
        "ownership check (spec 002 FR34): {} file(s) of the ports, {} value(s) kept that a port owns and is done with",
        files.len(),
        errors.len()
    );
    Ok(errors)
}

/// The lines of `source` where a value is kept that could be handed on, or read after it was, with what to
/// write.
fn kept(source: &str) -> Result<Vec<(usize, String)>, syn::Error> {
    let mut v = Ports { found: Vec::new() };
    v.visit_file(&syn::parse_file(source)?);
    v.found.sort();
    v.found.dedup();
    Ok(v.found)
}

/// The expression without parentheses around it.
fn bare(e: &Expr) -> &Expr {
    match e {
        Expr::Paren(p) => bare(&p.expr),
        Expr::Group(g) => bare(&g.expr),
        e => e,
    }
}

/// The last name of the function `e` calls: `from_obj` of `lean_obj::closure::Closure::from_obj`.
fn callee(e: &Expr) -> Option<String> {
    match bare(e) {
        Expr::Path(p) => Some(p.path.segments.last()?.ident.to_string()),
        _ => None,
    }
}

/// Whether `e` is `Closure::<name>`, or `<Closure as Value>::<name>`.
fn of_closure(e: &Expr, name: &str) -> bool {
    let Expr::Path(p) = bare(e) else {
        return false;
    };
    let is_closure = |path: &syn::Path| path.segments.iter().any(|s| s.ident == "Closure");
    let on_type = |q: &syn::QSelf| matches!(&*q.ty, syn::Type::Path(t) if is_closure(&t.path));
    let last = p.path.segments.last();
    last.is_some_and(|s| s.ident == name)
        && (is_closure(&p.path) || p.qself.as_ref().is_some_and(on_type))
}

/// The index of `c[i]`, a number or a constant's name.
fn index_of<'a>(e: &'a Expr, captures: &str) -> Option<(String, &'a syn::ExprIndex)> {
    let Expr::Index(i) = bare(e) else {
        return None;
    };
    let of = matches!(bare(&i.expr), Expr::Path(p) if p.path.is_ident(captures));
    let index = match bare(&i.index) {
        Expr::Lit(syn::ExprLit {
            lit: syn::Lit::Int(n),
            ..
        }) => n.to_string(),
        Expr::Path(p) => p.path.get_ident()?.to_string(),
        _ => return None,
    };
    of.then_some((index, i))
}

/// The arguments of a macro that takes expressions (`vec![…]`, `m!(…)`), if they are such.
fn arguments(m: &syn::Macro) -> Option<Punctuated<Expr, syn::Token![,]>> {
    m.parse_body_with(Punctuated::parse_terminated).ok()
}

/// The `n` of `c[n..]`, the slots from a number on.
fn rest_of(e: &Expr, slots: &str) -> Option<usize> {
    let Expr::Index(i) = bare(e) else {
        return None;
    };
    let of = matches!(bare(&i.expr), Expr::Path(p) if p.path.is_ident(slots));
    let Expr::Range(syn::ExprRange {
        start: Some(from),
        end: None,
        ..
    }) = bare(&i.index)
    else {
        return None;
    };
    match bare(from) {
        Expr::Lit(syn::ExprLit {
            lit: syn::Lit::Int(n),
            ..
        }) if of => n.base10_parse().ok(),
        _ => None,
    }
}

/// The way that a function of Lean's is applied: `apply2`, `into_call`.
fn applies(method: &str) -> bool {
    KEEPS.contains(&method.strip_prefix("into_").unwrap_or(method))
}

/// What's done with a value that a function owns.
#[derive(Clone, PartialEq, Debug)]
enum Done {
    /// A copy of this field is given to a function that's applied, at this line.
    Hands(String, usize),
    /// This field is read, or put in anew (`with_state`).
    Reads(String),
    Puts(String),
    /// Anything else.
    Whole,
}

/// All that's done with the value `of`, in the order in which it's written.
struct Owned {
    of: String,
    done: Vec<Done>,
    /// Whether the expression is an argument of a function that's applied.
    is_given: bool,
    /// The loops and closures around it: what's in one may run more than once.
    again: usize,
}

impl Owned {
    fn new(of: &syn::Ident) -> Owned {
        Owned {
            of: of.to_string(),
            done: vec![],
            is_given: false,
            again: 0,
        }
    }

    fn is_it(&self, e: &Expr) -> bool {
        matches!(bare(e), Expr::Path(p) if p.path.is_ident(&self.of))
    }

    /// The field `f` of `of.f()`.
    fn field<'a>(&self, e: &'a Expr) -> Option<&'a syn::ExprMethodCall> {
        match bare(e) {
            Expr::MethodCall(m) if m.args.is_empty() && self.is_it(&m.receiver) => Some(m),
            _ => None,
        }
    }

    /// The field that `of.with_a(x).with_b(y)` puts in last: `b`.
    fn puts(&self, m: &syn::ExprMethodCall) -> Option<String> {
        let field = m.method.to_string().strip_prefix("with_")?.to_string();
        let is_its = match bare(&m.receiver) {
            Expr::MethodCall(before) => self.puts(before).is_some(),
            e => self.is_it(e),
        };
        is_its.then_some(field)
    }

    /// Those whose field the value still holds while the function runs, and is done with: `is_owned`, or by what's put in anew behind it.
    fn found(self, is_owned: bool) -> Vec<(usize, String)> {
        let its = &self.of;
        let kept = |(i, done): (usize, &Done)| {
            let Done::Hands(field, line) = done else {
                return None;
            };
            let (reads, puts) = (Done::Reads(field.clone()), Done::Puts(field.clone()));
            let later = self.done[i + 1..].iter().take_while(|d| **d != puts);
            let is_put = self.done[i + 1..].contains(&puts);
            let holds = later.clone().any(|d| {
                *d == Done::Whole || *d == reads || matches!(d, Done::Hands(f, _) if f == field)
            });
            ((is_owned || is_put) && !holds).then(|| {
                let what = format!("`{its}.{field}()` is copied for a function that's applied, and `{its}` is done with it: take it out first, `{its}.update_{field}(…)` or `into_pair`");
                (*line, what)
            })
        };
        self.done.iter().enumerate().filter_map(kept).collect()
    }
}

impl<'a> Visit<'a> for Owned {
    fn visit_expr(&mut self, e: &'a Expr) {
        if self.is_it(e) {
            return self.done.push(Done::Whole);
        }
        if let Some(m) = self.field(e) {
            return self.done.push(Done::Reads(m.method.to_string()));
        }
        match e {
            Expr::MethodCall(m) => {
                let method = m.method.to_string();
                if method == "clone"
                    && let Some(f) = self.field(&m.receiver)
                {
                    let (field, line) = (f.method.to_string(), f.method.span().start().line);
                    // (`get_env` and its like are a monad's actions, in a dictionary that everybody has)
                    let hands = self.is_given && self.again == 0 && !field.starts_with("get_");
                    return self.done.push(match hands {
                        true => Done::Hands(field, line),
                        false => Done::Reads(field),
                    });
                }
                if let Some(field) = self.puts(m) {
                    if !self.is_it(&m.receiver) {
                        self.visit_expr(&m.receiver);
                    }
                    m.args.iter().for_each(|a| self.visit_expr(a));
                    return self.done.push(Done::Puts(field));
                }
                self.visit_expr(&m.receiver);
                // (`x.clone().into_obj()` as an argument is one still)
                let was = std::mem::replace(&mut self.is_given, applies(&method));
                m.args.iter().for_each(|a| self.visit_expr(a));
                self.is_given = was;
            }
            Expr::Call(c) => {
                self.visit_expr(&c.func);
                let was = std::mem::replace(&mut self.is_given, false);
                c.args.iter().for_each(|a| self.visit_expr(a));
                self.is_given = was;
            }
            Expr::ForLoop(_) | Expr::While(_) | Expr::Loop(_) => {
                self.again += 1;
                visit::visit_expr(self, e);
                self.again -= 1;
            }
            Expr::Closure(f) => {
                let same = |p: &Pat| matches!(p, Pat::Ident(p) if p.ident == self.of);
                if !f.inputs.iter().any(same) {
                    self.again += 1;
                    self.visit_expr(&f.body);
                    self.again -= 1;
                }
            }
            e => visit::visit_expr(self, e),
        }
    }

    fn visit_macro(&mut self, m: &'a syn::Macro) {
        let Some(args) = arguments(m) else {
            return self.done.push(Done::Whole);
        };
        let mut inner = Owned {
            of: self.of.clone(),
            done: vec![],
            is_given: self.is_given,
            again: self.again,
        };
        args.iter().for_each(|e| inner.visit_expr(e));
        self.done.append(&mut inner.done);
    }
}

struct Ports {
    found: Vec<(usize, String)>,
}

impl Ports {
    /// The function `f` handed to `name`, its captures parameter number `place`.
    fn of_captures(&mut self, name: &str, place: usize, f: &syn::ExprClosure) {
        let Some(Pat::Ident(captures)) = f.inputs.iter().nth(place) else {
            return;
        };
        let mut uses = Uses {
            captures: captures.ident.to_string(),
            again: 0,
            whole: false,
            at: HashMap::new(),
        };
        uses.visit_expr(&f.body);
        if uses.whole {
            return;
        }
        for (index, u) in uses.at {
            if let [Use { kept: Some(line) }] = u[..] {
                let c = &uses.captures;
                self.found.push((
                    line,
                    format!("`{c}[{index}]` is used once by the function of `{name}` and kept: take it, `{c}[{index}].take()`"),
                ));
            }
        }
    }
}

impl<'a> Visit<'a> for Ports {
    /// The values that are made here (`let s = State::from_obj(…)`).
    fn visit_block(&mut self, b: &'a syn::Block) {
        for (i, stmt) in b.stmts.iter().enumerate() {
            let syn::Stmt::Local(l) = stmt else { continue };
            let (Pat::Ident(name), Some(init)) = (&l.pat, &l.init) else {
                continue;
            };
            let Expr::Call(c) = bare(&init.expr) else {
                continue;
            };
            if callee(&c.func).as_deref() == Some("from_obj") {
                let mut its = Owned::new(&name.ident);
                b.stmts[i + 1..].iter().for_each(|s| its.visit_stmt(s));
                self.found.extend(its.found(true));
            }
        }
        visit::visit_block(self, b);
    }

    fn visit_expr_closure(&mut self, f: &'a syn::ExprClosure) {
        let body = |s: &mut Taking| s.visit_expr(&f.body);
        self.found.extend(Taking::of_function(&f.inputs, &body));
        // (whether it's given a value or lent one is said by what it does with it)
        for p in &f.inputs {
            if let Pat::Ident(p) = p {
                let mut its = Owned::new(&p.ident);
                its.visit_expr(&f.body);
                self.found.extend(its.found(false));
            }
        }
        visit::visit_expr_closure(self, f);
    }

    fn visit_item_fn(&mut self, f: &'a syn::ItemFn) {
        self.function(&f.sig, &f.block);
        visit::visit_item_fn(self, f);
    }

    fn visit_impl_item_fn(&mut self, f: &'a syn::ImplItemFn) {
        self.function(&f.sig, &f.block);
        visit::visit_impl_item_fn(self, f);
    }

    fn visit_expr_call(&mut self, c: &'a syn::ExprCall) {
        self.call(callee(&c.func), c.args.last());
        visit::visit_expr_call(self, c);
    }

    fn visit_expr_method_call(&mut self, c: &'a syn::ExprMethodCall) {
        let method = c.method.to_string();
        if KEEPS.contains(&method.as_str())
            && matches!(bare(&c.receiver), Expr::Call(r) if of_closure(&r.func, "from_obj"))
        {
            self.found.push((
                c.method.span().start().line,
                format!("a function applied and kept: give it up to the call, `into_{method}`"),
            ));
        }
        self.call(Some(method), c.args.last());
        visit::visit_expr_method_call(self, c);
    }

    fn visit_macro(&mut self, m: &'a syn::Macro) {
        // (what the visitor finds in `args` it owns: nothing outlives this call)
        if let Some(args) = arguments(m) {
            let mut inner = Ports { found: Vec::new() };
            args.iter().for_each(|e| inner.visit_expr(e));
            self.found.append(&mut inner.found);
        }
    }
}

impl Ports {
    /// A named function: captures are handed to some (`from_fn_with(caps, 1, step)`).
    fn function(&mut self, sig: &syn::Signature, block: &syn::Block) {
        let params = sig.inputs.iter().filter_map(|p| match p {
            syn::FnArg::Typed(t) => Some(&*t.pat),
            syn::FnArg::Receiver(_) => None,
        });
        let found = Taking::of_function(params, &|s| s.visit_block(block));
        self.found.extend(found);
        for p in &sig.inputs {
            if let syn::FnArg::Typed(t) = p
                && let Pat::Ident(p) = &*t.pat
                && !matches!(*t.ty, syn::Type::Reference(_))
            {
                let mut its = Owned::new(&p.ident);
                its.visit_block(block);
                self.found.extend(its.found(true));
            }
        }
    }

    fn call(&mut self, name: Option<String>, last: Option<&Expr>) {
        let (Some(name), Some(Expr::Closure(f))) = (name, last.map(bare)) else {
            return;
        };
        if let Some(&(name, place)) = WITH_CAPTURES.iter().find(|(n, _)| *n == name) {
            self.of_captures(name, place, f);
        }
    }
}

/// One use of a capture: the line it is copied or applied at, when nothing else is done with it.
#[derive(Clone, Copy)]
struct Use {
    kept: Option<usize>,
}

/// The uses of a function's captures in its body.
struct Uses {
    captures: String,
    /// The loops and closures around the expression: what is in one may run more than once.
    again: usize,
    /// Whether the captures are used as a whole (`&c[1..]`, `c.to_vec()`, `rest(c)`).
    whole: bool,
    at: HashMap<String, Vec<Use>>,
}

impl Uses {
    fn note(&mut self, index: String, line: usize) {
        let kept = (self.again == 0).then_some(line);
        self.at.entry(index).or_default().push(Use { kept });
    }

    /// `e` run any number of times.
    fn again(&mut self, visit: impl FnOnce(&mut Self)) {
        self.again += 1;
        visit(self);
        self.again -= 1;
    }
}

impl<'a> Visit<'a> for Uses {
    fn visit_expr(&mut self, e: &'a Expr) {
        // `c[i].clone()` and `Closure::cast_ref(&c[i]).apply1(…)`
        if let Expr::MethodCall(m) = e {
            let method = m.method.to_string();
            if method == "clone"
                && let Some((index, i)) = index_of(&m.receiver, &self.captures)
            {
                return self.note(index, i.span().start().line);
            }
            if KEEPS.contains(&method.as_str())
                && let Expr::Call(f) = bare(&m.receiver)
                && of_closure(&f.func, "cast_ref")
                && let Some(Expr::Reference(r)) = f.args.first()
                && let Some((index, i)) = index_of(&r.expr, &self.captures)
            {
                self.note(index, i.span().start().line);
                return m.args.iter().for_each(|a| self.visit_expr(a));
            }
        }
        if let Some((index, _)) = index_of(e, &self.captures) {
            return self.at.entry(index).or_default().push(Use { kept: None });
        }
        match e {
            Expr::Path(p) if p.path.is_ident(&self.captures) => self.whole = true,
            Expr::ForLoop(l) => {
                self.visit_expr(&l.expr);
                self.again(|s| s.visit_block(&l.body));
            }
            Expr::While(_) | Expr::Loop(_) => self.again(|s| visit::visit_expr(s, e)),
            Expr::Closure(f) => {
                // one with a parameter of the same name has captures of its own
                let same = |p: &Pat| matches!(p, Pat::Ident(p) if p.ident == self.captures);
                if !f.inputs.iter().any(same) {
                    self.again(|s| s.visit_expr(&f.body));
                }
            }
            e => visit::visit_expr(self, e),
        }
    }

    fn visit_macro(&mut self, m: &'a syn::Macro) {
        match arguments(m) {
            Some(args) => {
                let mut inner = Uses {
                    captures: self.captures.clone(),
                    again: self.again,
                    whole: false,
                    at: std::mem::take(&mut self.at),
                };
                args.iter().for_each(|e| inner.visit_expr(e));
                self.whole |= inner.whole;
                self.at = inner.at;
            }
            None => self.whole = true,
        }
    }
}

/// The index of a slot taken by one that is no number and no name (`c[n - 1]`).
const ANY: &str = "?";

/// What a function took from the slots of `slots` on the way to an expression.
struct Taking {
    slots: String,
    taken: BTreeSet<String>,
    /// Whether control has left: after a `return`, a `break`, a `panic!`.
    left: bool,
    /// What was taken where a `break` or a `continue` left the loops, and labelled blocks, around: it is taken
    /// in the next turn, and after them.
    out: BTreeSet<String>,
    found: Vec<(usize, String)>,
}

impl Taking {
    fn new(slots: String) -> Taking {
        Taking {
            slots,
            taken: BTreeSet::new(),
            left: false,
            out: BTreeSet::new(),
            found: Vec::new(),
        }
    }

    /// Slot `index`, or any, is read. (A constant's name may be a slot taken by its number, [`ANY`] any.)
    fn read(&mut self, index: Option<&str>, line: usize) {
        let number = |i: &str| i.parse::<usize>().is_ok();
        let taken = match index {
            Some(i) => (self.taken.iter()).any(|t| t == i || t == ANY || number(t) != number(i)),
            None => !self.taken.is_empty(),
        };
        if taken && !self.left {
            let slots = &self.slots;
            let what = index.map_or(format!("`{slots}`"), |i| format!("`{slots}[{i}]`"));
            self.found.push((
                line,
                format!("{what} is read after something of it was taken"),
            ));
        }
    }

    /// Each of `branches` from here; what one of them took that does not leave is taken after them.
    fn branches<'a>(
        &mut self,
        branches: impl IntoIterator<Item = Box<dyn FnOnce(&mut Self) + 'a>>,
    ) {
        let before = (self.taken.clone(), self.left);
        let (mut taken, mut left) = (BTreeSet::new(), true);
        for b in branches {
            (self.taken, self.left) = before.clone();
            b(self);
            if !self.left {
                taken.append(&mut self.taken);
                left = false;
            }
        }
        (self.taken, self.left) = (taken, left);
    }

    /// `inside`, which a `break` or a `continue` may leave: control is after it then, with what they took.
    fn may_break(&mut self, inside: impl FnOnce(&mut Self)) {
        let outer = std::mem::take(&mut self.out);
        inside(self);
        if std::mem::take(&mut self.left) {
            self.taken.clear();
        }
        let out = std::mem::take(&mut self.out);
        self.taken.extend(out.iter().cloned());
        // (it may be an outer loop that it leaves)
        self.out = outer;
        self.out.extend(out);
    }

    /// `turn` any number of times.
    fn turns<'a>(&mut self, turn: &dyn Fn(&mut Self)) {
        self.branches([
            Box::new(|_: &mut Self| {}) as Box<dyn FnOnce(&mut Self) + '_>,
            Box::new(|s: &mut Self| {
                s.may_break(turn);
                s.may_break(turn);
            }),
        ]);
    }

    /// `body`, a function's of the parameters `params`, each perhaps a slice of slots.
    fn of_function<'a>(
        params: impl IntoIterator<Item = &'a Pat>,
        body: &dyn Fn(&mut Self),
    ) -> Vec<(usize, String)> {
        let mut found = Vec::new();
        for p in params {
            let p = match p {
                Pat::Type(t) => &*t.pat,
                p => p,
            };
            if let Pat::Ident(p) = p {
                let mut path = Taking::new(p.ident.to_string());
                body(&mut path);
                found.append(&mut path.found);
            }
        }
        found
    }
}

impl<'a> Visit<'a> for Taking {
    fn visit_expr(&mut self, e: &'a Expr) {
        if let Expr::MethodCall(m) = e
            && m.method == "take"
            && let Expr::Index(i) = bare(&m.receiver)
            && matches!(bare(&i.expr), Expr::Path(p) if p.path.is_ident(&self.slots))
        {
            let index = index_of(&m.receiver, &self.slots).map(|(index, _)| index);
            self.read(index.as_deref(), i.span().start().line);
            self.taken.insert(index.unwrap_or_else(|| ANY.into()));
            return;
        }
        // `&mut c[i]`: whoever gets it may take what is there
        if let Expr::Reference(r) = e
            && r.mutability.is_some()
            && let Some((index, i)) = index_of(&r.expr, &self.slots)
        {
            self.read(Some(&index), i.span().start().line);
            self.taken.insert(index);
            return;
        }
        // `c[i] = v`: something is there again
        if let Expr::Assign(a) = e
            && let Some((index, _)) = index_of(&a.left, &self.slots)
        {
            self.visit_expr(&a.right);
            self.taken.remove(&index);
            return;
        }
        if let Some((index, i)) = index_of(e, &self.slots) {
            return self.read(Some(&index), i.span().start().line);
        }
        if let Some(from) = rest_of(e, &self.slots)
            && self
                .taken
                .iter()
                .all(|i| i.parse().is_ok_and(|i: usize| i < from))
        {
            return;
        }
        match e {
            Expr::Path(p) if p.path.is_ident(&self.slots) => self.read(None, p.span().start().line),
            Expr::If(i) => {
                self.visit_expr(&i.cond);
                self.branches([
                    Box::new(|s: &mut Self| s.visit_block(&i.then_branch))
                        as Box<dyn FnOnce(&mut Self) + '_>,
                    Box::new(|s: &mut Self| {
                        if let Some((_, e)) = &i.else_branch {
                            s.visit_expr(e);
                        }
                    }),
                ]);
            }
            Expr::Match(m) => {
                self.visit_expr(&m.expr);
                self.branches(m.arms.iter().map(|a| {
                    Box::new(move |s: &mut Self| s.visit_arm(a)) as Box<dyn FnOnce(&mut Self) + '_>
                }));
            }
            Expr::Block(b) if b.label.is_some() => self.may_break(|s| s.visit_block(&b.block)),
            Expr::ForLoop(l) => {
                self.visit_expr(&l.expr);
                self.turns(&|s| s.visit_block(&l.body));
            }
            Expr::While(w) => self.turns(&|s| {
                s.visit_expr(&w.cond);
                s.visit_block(&w.body);
            }),
            Expr::Loop(l) => self.turns(&|s| s.visit_block(&l.body)),
            Expr::Return(_) | Expr::Break(_) | Expr::Continue(_) => {
                visit::visit_expr(self, e);
                if !matches!(e, Expr::Return(_)) && !self.left {
                    self.out.extend(self.taken.iter().cloned());
                }
                self.left = true;
            }
            Expr::Closure(f) => {
                let same = |p: &Pat| matches!(p, Pat::Ident(p) if p.ident == self.slots);
                if !f.inputs.iter().any(same) {
                    // (one that leaves leaves itself only; and it may run twice, whatever takes it)
                    let left = self.left;
                    self.visit_expr(&f.body);
                    self.left = left;
                }
            }
            e => visit::visit_expr(self, e),
        }
    }

    fn visit_local(&mut self, l: &'a syn::Local) {
        let Some(init) = &l.init else { return };
        self.visit_expr(&init.expr);
        if let Some((_, e)) = &init.diverge {
            self.branches([
                Box::new(|_: &mut Self| {}) as Box<dyn FnOnce(&mut Self) + '_>,
                Box::new(|s: &mut Self| {
                    s.visit_expr(e);
                    s.left = true;
                }),
            ]);
        }
    }

    fn visit_macro(&mut self, m: &'a syn::Macro) {
        if let Some(args) = arguments(m) {
            let mut inner = Taking {
                slots: self.slots.clone(),
                taken: std::mem::take(&mut self.taken),
                left: self.left,
                out: std::mem::take(&mut self.out),
                found: Vec::new(),
            };
            args.iter().for_each(|e| inner.visit_expr(e));
            (self.taken, self.out) = (inner.taken, inner.out);
            self.found.append(&mut inner.found);
        }
        let name = m.path.segments.last().map(|s| s.ident.to_string());
        if matches!(
            name.as_deref(),
            Some("panic" | "unreachable" | "todo" | "unimplemented")
        ) {
            self.left = true;
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    const NONE: [usize; 0] = [];

    /// The lines of `body`, one function's, that the check names.
    fn lines(body: &str) -> Vec<usize> {
        let source = format!("fn f() {{\n{body}\n}}");
        let found = kept(&source).unwrap();
        found.iter().map(|(l, _)| l - 1).collect()
    }

    /// spec 002 FR34: a function applied through a borrow of a handle that dies with the call is found,
    /// however its type is written; one given up, or only borrowed, is not.
    #[test]
    fn a_function_applied_and_kept_is_found() {
        let body = "\
Closure::from_obj(f).apply1(a);
lean_obj::closure::Closure::from_obj(f).call(m, vec![]);
<Closure as Value>::from_obj(f)
    .apply(vec![a]);
Closure::from_obj(f).into_apply1(a);
Closure::cast_ref(&f).apply1(a);
let x = vec![Closure::from_obj(f).apply2(a, b)];";
        assert_eq!(lines(body), [1, 2, 4, 7]);
    }

    /// spec 002 FR34: a capture used once and copied is found, in a macro's arguments too; one taken, looked
    /// at, used twice, used in a loop or in a closure of the function's own, or handed on with all the
    /// others is not. A closure inside with captures of its own counts its own.
    #[test]
    fn a_capture_copied_for_its_only_use_is_found() {
        let found = |f: &str| lines(&format!("Closure::from_fn_with(caps, 1, {f});"));
        assert_eq!(found("|c, _| c[0].clone()"), [1]);
        assert_eq!(found("|c, a| g(vec![c[0].clone(), a])"), [1]);
        assert_eq!(found("|c, a| Closure::cast_ref(&c[F]).apply1(a)"), [1]);
        assert_eq!(found("|c, _| c[0].take()"), NONE);
        assert_eq!(found("|c, _| Nat::cast_ref(&c[0]).succ()"), NONE);
        assert_eq!(found("|c, _| pair(c[0].clone(), c[0].clone())"), NONE);
        assert_eq!(found("|c, _| { for x in xs { g(c[0].clone()); } }"), NONE);
        assert_eq!(found("|c, _| { for x in g(c[0].clone()) {} }"), [1]);
        assert_eq!(found("|c, _| all(|x| g(x, c[0].clone()))"), NONE);
        assert_eq!(found("|c, _| g(c[0].clone(), &c[1..])"), NONE);
        let inside = "|c, _| Closure::from_fn_with(vec![c[0].take()], 1, |c, _| c[0].clone())";
        assert_eq!(found(inside), [1]);
        assert_eq!(
            lines(
                "d.bind_with(x, caps, |c, v| h(c[1].clone(), v));\nd.pure_with(x, |c, v| c[1].clone());"
            ),
            [1]
        );
        assert_eq!(
            lines(
                "Closure::from_monadic_fn_with::<MetaFamily>(caps, 0, |m, c, _| run(m, c[0].clone()));"
            ),
            [1]
        );
    }

    /// spec 002 FR34: a field that a function is given while the value it's of still holds it is found, where that's done with it: where it's put in anew, or no more of the value is wanted than
    /// other fields. One of a value that's only lent, that's read again, or that goes on as a whole isn't.
    #[test]
    fn a_field_given_while_its_value_holds_it_is_found() {
        let of = "let s = St::from_obj(s);\n";
        for (after, is_wrong) in [
            (
                "let x = Closure::from_obj(f).into_apply1(s.state().clone());\ns.with_state(x)",
                true,
            ),
            (
                "let x = g.apply2(a, s.state().clone().into_obj());\nh(x)",
                true,
            ),
            (
                "let x = Closure::from_obj(f).into_apply1(s.snd().clone());\nProd::new(s.fst().clone(), x)",
                true,
            ),
            ("let x = f.call(m, vec![s.state().clone()]);\nx", true),
            (
                "let x = f.into_apply1(s.state().clone());\ns.with_state(x).with_state(y)",
                true,
            ),
            (
                "let x = f.into_apply1(s.state().clone());\ng(s.state(), x)",
                false,
            ),
            ("let x = f.into_apply1(s.state().clone());\ng(s, x)", false),
            ("let x = g(s.state().clone());\ns.with_state(x)", false),
            ("s.update_state(|x| f.into_apply1(x))", false),
            ("for a in all { f.apply1(s.state().clone()); }", false),
            ("k.into_apply2(s.get_env().clone(), a)", false),
        ] {
            let expected = if is_wrong { vec![2] } else { vec![] };
            assert_eq!(lines(&format!("{of}{after}")), expected, "{after}");
        }
        let closure = |lent: &str| {
            lines(&format!(
                "m.state().update(|s| {{ let x = f.into_apply1(s.a().clone()); {lent} }});"
            ))
        };
        assert_eq!(closure("s.with_a(x)"), [1]);
        assert_eq!(closure("x"), NONE);
        let of_a_parameter = |ty: &str| {
            kept(&format!(
                "fn g(s: {ty}) -> Obj {{ f.apply1(s.a().clone()) }}"
            ))
            .unwrap()
            .len()
        };
        assert_eq!(["St", "&St"].map(of_a_parameter), [1, 0]);
    }

    /// spec 002 FR34: a slot read on a path that took it is found: again, in the next turn of a loop, or
    /// with the whole slice; one taken in each of several branches, or before one that returns, is not.
    #[test]
    fn a_slot_read_after_it_was_taken_is_found() {
        let found = |f: &str| lines(&format!("g({f});"));
        assert_eq!(found("|c, _| pair(c[0].take(), c[0].clone())"), [1]);
        assert_eq!(found("|c, _| pair(c[0].take(), c[1].take())"), NONE);
        assert_eq!(found("|c, _| { let x = c[1].take(); h(x, &c[1..]) }"), [1]);
        assert_eq!(found("|c, _| { let x = c[1].take(); h(x, c) }"), [1]);
        assert_eq!(found("|c, _| { let x = c[0].take(); h(x, &c[1..]) }"), NONE);
        assert_eq!(
            found("|c, _| { let x = c[1..].len(); h(x, c[0].take()) }"),
            NONE
        );
        assert_eq!(
            found("|c, a| if a { c[0].take() } else { h(c[0].take()) }"),
            NONE
        );
        assert_eq!(
            found("|c, a| { if a { h(c[0].take()); } c[0].take() }"),
            [1]
        );
        assert_eq!(
            found("|c, a| { if a { return c[0].take(); } c[0].take() }"),
            NONE
        );
        assert_eq!(
            found("|c, a| match a { None => c[0].take(), Some(_) => c[0].take() }"),
            NONE
        );
        assert_eq!(
            found("|c, a| { let Some(a) = a else { return c[0].take() }; h(a, c[0].take()) }"),
            NONE
        );
        assert_eq!(found("|c, a| { for x in a { h(x, c[0].take()); } }"), [1]);
        assert_eq!(
            found("|c, a| { for x in c[0].take() { h(x, &c[1]); } }"),
            NONE
        );
        assert_eq!(
            found("|m, c, mut a| run(m, vec![a[0].take(), c[0].take()], a.pop())"),
            [1]
        );
        assert_eq!(
            found("|c, _| g(vec![c[0].take()], |c, _| c[0].take())"),
            NONE
        );
    }

    /// spec 002 FR34: what was taken where a loop or a labelled block is left is taken after it, and in the
    /// next turn; a slot taken by a number, a constant's name or a computed index may be the one read by
    /// another of them; a slot lent (`&mut c[0]`) may have been taken, one stored into holds something again;
    /// and a function with a name is looked through as a closure is.
    #[test]
    fn a_slot_is_taken_on_the_ways_out_of_a_loop_too() {
        let found = |f: &str| lines(&format!("g({f});"));
        for f in [
            "|c, a| { let mut r = a; loop { if p(&r) { r = c[0].take(); break; } } h(r, c[0].clone()) }",
            "|c, a| { while let Some(x) = a.next() { if p(x) { h(c[0].take()); break; } } c[0].clone() }",
            "|c, a| { for x in a { if p(x) { h(c[0].take()); continue; } g(&c[0]); } }",
            "|c, a| { 'k: { if a { h(c[0].take()); break 'k; } } c[0].clone() }",
            "|c, a| { 'k: for x in a { for y in x { if y { h(c[0].take()); continue 'k; } } g(&c[0]); } }",
            "|c, a| pair(c[0].take(), c[F].clone())",
            "|c, a| pair(c[F].take(), c[0].clone())",
            "|c, a| pair(c[n - 1].take(), c[n - 1].clone())",
            "|c, a| { let d = &mut c[0]; let x = d.take(); pair(x, c[0].clone()) }",
            "|c, a| pair(std::mem::replace(&mut c[0], a), c[0].clone())",
        ] {
            assert_eq!(found(f), [1], "{f}");
        }
        for f in [
            "|c, a| { loop { if a { break; } } c[0].take() }",
            "|c, a| { for x in a { if p(x) { return c[0].take(); } } c[0].take() }",
            "|c, a| { let x = c[0].take(); c[0] = h(x); c[0].clone() }",
            "|c, a| pair(c[F].take(), c[G].take())",
        ] {
            assert_eq!(found(f), NONE, "{f}");
        }
        let step = "fn step(c: &mut [Obj], _: Vec<Obj>) -> Obj { pair(c[0].take(), c[0].clone()) }";
        assert_eq!(kept(step).unwrap().len(), 1);
    }

    /// spec 002 FR34: the ports keep nothing they are done with, and read nothing they handed on.
    #[test]
    fn the_ports_hand_on_what_they_own() {
        let errors = check(&crate::util::repo_root()).unwrap();
        assert!(errors.is_empty(), "{}", errors.join("\n"));
    }
}
