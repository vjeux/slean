//! Compare declarations decoded from .olean files with a `leanexport` NDJSON export of the
//! same modules (Lean 4 export format 3.1.0), per declaration, through one `slean-term` store.
//!
//! Temporary O1 harness until `slean-ndjson` (the shared NDJSON reader) lands.
//!
//! usage: cargo run --release -p slean-olean --example oracle_compare -- \
//!            <export.ndjson> --roots=Init,Std,Lean,Lake <search-dir>... [--strip-mdata]
//!
//! The olean side imports the closure of `--roots` from the search directories in Lean's
//! module order and resolves duplicate constants with `finalizeImport`'s rule, so it holds the
//! same constants as the environment `leanexport` exported.
//!
//! What `leanexport` cannot show is normalized away on both sides:
//! - binder names and binder infos (lambda, forall, let): `leanexport` interns expressions up
//!   to Lean's `Expr.eqv`, which ignores them, so it prints the binders of the first
//!   alpha-equivalent expression it met (`--exact-binders` disables the normalization);
//! - mdata values: the export prints them with `repr`; only the keys are compared;
//! - with `--strip-mdata` (an export made without `--export-mdata`), mdata nodes are removed
//!   and `letE.nonDep` is set to false, as `leanexport` does.

use rustc_hash::FxHashMap;
use serde_json::Value;
use slean_olean::Nat;
use slean_olean::closure::{SearchPath, mod_name, open_closure};
use slean_olean::decode::{
    self, ConstantInfo, ConstantVal, DataValue, Decoder, DefinitionSafety, QuotKind, RecursorRule,
    ReducibilityHints, TermSink,
};
use slean_olean::print::expr_string;
use slean_olean::term::TermsSink;
use slean_term::{
    Builder, ExprId, ExprView, LevelId, LevelView, LevelsId, MDataId, NameId, Store, Terms,
};
use std::io::BufRead;
use std::path::{Path, PathBuf};
use std::time::Instant;

type CI = ConstantInfo<NameId, ExprId>;

fn main() {
    let args: Vec<String> = std::env::args().skip(1).collect();
    let strip = args.iter().any(|a| a == "--strip-mdata");
    let alpha = !args.iter().any(|a| a == "--exact-binders");
    let roots: Vec<_> = args
        .iter()
        .find_map(|a| a.strip_prefix("--roots="))
        .expect("--roots=A,B,...")
        .split(',')
        .map(mod_name)
        .collect();
    let pos: Vec<&String> = args.iter().filter(|a| !a.starts_with("--")).collect();
    let export = pos[0];
    let search = SearchPath::new(pos[1..].iter().map(PathBuf::from).collect());

    let store = Store::new();
    let mut b = store.builder();
    let t0 = Instant::now();
    let exported = read_export(
        Path::new(export),
        &mut Strip {
            b: &mut b,
            strip: false,
            alpha,
        },
    );
    eprintln!(
        "export: {} declarations, {:.1?}",
        exported.len(),
        t0.elapsed()
    );

    let t1 = Instant::now();
    let closure = open_closure(&search, &roots).unwrap_or_else(|e| panic!("{e}"));
    let mut decoded: FxHashMap<NameId, (CI, usize)> = FxHashMap::default();
    let (mut dup, mut replaced) = (0usize, 0usize);
    for (fi, m) in closure.iter().enumerate() {
        let mut sink = Strip {
            b: &mut b,
            strip,
            alpha,
        };
        let mut dec = Decoder::new(&m.image, &mut sink);
        let mut cis = Vec::new();
        for &c in &m.data.constants {
            let ci = dec
                .constant(c)
                .unwrap_or_else(|e| panic!("{}: {e}", m.path.display()));
            cis.push(ci);
        }
        drop(dec);
        // `finalizeImport`: a later duplicate replaces the earlier one if it subsumes it; if
        // neither subsumes the other, Lean fails the import.
        for ci in cis {
            let name = *ci.name();
            match decoded.get(&name) {
                None => {
                    decoded.insert(name, (ci, fi));
                }
                Some((prev, _)) => {
                    dup += 1;
                    if subsumes(&b, &decoded, &ci, prev) {
                        replaced += 1;
                        decoded.insert(name, (ci, fi));
                    } else if !subsumes(&b, &decoded, prev, &ci) {
                        panic!(
                            "{}: environment already contains '{}'",
                            m.path.display(),
                            b.name_to_string(name)
                        );
                    }
                }
            }
        }
    }
    eprintln!(
        "oleans: {} modules, {} declarations ({dup} duplicates, {replaced} replaced), {:.1?}",
        closure.len(),
        decoded.len(),
        t1.elapsed()
    );

    let (mut same, mut differ, mut missing) = (0usize, 0usize, 0usize);
    let mut shown = 0;
    for (name, ci) in &exported {
        match decoded.get(name) {
            None => {
                missing += 1;
                if missing <= 10 {
                    eprintln!("missing from oleans: {}", b.name_to_string(*name));
                }
            }
            Some((d, _)) if d == ci => same += 1,
            Some((d, fi)) => {
                differ += 1;
                if shown < 10 {
                    shown += 1;
                    eprintln!(
                        "DIFFERS: {} {} ({})",
                        ci.kind_str(),
                        b.name_to_string(*name),
                        closure[*fi].path.display()
                    );
                    explain(&b, ci, d);
                }
            }
        }
    }
    let not_exported: Vec<NameId> = decoded
        .keys()
        .filter(|n| !exported.contains_key(n))
        .copied()
        .collect();
    let public_not_exported: Vec<String> = not_exported
        .iter()
        .filter(|n| !is_internal(&b, **n))
        .map(|n| b.name_to_string(*n))
        .collect();
    for s in public_not_exported.iter().take(10) {
        eprintln!("not exported but not internal: {s}");
    }
    println!(
        "{} exported declarations: {same} identical, {differ} differ, {missing} missing from \
         oleans; {} olean declarations not in the export ({} of them not internal)",
        exported.len(),
        not_exported.len(),
        public_not_exported.len()
    );
    if differ + missing + public_not_exported.len() > 0 {
        std::process::exit(1);
    }
}

/// Lean's `Name.isInternal`: some string component starts with `_`, or some component is a
/// number.
fn is_internal<T: Terms>(t: &T, n: NameId) -> bool {
    let mut cur = n;
    loop {
        match t.name_view(cur) {
            slean_term::NameView::Anonymous => return false,
            slean_term::NameView::Num(..) => return true,
            slean_term::NameView::Str(p, s) => {
                if t.str(s).starts_with('_') {
                    return true;
                }
                cur = p;
            }
        }
    }
}

/// Port of `subsumesInfo` (lean4 `src/Lean/Environment.lean`): `c1` and `c2` are the same
/// theorem or axiom, `c1` possibly richer. Expression equality is Lean's `Expr.eqv`, which the
/// alpha-normalized store makes `==`.
fn subsumes<T: Terms>(t: &T, map: &FxHashMap<NameId, (CI, usize)>, c1: &CI, c2: &CI) -> bool {
    let (a, b) = (c1.cv(), c2.cv());
    if a.name != b.name || a.ty != b.ty || a.level_params != b.level_params {
        return false;
    }
    match (c1, c2) {
        (ConstantInfo::Thm { all: a1, .. }, ConstantInfo::Thm { all: a2, .. }) => a1 == a2,
        (ConstantInfo::Thm { all, .. }, ConstantInfo::Axiom { cv, is_unsafe }) => {
            all.as_slice() == [cv.name] && !is_unsafe
        }
        (ConstantInfo::Axiom { is_unsafe: u1, .. }, ConstantInfo::Axiom { is_unsafe: u2, .. }) => {
            u1 == u2 && is_prop_cheap(t, map, a.ty)
        }
        _ => false,
    }
}

/// `subsumesInfo.isPropCheap`: `ty = ∀ ..., p xs...` with `p : ∀ args..., Prop`.
fn is_prop_cheap<T: Terms>(t: &T, map: &FxHashMap<NameId, (CI, usize)>, ty: ExprId) -> bool {
    let mut ty = ty;
    while let ExprView::Pi(_, _, body, _) = t.expr_view(ty) {
        ty = body;
    }
    let f = t.app_head(ty);
    let nargs = t.app_num_args(ty);
    let ExprView::Const(n, _) = t.expr_view(f) else {
        return false;
    };
    let Some((decl, _)) = map.get(&n) else {
        return false;
    };
    let mut p = decl.cv().ty;
    for _ in 0..nargs {
        match t.expr_view(p) {
            ExprView::Pi(_, _, body, _) => p = body,
            _ => return false,
        }
    }
    matches!(t.expr_view(p), ExprView::Sort(l) if t.level_view(l) == LevelView::Zero)
}

fn explain<T: Terms>(t: &T, a: &CI, b: &CI) {
    let (ca, cb) = (a.cv(), b.cv());
    if a.kind_str() != b.kind_str() {
        eprintln!("  kind: export {} vs olean {}", a.kind_str(), b.kind_str());
        return;
    }
    if ca.level_params != cb.level_params {
        let show = |v: &[NameId]| v.iter().map(|n| t.name_to_string(*n)).collect::<Vec<_>>();
        eprintln!(
            "  levelParams: {:?} vs {:?}",
            show(&ca.level_params),
            show(&cb.level_params)
        );
    }
    if ca.ty != cb.ty {
        eprintln!("  type export: {}", expr_string(t, ca.ty, 80));
        eprintln!("  type olean:  {}", expr_string(t, cb.ty, 80));
        first_diff(t, ca.ty, cb.ty);
    }
    if let (Some(va), Some(vb)) = (a.value(), b.value())
        && va != vb
    {
        eprintln!("  value export: {}", expr_string(t, *va, 60));
        eprintln!("  value olean:  {}", expr_string(t, *vb, 60));
        first_diff(t, *va, *vb);
    }
    if ca.ty == cb.ty && a.value() == b.value() {
        eprintln!("  other fields: export {a:?}");
        eprintln!("                olean  {b:?}");
    }
}

/// Print the first differing subterms of two expressions.
fn first_diff<T: Terms>(t: &T, a: ExprId, b: ExprId) {
    use ExprView as E;
    let (mut x, mut y) = (a, b);
    loop {
        let (nx, ny) = (t.expr_view(x), t.expr_view(y));
        let pick = |pairs: &[(ExprId, ExprId)]| pairs.iter().copied().find(|(p, q)| p != q);
        let next = match (nx, ny) {
            (E::App(f1, a1), E::App(f2, a2)) => pick(&[(f1, f2), (a1, a2)]),
            (E::Lam(n1, t1, c1, b1), E::Lam(n2, t2, c2, b2))
            | (E::Pi(n1, t1, c1, b1), E::Pi(n2, t2, c2, b2))
                if n1 == n2 && b1 == b2 =>
            {
                pick(&[(t1, t2), (c1, c2)])
            }
            (E::MData(m1, e1), E::MData(m2, e2)) if m1 == m2 => pick(&[(e1, e2)]),
            (E::Let(n1, t1, v1, b1, d1), E::Let(n2, t2, v2, b2, d2)) if n1 == n2 && d1 == d2 => {
                pick(&[(t1, t2), (v1, v2), (b1, b2)])
            }
            (E::Proj(n1, i1, e1), E::Proj(n2, i2, e2)) if n1 == n2 && i1 == i2 => pick(&[(e1, e2)]),
            _ => None,
        };
        match next {
            Some((p, q)) => {
                x = p;
                y = q;
            }
            None => {
                eprintln!("  first diff: {nx:?}  vs  {ny:?}");
                eprintln!(
                    "    {}  vs  {}",
                    expr_string(t, x, 30),
                    expr_string(t, y, 30)
                );
                return;
            }
        }
    }
}

/// Builds into slean-term with the normalizations described in the module docs.
struct Strip<'a, 's> {
    b: &'a mut Builder<'s>,
    strip: bool,
    alpha: bool,
}

impl<'s> Strip<'_, 's> {
    fn sink(&mut self) -> TermsSink<'_, Builder<'s>> {
        TermsSink(&mut *self.b)
    }
}

impl TermSink for Strip<'_, '_> {
    type Name = NameId;
    type Level = LevelId;
    type Levels = LevelsId;
    type Expr = ExprId;
    type MData = MDataId;
    fn name_anon(&mut self) -> NameId {
        NameId::ANONYMOUS
    }
    fn name_str(&mut self, p: NameId, x: &str) -> NameId {
        self.sink().name_str(p, x)
    }
    fn name_num(&mut self, p: NameId, n: u64) -> NameId {
        self.sink().name_num(p, n)
    }
    fn level_zero(&mut self) -> LevelId {
        self.sink().level_zero()
    }
    fn level_succ(&mut self, l: LevelId) -> LevelId {
        self.sink().level_succ(l)
    }
    fn level_max(&mut self, a: LevelId, b: LevelId) -> LevelId {
        self.sink().level_max(a, b)
    }
    fn level_imax(&mut self, a: LevelId, b: LevelId) -> LevelId {
        self.sink().level_imax(a, b)
    }
    fn level_param(&mut self, n: NameId) -> LevelId {
        self.sink().level_param(n)
    }
    fn level_mvar(&mut self, n: NameId) -> LevelId {
        self.sink().level_mvar(n)
    }
    fn levels(&mut self, ls: &[LevelId]) -> LevelsId {
        self.sink().levels(ls)
    }
    fn expr_bvar(&mut self, i: u32) -> ExprId {
        self.sink().expr_bvar(i)
    }
    fn expr_fvar(&mut self, n: NameId) -> ExprId {
        self.sink().expr_fvar(n)
    }
    fn expr_mvar(&mut self, n: NameId) -> ExprId {
        self.sink().expr_mvar(n)
    }
    fn expr_sort(&mut self, l: LevelId) -> ExprId {
        self.sink().expr_sort(l)
    }
    fn expr_const(&mut self, n: NameId, ls: LevelsId) -> ExprId {
        self.sink().expr_const(n, ls)
    }
    fn expr_app(&mut self, f: ExprId, a: ExprId) -> ExprId {
        self.sink().expr_app(f, a)
    }
    fn expr_lam(&mut self, n: NameId, bi: decode::BinderInfo, t: ExprId, b: ExprId) -> ExprId {
        if self.alpha {
            self.sink()
                .expr_lam(NameId::ANONYMOUS, decode::BinderInfo::Default, t, b)
        } else {
            self.sink().expr_lam(n, bi, t, b)
        }
    }
    fn expr_forall(&mut self, n: NameId, bi: decode::BinderInfo, t: ExprId, b: ExprId) -> ExprId {
        if self.alpha {
            self.sink()
                .expr_forall(NameId::ANONYMOUS, decode::BinderInfo::Default, t, b)
        } else {
            self.sink().expr_forall(n, bi, t, b)
        }
    }
    fn expr_let(&mut self, n: NameId, t: ExprId, v: ExprId, b: ExprId, nd: bool) -> ExprId {
        let n = if self.alpha { NameId::ANONYMOUS } else { n };
        let nd = nd && !self.strip;
        self.sink().expr_let(n, t, v, b, nd)
    }
    fn expr_lit_nat(&mut self, n: &Nat) -> ExprId {
        self.sink().expr_lit_nat(n)
    }
    fn expr_lit_str(&mut self, x: &str) -> ExprId {
        self.sink().expr_lit_str(x)
    }
    fn expr_lit_byte_array(&mut self, x: &[u8]) -> ExprId {
        self.sink().expr_lit_byte_array(x)
    }
    fn expr_mdata(&mut self, m: MDataId, e: ExprId) -> ExprId {
        if self.strip {
            e
        } else {
            self.sink().expr_mdata(m, e)
        }
    }
    fn expr_proj(&mut self, n: NameId, i: u32, e: ExprId) -> ExprId {
        self.sink().expr_proj(n, i, e)
    }
    fn mdata(&mut self, kvs: Vec<(NameId, DataValue<NameId>)>) -> MDataId {
        // Keys only: the export prints values with `repr`.
        let keys = kvs
            .into_iter()
            .map(|(k, _)| (k, DataValue::Bool(true)))
            .collect();
        self.sink().mdata(keys)
    }
}

fn parse_nat(s: &str) -> Nat {
    let mut limbs: Vec<u64> = vec![0];
    for ch in s.bytes() {
        let mut carry = (ch - b'0') as u128;
        for l in limbs.iter_mut() {
            let v = (*l as u128) * 10 + carry;
            *l = v as u64;
            carry = v >> 64;
        }
        if carry > 0 {
            limbs.push(carry as u64);
        }
    }
    Nat::from_limbs(&limbs)
}

fn read_export(path: &Path, s: &mut Strip) -> FxHashMap<NameId, CI> {
    let f = std::io::BufReader::with_capacity(1 << 20, std::fs::File::open(path).unwrap());
    let mut names: Vec<NameId> = vec![NameId::ANONYMOUS];
    let mut levels: Vec<LevelId> = vec![LevelId::ZERO];
    let mut exprs: Vec<ExprId> = Vec::new();
    let mut decls = FxHashMap::default();
    let idx = |v: &Value| v.as_u64().unwrap() as usize;
    for line in f.lines() {
        let line = line.unwrap();
        let v: Value = serde_json::from_str(&line).unwrap();
        let o = v.as_object().unwrap();
        if let Some(i) = o.get("in") {
            assert_eq!(idx(i), names.len());
            let n = if let Some(x) = o.get("str") {
                let pre = names[idx(&x["pre"])];
                s.name_str(pre, x["str"].as_str().unwrap())
            } else {
                let x = &o["num"];
                let pre = names[idx(&x["pre"])];
                s.name_num(pre, x["i"].as_u64().unwrap())
            };
            names.push(n);
        } else if let Some(i) = o.get("il") {
            assert_eq!(idx(i), levels.len());
            let l = if let Some(a) = o.get("succ") {
                let a = levels[idx(a)];
                s.level_succ(a)
            } else if let Some(a) = o.get("max") {
                let (x, y) = (levels[idx(&a[0])], levels[idx(&a[1])]);
                s.level_max(x, y)
            } else if let Some(a) = o.get("imax") {
                let (x, y) = (levels[idx(&a[0])], levels[idx(&a[1])]);
                s.level_imax(x, y)
            } else {
                let n = names[idx(&o["param"])];
                s.level_param(n)
            };
            levels.push(l);
        } else if let Some(i) = o.get("ie") {
            assert_eq!(idx(i), exprs.len());
            let e = expr(o, s, &names, &levels, &exprs);
            exprs.push(e);
        } else if !o.contains_key("meta") {
            for ci in decl(o, &names, &exprs) {
                decls.insert(*ci.name(), ci);
            }
        }
    }
    decls
}

fn bi(v: &Value) -> decode::BinderInfo {
    match v.as_str().unwrap() {
        "default" => decode::BinderInfo::Default,
        "implicit" => decode::BinderInfo::Implicit,
        "strictImplicit" => decode::BinderInfo::StrictImplicit,
        "instImplicit" => decode::BinderInfo::InstImplicit,
        b => panic!("binder info {b}"),
    }
}

fn expr(
    o: &serde_json::Map<String, Value>,
    s: &mut Strip,
    names: &[NameId],
    levels: &[LevelId],
    exprs: &[ExprId],
) -> ExprId {
    let n = |v: &Value| names[v.as_u64().unwrap() as usize];
    let e = |v: &Value| exprs[v.as_u64().unwrap() as usize];
    let u32_of = |v: &Value| u32::try_from(v.as_u64().unwrap()).unwrap();
    if let Some(i) = o.get("bvar") {
        return s.expr_bvar(u32_of(i));
    }
    if let Some(l) = o.get("sort") {
        return s.expr_sort(levels[l.as_u64().unwrap() as usize]);
    }
    if let Some(c) = o.get("const") {
        let us: Vec<LevelId> = c["us"]
            .as_array()
            .unwrap()
            .iter()
            .map(|u| levels[u.as_u64().unwrap() as usize])
            .collect();
        let ls = s.levels(&us);
        return s.expr_const(n(&c["name"]), ls);
    }
    if let Some(a) = o.get("app") {
        return s.expr_app(e(&a["fn"]), e(&a["arg"]));
    }
    if let Some(a) = o.get("lam") {
        return s.expr_lam(
            n(&a["name"]),
            bi(&a["binderInfo"]),
            e(&a["type"]),
            e(&a["body"]),
        );
    }
    if let Some(a) = o.get("forallE") {
        return s.expr_forall(
            n(&a["name"]),
            bi(&a["binderInfo"]),
            e(&a["type"]),
            e(&a["body"]),
        );
    }
    if let Some(a) = o.get("letE") {
        return s.expr_let(
            n(&a["name"]),
            e(&a["type"]),
            e(&a["value"]),
            e(&a["body"]),
            a["nondep"].as_bool().unwrap(),
        );
    }
    if let Some(a) = o.get("proj") {
        return s.expr_proj(n(&a["typeName"]), u32_of(&a["idx"]), e(&a["struct"]));
    }
    if let Some(x) = o.get("natVal") {
        return s.expr_lit_nat(&parse_nat(x.as_str().unwrap()));
    }
    if let Some(x) = o.get("strVal") {
        return s.expr_lit_str(x.as_str().unwrap());
    }
    if let Some(a) = o.get("mdata") {
        // Keys are printed with `Name.toString`: digit-only components are numbers.
        let mut keys = Vec::new();
        for (k, _) in a["data"].as_object().unwrap() {
            let mut cur = NameId::ANONYMOUS;
            for comp in k.split('.') {
                cur = match comp.parse::<u64>() {
                    Ok(v) if comp.bytes().all(|c| c.is_ascii_digit()) => s.name_num(cur, v),
                    _ => s.name_str(cur, comp),
                };
            }
            keys.push((cur, DataValue::Bool(true)));
        }
        let m = s.mdata(keys);
        return s.expr_mdata(m, e(&a["expr"]));
    }
    panic!("unknown expr {o:?}");
}

fn decl(o: &serde_json::Map<String, Value>, names: &[NameId], exprs: &[ExprId]) -> Vec<CI> {
    let n = |v: &Value| names[v.as_u64().unwrap() as usize];
    let e = |v: &Value| exprs[v.as_u64().unwrap() as usize];
    let ns = |v: &Value| -> Vec<NameId> { v.as_array().unwrap().iter().map(n).collect() };
    let nat = |v: &Value| v.as_u64().unwrap();
    let flag = |v: &Value| v.as_bool().unwrap();
    let cv = |a: &Value| ConstantVal {
        name: n(&a["name"]),
        level_params: ns(&a["levelParams"]),
        ty: e(&a["type"]),
    };
    if let Some(a) = o.get("axiom") {
        return vec![ConstantInfo::Axiom {
            cv: cv(a),
            is_unsafe: flag(&a["isUnsafe"]),
        }];
    }
    if let Some(a) = o.get("def") {
        let hints = match &a["hints"] {
            Value::String(s) if s == "opaque" => ReducibilityHints::Opaque,
            Value::String(s) if s == "abbrev" => ReducibilityHints::Abbrev,
            h => ReducibilityHints::Regular(h["regular"].as_u64().unwrap() as u32),
        };
        let safety = match a["safety"].as_str().unwrap() {
            "unsafe" => DefinitionSafety::Unsafe,
            "safe" => DefinitionSafety::Safe,
            _ => DefinitionSafety::Partial,
        };
        return vec![ConstantInfo::Defn {
            cv: cv(a),
            value: e(&a["value"]),
            hints,
            safety,
            all: ns(&a["all"]),
        }];
    }
    if let Some(a) = o.get("thm") {
        return vec![ConstantInfo::Thm {
            cv: cv(a),
            value: e(&a["value"]),
            all: ns(&a["all"]),
        }];
    }
    if let Some(a) = o.get("opaque") {
        return vec![ConstantInfo::Opaque {
            cv: cv(a),
            value: e(&a["value"]),
            is_unsafe: flag(&a["isUnsafe"]),
            all: ns(&a["all"]),
        }];
    }
    if let Some(a) = o.get("quot") {
        let kind = match a["kind"].as_str().unwrap() {
            "type" => QuotKind::Type,
            "ctor" => QuotKind::Ctor,
            "lift" => QuotKind::Lift,
            _ => QuotKind::Ind,
        };
        return vec![ConstantInfo::Quot { cv: cv(a), kind }];
    }
    if let Some(a) = o.get("inductive") {
        let mut out = Vec::new();
        for t in a["types"].as_array().unwrap() {
            out.push(ConstantInfo::Induct {
                cv: cv(t),
                num_params: nat(&t["numParams"]),
                num_indices: nat(&t["numIndices"]),
                all: ns(&t["all"]),
                ctors: ns(&t["ctors"]),
                num_nested: nat(&t["numNested"]),
                is_rec: flag(&t["isRec"]),
                is_unsafe: flag(&t["isUnsafe"]),
                is_impredicative: flag(&t["isImpredicative"]),
                is_k: flag(&t["isK"]),
                has_projections: flag(&t["hasProjections"]),
                has_eta: flag(&t["hasEta"]),
                has_large_elim: flag(&t["hasLargeElim"]),
            });
        }
        for c in a["ctors"].as_array().unwrap() {
            out.push(ConstantInfo::Ctor {
                cv: cv(c),
                induct: n(&c["induct"]),
                cidx: nat(&c["cidx"]),
                num_params: nat(&c["numParams"]),
                num_fields: nat(&c["numFields"]),
                is_unsafe: flag(&c["isUnsafe"]),
            });
        }
        for r in a["recs"].as_array().unwrap() {
            out.push(ConstantInfo::Rec {
                cv: cv(r),
                all: ns(&r["all"]),
                num_params: nat(&r["numParams"]),
                num_indices: nat(&r["numIndices"]),
                num_motives: nat(&r["numMotives"]),
                num_minors: nat(&r["numMinors"]),
                rules: r["rules"]
                    .as_array()
                    .unwrap()
                    .iter()
                    .map(|x| RecursorRule {
                        ctor: n(&x["ctor"]),
                        nfields: nat(&x["nfields"]),
                        rhs: e(&x["rhs"]),
                    })
                    .collect(),
                k: flag(&r["k"]),
                is_unsafe: flag(&r["isUnsafe"]),
            });
        }
        return out;
    }
    panic!("unknown declaration {o:?}");
}
