//! Port of Lake's `Lake.CLI.Shake` (`src/lake/Lake/CLI/Shake.lean`): `lake shake`, the import
//! minimizer. It checks the selected modules (and all their dependencies) for unused imports by
//! looking at the constants and recorded extra uses of their `.olean`s, reports them, and with
//! `--fix` rewrites the source headers. Lake code is not under a heartbeat budget.
//!
//! Module-index sets (`Bitset`, a `Nat` in Lean) are limb vectors here, and the checker's hash
//! maps Rust maps: the original only looks them up, never iterates them, so their order does not
//! show. Layouts (IR): `Args` holds `mods`, `onlyMods`, `addDownstream?` and the bytes
//! `keepImplied`, `keepPrefix`, `keepPublic`, `addPublic`, `force`, `githubStyle`, `explain`,
//! `trace`, `fix`; an `Import` `module` and the bytes `importAll`, `isExported`, `isMeta`;
//! `NeedsKind` `isExported`, `isMeta` (bytes); `Needs` its four bitsets.

use std::collections::HashMap;

use lean_obj::{LArray, LString, Nat, Obj, Value};
use lean_types::Option as LOption;
use lean_types::containers::{ListApi, OptionApi, ProdApi};
use lean_types::init::prelude::{InhabitedApi, Name, NameApi, NameView};
use lean_types::init::system::file_path::{FilePath, FilePathApi};
use lean_types::init::system::io_error::Error as IoError;
use lean_types::lean::environment::{EnvironmentHeaderApi, LeanEnvironment};

fn field(o: &Obj, i: usize) -> &Obj {
    o.ctor().expect("a structure").field(i)
}

fn byte(o: &Obj, i: usize) -> u8 {
    o.ctor().expect("a structure").u8(i)
}

// ----- Bitset, NeedsKind, Needs

/// `Lake.Shake.Bitset`: a set of module indices (the bits of a `Nat`).
#[derive(Clone, Default, PartialEq, Eq, Debug)]
pub struct Bitset(Vec<u64>);

impl Bitset {
    fn trim(mut self) -> Self {
        while self.0.last() == Some(&0) {
            self.0.pop();
        }
        self
    }

    /// `{i}`.
    fn single(i: usize) -> Self {
        let mut v = vec![0; i / 64 + 1];
        v[i / 64] |= 1 << (i % 64);
        Bitset(v)
    }

    /// `s.has i` (`Nat.testBit`).
    pub fn has(&self, i: usize) -> bool {
        self.0.get(i / 64).is_some_and(|l| l >> (i % 64) & 1 == 1)
    }

    fn zip(&self, o: &Bitset, f: impl Fn(u64, u64) -> u64) -> Bitset {
        let n = self.0.len().max(o.0.len());
        let get = |v: &Vec<u64>, i: usize| v.get(i).copied().unwrap_or(0);
        Bitset((0..n).map(|i| f(get(&self.0, i), get(&o.0, i))).collect()).trim()
    }

    /// `a ∪ b`.
    pub fn union(&self, o: &Bitset) -> Bitset {
        self.zip(o, |a, b| a | b)
    }

    /// `a ∩ b`.
    pub fn inter(&self, o: &Bitset) -> Bitset {
        self.zip(o, |a, b| a & b)
    }

    /// `a ^^^ b`.
    pub fn xor(&self, o: &Bitset) -> Bitset {
        self.zip(o, |a, b| a ^ b)
    }

    /// The `Nat` of the set.
    pub fn to_nat(&self) -> Nat {
        Nat::from_limbs(&self.0)
    }

    /// The set of a `Nat`.
    pub fn of_nat(n: &Nat) -> Bitset {
        match n.limbs() {
            Some(l) => Bitset(l.to_vec()).trim(),
            None => Bitset(vec![n.to_u64().expect("a small number")]).trim(),
        }
    }
}

/// `Lake.Shake.NeedsKind`: the kind of a module dependency.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub struct NeedsKind {
    pub is_exported: bool,
    pub is_meta: bool,
}

impl NeedsKind {
    pub const PUB: NeedsKind = NeedsKind {
        is_exported: true,
        is_meta: false,
    };
    pub const PRIV: NeedsKind = NeedsKind {
        is_exported: false,
        is_meta: false,
    };
    pub const META_PUB: NeedsKind = NeedsKind {
        is_exported: true,
        is_meta: true,
    };
    pub const META_PRIV: NeedsKind = NeedsKind {
        is_exported: false,
        is_meta: true,
    };
    /// `NeedsKind.all`, in its order.
    pub const ALL: [NeedsKind; 4] = [Self::PUB, Self::PRIV, Self::META_PUB, Self::META_PRIV];

    /// `NeedsKind.ofImport imp`.
    pub fn of_import(imp: &Import) -> NeedsKind {
        NeedsKind {
            is_exported: imp.is_exported,
            is_meta: imp.is_meta,
        }
    }

    /// The Lean value (a structure of two bytes).
    pub fn to_obj(self) -> Obj {
        Obj::new_ctor(0, [], 2)
            .u8(0, u8::from(self.is_exported))
            .u8(1, u8::from(self.is_meta))
            .finish()
    }

    /// The kind of a Lean value.
    pub fn of_obj(o: &Obj) -> NeedsKind {
        NeedsKind {
            is_exported: byte(o, 0) != 0,
            is_meta: byte(o, 1) != 0,
        }
    }
}

/// `Lake.Shake.Needs`: a set of module indices per dependency kind.
#[derive(Clone, Default, Debug)]
pub struct Needs {
    pub pub_: Bitset,
    pub priv_: Bitset,
    pub meta_pub: Bitset,
    pub meta_priv: Bitset,
}

impl Needs {
    /// `needs.get k`.
    pub fn get(&self, k: NeedsKind) -> &Bitset {
        match (k.is_exported, k.is_meta) {
            (true, false) => &self.pub_,
            (false, false) => &self.priv_,
            (true, true) => &self.meta_pub,
            (false, true) => &self.meta_priv,
        }
    }

    fn get_mut(&mut self, k: NeedsKind) -> &mut Bitset {
        match (k.is_exported, k.is_meta) {
            (true, false) => &mut self.pub_,
            (false, false) => &mut self.priv_,
            (true, true) => &mut self.meta_pub,
            (false, true) => &mut self.meta_priv,
        }
    }

    /// `needs.has k i`.
    pub fn has(&self, k: NeedsKind, i: usize) -> bool {
        self.get(k).has(i)
    }

    /// `needs.set k s`.
    pub fn set(mut self, k: NeedsKind, s: Bitset) -> Needs {
        *self.get_mut(k) = s;
        self
    }

    /// `needs.union k s`.
    pub fn union(mut self, k: NeedsKind, s: &Bitset) -> Needs {
        let u = self.get(k).union(s);
        *self.get_mut(k) = u;
        self
    }

    /// `needs.sub k s`: `s' ^^^ (s' ∩ s)`.
    pub fn sub(mut self, k: NeedsKind, s: &Bitset) -> Needs {
        let cur = self.get(k).clone();
        *self.get_mut(k) = cur.xor(&cur.inter(s));
        self
    }

    /// The Lean value (four `Nat`s).
    pub fn to_obj(&self) -> Obj {
        Obj::new_ctor(
            0,
            [
                self.pub_.to_nat().into_obj(),
                self.priv_.to_nat().into_obj(),
                self.meta_pub.to_nat().into_obj(),
                self.meta_priv.to_nat().into_obj(),
            ],
            0,
        )
        .finish()
    }

    /// The needs of a Lean value.
    pub fn of_obj(o: &Obj) -> Needs {
        let b = |i| Bitset::of_nat(Nat::cast_ref(field(o, i)));
        Needs {
            pub_: b(0),
            priv_: b(1),
            meta_pub: b(2),
            meta_priv: b(3),
        }
    }
}

/// `Lean.Import`.
#[derive(Clone, PartialEq, Eq, Hash, Debug)]
pub struct Import {
    pub module: Name,
    pub import_all: bool,
    pub is_exported: bool,
    pub is_meta: bool,
}

impl Import {
    /// The import of a Lean value.
    pub fn of_obj(o: &Obj) -> Import {
        Import {
            module: Name::cast_ref(field(o, 0)).clone(),
            import_all: byte(o, 0) != 0,
            is_exported: byte(o, 1) != 0,
            is_meta: byte(o, 2) != 0,
        }
    }

    /// The Lean value.
    pub fn to_obj(&self) -> Obj {
        Obj::new_ctor(0, [self.module.clone().into_obj()], 3)
            .u8(0, u8::from(self.import_all))
            .u8(1, u8::from(self.is_exported))
            .u8(2, u8::from(self.is_meta))
            .finish()
    }

    /// `{ k with module }`: an import of kind `k`.
    pub fn of_kind(k: NeedsKind, module: Name) -> Import {
        Import {
            module,
            import_all: false,
            is_exported: k.is_exported,
            is_meta: k.is_meta,
        }
    }
}

impl std::fmt::Display for Import {
    /// `instance : ToString Import`.
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(
            f,
            "{}{}import {}{}",
            if self.is_exported { "public " } else { "" },
            if self.is_meta { "meta " } else { "" },
            if self.import_all { "all " } else { "" },
            name_string(&self.module)
        )
    }
}

/// `toString` of an array of imports: `#[a, b]`.
fn imports_string(imps: &[Import]) -> String {
    format!(
        "#[{}]",
        imps.iter()
            .map(|i| i.to_string())
            .collect::<Vec<_>>()
            .join(", ")
    )
}

/// `toString n`.
fn name_string(n: &Name) -> String {
    slean_init::core_data::init::data::to_string::name::name_to_string(n.clone(), true)
        .as_str()
        .to_string()
}

/// `Lake.Shake.addTransitiveImps transImps imp j impTransImps` (private): `transImps` with the
/// transitive dependencies of importing module `j` (whose own are `impTransImps`) by `imp`.
pub fn add_transitive_imps(trans_imps: Needs, imp: &Import, j: usize, imp_trans: &Needs) -> Needs {
    use NeedsKind as K;
    let mut t = trans_imps;
    let jj = Bitset::single(j);
    // `j ∈ transDeps[i].pub` if `i -(public import)->+ j`
    if imp.is_exported && !imp.is_meta {
        t = t.union(K::PUB, &jj).union(K::PUB, imp_trans.get(K::PUB));
    }
    if !imp.is_exported && !imp.is_meta {
        t = t.union(K::PRIV, &jj).union(K::PRIV, imp_trans.get(K::PUB));
        if imp.import_all {
            t = t.union(
                K::PRIV,
                &imp_trans.get(K::PUB).union(imp_trans.get(K::PRIV)),
            );
        }
    }
    if imp.is_exported {
        t = t.union(K::META_PUB, imp_trans.get(K::META_PUB));
        if imp.is_meta {
            t = t.union(K::META_PUB, &jj).union(
                K::META_PUB,
                &imp_trans.get(K::PUB).union(imp_trans.get(K::META_PUB)),
            );
        }
    }
    if !imp.is_exported {
        if imp.is_meta {
            t = t.union(K::META_PRIV, &jj).union(
                K::META_PRIV,
                &imp_trans.get(K::PUB).union(imp_trans.get(K::META_PUB)),
            );
        }
        if imp.import_all {
            t = t.union(
                K::META_PRIV,
                &imp_trans
                    .get(K::META_PUB)
                    .union(imp_trans.get(K::META_PRIV)),
            );
        } else {
            t = t.union(K::META_PRIV, imp_trans.get(K::META_PUB));
        }
    }
    t
}

/// The last string component of a name (`getString!`), if the name is a string.
fn last_string(n: &Name) -> Option<String> {
    match n.view() {
        NameView::Str { str, .. } => Some(str.as_str().to_string()),
        _ => None,
    }
}

/// `Lake.Shake.isDeclMeta' env declName` (private): whether a declaration is `meta` (a matcher
/// or `_unsafe_rec` by its parent's).
pub fn is_decl_meta_prime(env: &LeanEnvironment, decl: &Name) -> bool {
    let infer_for = match last_string(decl) {
        Some(s) if s.starts_with("match_") || s == "_unsafe_rec" => {
            slean_lean::data::data::name::get_prefix(decl)
        }
        _ => decl.clone(),
    };
    slean_lean::compiler_ir::compiler::meta_attr::is_marked_meta(env.clone(), infer_for.clone())
        || slean_lean::compiler_ir::compiler::meta_attr::is_decl_meta(env.clone(), &infer_for)
}

// ----- The checker's state

/// A name as a Rust map key (`Hashable Name`, `BEq Name`).
#[derive(Clone)]
pub struct NameKey(pub Name);

impl PartialEq for NameKey {
    fn eq(&self, o: &NameKey) -> bool {
        lean_types::externs::init::prelude::name_beq(&self.0, &o.0)
    }
}

impl Eq for NameKey {}

impl std::hash::Hash for NameKey {
    fn hash<H: std::hash::Hasher>(&self, h: &mut H) {
        h.write_u64(
            <lean_types::init::prelude::kinds::Name as lean_obj::HashEq>::lean_hash(
                self.0.as_obj(),
            ),
        );
    }
}

/// `Lake.Shake.Edits`: per module, the imports to remove and to add.
pub type Edits = HashMap<NameKey, (Vec<Import>, Vec<Import>)>;

/// `Lake.Shake.Reasons`: why a dependency was added beyond constant references.
pub type Reasons = HashMap<(usize, NeedsKind), String>;

/// `Lake.Shake.Explanations`: a use-def declaration pair per dependency, or `None` for a recorded
/// extra use.
pub type Explanations = HashMap<(usize, NeedsKind), Option<(Name, Name)>>;

/// `Lake.Shake.State`: the checker's state.
pub struct State {
    pub env: LeanEnvironment,
    pub trans_deps: Vec<Needs>,
    pub trans_deps_orig: Vec<Needs>,
    pub preserve: Needs,
    pub edits: Edits,
    /// `reservedNames`, memoized per name (a constant of the environment with a reserved name)
    reserved: std::cell::RefCell<HashMap<NameKey, bool>>,
    /// `indirectModUses`: the extension's `Std.HashMap Name (Array ModuleIdx)`
    indirect_mod_uses: Obj,
    pub mod_names: Vec<Name>,
}

impl State {
    /// `{ env }`: the state's defaults over an environment.
    pub fn new(env: LeanEnvironment, indirect_mod_uses: Obj) -> State {
        let header = slean_lean::env::environment::header(&env);
        let mod_names = lean_types::lean::environment::EnvironmentHeaderApi::module_names(&header)
            .clone()
            .iter()
            .cloned()
            .collect();
        State {
            env,
            trans_deps: Vec::new(),
            trans_deps_orig: Vec::new(),
            preserve: Needs::default(),
            edits: HashMap::new(),
            reserved: std::cell::RefCell::new(HashMap::new()),
            indirect_mod_uses,
            mod_names,
        }
    }

    /// `State.mods`: the environment's module data.
    pub fn mods(&self) -> LArray<Obj> {
        LArray::from_obj(
            slean_lean::env::environment::header(&self.env)
                .module_data()
                .clone()
                .into_obj(),
        )
    }

    /// `s.reservedNames.contains c`.
    fn is_reserved(&self, c: &Name) -> bool {
        let key = NameKey(c.clone());
        if let Some(b) = self.reserved.borrow().get(&key) {
            return *b;
        }
        let b = slean_lean::env::environment::contains(self.env.clone(), c.clone(), false)
            && slean_lean::env::resolve_name::is_reserved_name(self.env.clone(), c.clone());
        self.reserved.borrow_mut().insert(key, b);
        b
    }

    /// `s.indirectModUses[c]?.getD #[]`.
    fn indirect_uses(&self, c: &Name) -> Vec<usize> {
        use slean_rt::containers::hash_map::HashMapExt;
        let m = lean_types::lean_std::data::hash_map::basic::HashMap::<Name, Obj>::cast_ref(
            &self.indirect_mod_uses,
        );
        m.get(c)
            .map(|a| {
                LArray::<Nat>::cast_ref(a)
                    .iter()
                    .map(|n| n.to_u64().expect("an index") as usize)
                    .collect()
            })
            .unwrap_or_default()
    }

    /// `env.getModuleIdx? m |>.get!`.
    fn module_idx(&self, m: &Name) -> usize {
        slean_lean::env::environment::get_module_idx_q(&self.env, m)
            .get()
            .and_then(|n| n.to_u64())
            .expect("an imported module") as usize
    }

    /// `env.getModuleIdxFor? c`.
    fn module_idx_for(&self, c: &Name) -> Option<usize> {
        slean_lean::env::environment::get_module_idx_for_q(&self.env, c)
            .get()
            .and_then(|n| n.to_u64())
            .map(|n| n as usize)
    }

    /// The imports of module `i`.
    fn imports(&self, i: usize) -> Vec<Import> {
        let mods = self.mods();
        let m = mods.get(i).expect("a module");
        LArray::<Obj>::cast_ref(field(m, 0))
            .iter()
            .map(Import::of_obj)
            .collect()
    }
}

/// `Lake.Shake.getDepConstName? s ref` (private): the declaration a constant reference counts
/// as, if any (reserved names are re-generated in place; `_simp_…` constants count as their
/// base declaration).
pub fn get_dep_const_name_q(s: &State, r: &Name) -> Option<Name> {
    if s.is_reserved(r) {
        return None;
    }
    match last_string(r) {
        Some(st) if st.starts_with("_simp_") => Some(slean_lean::data::data::name::get_prefix(r)),
        _ => Some(r.clone()),
    }
}

/// The constants of module `i` with their kinds: `(name, k, type, value?)` where `value?` is
/// the value and its kind, as `calcNeeds` and `getExplanations` visit them.
fn module_constants(
    s: &State,
    i: usize,
) -> Vec<(
    Name,
    NeedsKind,
    lean_types::lean::expr::Expr,
    Option<(NeedsKind, lean_types::lean::expr::Expr)>,
)> {
    let env = &s.env;
    let exporting = slean_lean::env::environment::set_exporting(env.clone(), true);
    let mods = s.mods();
    let m = mods.get(i).expect("a module");
    let mut out = Vec::new();
    for ci in LArray::<lean_types::lean::declaration::ConstantInfo>::cast_ref(field(m, 2)).iter() {
        let name = slean_lean::data::vocab::declaration::ci_name(ci);
        // `structure`s are exported even when private: hence the guard.
        let pub_ci = if slean_lean::core::private_name::is_private_name(&name) {
            None
        } else {
            slean_lean::env::environment::find_q(exporting.clone(), name.clone(), false)
                .get()
                .cloned()
        };
        let k = NeedsKind {
            is_exported: pub_ci.is_some(),
            is_meta: is_decl_meta_prime(env, &name),
        };
        let ty = slean_lean::data::vocab::declaration::ci_type(ci);
        let value = slean_lean::data::vocab::declaration::value_q(ci.clone(), true)
            .get()
            .cloned()
            .map(|e| {
                // Type and value have the same visibility under `meta`.
                let k2 = if k.is_meta {
                    k
                } else if pub_ci
                    .as_ref()
                    .is_some_and(|c| slean_lean::data::vocab::declaration::has_value(c, true))
                {
                    NeedsKind::PUB
                } else {
                    NeedsKind::PRIV
                };
                (k2, e)
            });
        out.push((name, k, ty, value));
    }
    out
}

/// The extra uses recorded for module `i`: `(module index, kind)`.
fn extra_uses(s: &State, i: usize) -> Vec<(usize, NeedsKind)> {
    slean_lean::env::extra_mod_uses::get_extra_mod_uses(&s.env, &Nat::from_u64(i as u64))
        .iter()
        .map(|u| {
            let o = u.as_obj();
            let j = s.module_idx(Name::cast_ref(field(o, 0)));
            // `{ use with }`: `isExported`, `isMeta` (bytes 0 and 1)
            (
                j,
                NeedsKind {
                    is_exported: byte(o, 0) != 0,
                    is_meta: byte(o, 1) != 0,
                },
            )
        })
        .collect()
}

/// `Lake.Shake.calcNeeds s i` (private): the needs of module `i` from its constants and recorded
/// extra uses.
pub fn calc_needs(s: &State, i: usize) -> Needs {
    let mut needs = Needs::default();
    for (_, k, ty, value) in module_constants(s, i) {
        needs = calc_needs_visit_expr(s, i, k, ty, needs);
        if let Some((k2, e)) = value {
            needs = calc_needs_visit_expr(s, i, k2, e, needs);
        }
    }
    for (j, k) in extra_uses(s, i) {
        needs = needs.union(k, &Bitset::single(j));
    }
    needs
}

/// `Lake.Shake.calcNeeds.visitExpr k e deps` (private): the modules of the constants `e` refers
/// to (and their indirect uses `i` already depends on).
fn calc_needs_visit_expr(
    s: &State,
    i: usize,
    k: NeedsKind,
    e: lean_types::lean::expr::Expr,
    deps: Needs,
) -> Needs {
    let mut deps = deps;
    for c in slean_lean::data::util::fold_consts::get_used_constants(e).iter() {
        let Some(c) = get_dep_const_name_q(s, c) else {
            continue;
        };
        let Some(j) = s.module_idx_for(&c) else {
            continue;
        };
        let k = NeedsKind {
            is_meta: k.is_meta && !is_decl_meta_prime(&s.env, &c),
            ..k
        };
        if j != i {
            deps = deps.union(k, &Bitset::single(j));
            for ind in s.indirect_uses(&c) {
                if s.trans_deps[i].has(k, ind) {
                    deps = deps.union(k, &Bitset::single(ind));
                }
            }
        }
    }
    deps
}

/// `Lake.Shake.getExplanations s i` (private): `calcNeeds` tracing each module to a use-def
/// declaration pair, or `None` for a recorded extra use.
pub fn get_explanations(s: &State, i: usize) -> Explanations {
    let mut deps = Explanations::new();
    for (name, k, ty, value) in module_constants(s, i) {
        explanations_visit_expr(s, i, k, &name, ty, &mut deps);
        if let Some((k2, e)) = value {
            explanations_visit_expr(s, i, k2, &name, e, &mut deps);
        }
    }
    for (j, k) in extra_uses(s, i) {
        deps.entry((j, k)).or_insert(None);
    }
    deps
}

/// `Lake.Shake.getExplanations.visitExpr k name e deps` (private).
fn explanations_visit_expr(
    s: &State,
    i: usize,
    k: NeedsKind,
    name: &Name,
    e: lean_types::lean::expr::Expr,
    deps: &mut Explanations,
) {
    for c in slean_lean::data::util::fold_consts::get_used_constants(e).iter() {
        let Some(c) = get_dep_const_name_q(s, c) else {
            continue;
        };
        let mut k = k;
        if let Some(j) = s.module_idx_for(&c) {
            k = NeedsKind {
                is_meta: k.is_meta && !is_decl_meta_prime(&s.env, &c),
                ..k
            };
            add_explanation(j, k, name, &c, deps);
        }
        for ind in s.indirect_uses(&c) {
            if s.trans_deps[i].has(k, ind) {
                let indirect = slean_init::core_data::init::prelude::name_append(
                    Name::str(Name::anonymous(), LString::new("_indirect")),
                    c.clone(),
                );
                add_explanation(ind, k, name, &indirect, deps);
            }
        }
    }
}

/// `Lake.Shake.getExplanations.addExplanation j k use def deps` (private): the pair recorded
/// unless one with a shorter use name is.
fn add_explanation(j: usize, k: NeedsKind, use_: &Name, def: &Name, deps: &mut Explanations) {
    let shorter = match deps.get(&(j, k)) {
        Some(Some((name2, _))) => {
            name_string(use_).chars().count() < name_string(name2).chars().count()
        }
        _ => true,
    };
    if shorter {
        deps.insert((j, k), Some((use_.clone(), def.clone())));
    }
}

/// `Lake.Shake.initStateFromEnv env` (private): the transitive dependencies of every module.
pub fn init_state_from_env(env: LeanEnvironment, indirect_mod_uses: Obj) -> State {
    let mut s = State::new(env, indirect_mod_uses);
    for i in 0..s.mods().len() {
        let mut trans = Needs::default();
        for imp in s.imports(i) {
            let j = s.module_idx(&imp.module);
            trans = add_transitive_imps(trans, &imp, j, &s.trans_deps[j].clone());
        }
        s.trans_deps.push(trans);
    }
    s.trans_deps_orig = s.trans_deps.clone();
    s
}

/// `Lake.Shake.getImportClosure s i` (private): per module, whether it is a reflexive-transitive
/// import of `i`, disregarding visibility.
pub fn get_import_closure(s: &State, i: usize) -> Vec<bool> {
    let n = s.mods().len();
    let mut closure = vec![false; n];
    if i < n {
        closure[i] = true;
    }
    for j in (0..=i).rev() {
        if closure.get(j).copied().unwrap_or(false) {
            for imp in s.imports(j) {
                let idx = s.module_idx(&imp.module);
                if idx < n {
                    closure[idx] = true;
                }
            }
        }
    }
    closure
}

/// `Lake.Shake.Edits.remove ed src tgt` (private).
pub fn edits_remove(ed: &mut Edits, src: &Name, tgt: Import) {
    ed.entry(NameKey(src.clone()))
        .or_insert_with(|| (Vec::new(), Vec::new()))
        .0
        .push(tgt);
}

/// `Lake.Shake.Edits.add ed src tgt` (private).
pub fn edits_add(ed: &mut Edits, src: &Name, tgt: Import) {
    ed.entry(NameKey(src.clone()))
        .or_insert_with(|| (Vec::new(), Vec::new()))
        .1
        .push(tgt);
}

// ----- Headers

/// A parsed header: `(path, inputCtx, header, insertion)`.
pub struct ParsedHeader {
    pub path: FilePath,
    /// The `Parser.InputContext`
    pub input_ctx: Obj,
    /// The `Lean.Parser.Module.header` syntax
    pub header: Obj,
    /// The byte position after the first newline that follows the imports
    pub insertion: usize,
}

impl ParsedHeader {
    /// `inputCtx.fileMap.source`.
    fn source(&self) -> LString {
        LString::cast_ref(field(field(&self.input_ctx, 2), 0)).clone()
    }

    /// `inputCtx.fileMap`.
    fn file_map(&self) -> lean_types::lean::data::position::FileMap {
        lean_types::lean::data::position::FileMap::from_obj(field(&self.input_ctx, 2).clone())
    }
}

/// `IO.println s`.
fn println(s: &str) -> Result<(), IoError> {
    slean_init::system::init::system::io::stream_put_str_ln(
        lean_types::externs::init::system::io::get_stdout(),
        LString::new(s),
    )
    .map(drop)
}

/// `IO.eprintln s`.
fn eprintln(s: &str) -> Result<(), IoError> {
    slean_init::system::init::system::io::stream_put_str_ln(
        lean_types::externs::init::system::io::get_stderr(),
        LString::new(s),
    )
    .map(drop)
}

/// `throw <| IO.userError msg`.
fn user_error<T>(msg: &str) -> Result<T, IoError> {
    Err(slean_init::system::init::system::io_error::user_error(
        LString::new(msg),
    ))
}

/// `Lake.Shake.parseHeaderFromString text path` (private): the header of a source file, with
/// where to insert imports; a file with parse errors prints them and fails.
pub fn parse_header_from_string(text: LString, path: LString) -> Result<ParsedHeader, IoError> {
    let len = text.as_str().len();
    let input_ctx = slean_lean::parser::safe::extension::ext_entries3::mk_input_context(
        text,
        path.clone(),
        true,
        lean_types::init::prelude::PosRaw::from_obj(Nat::from_u64(len as u64).into_obj()),
    );
    let r = slean_lean::parser::safe::module::parse_header(
        input_ctx.clone(),
        <lean_types::init::prelude::PosRaw as lean_types::init::prelude::PosRawApi>::mk(
            Nat::small(0),
        ),
    )?;
    let header = r.fst().as_obj().clone();
    let parser_state = r.snd().fst().as_obj().clone();
    let msgs = r.snd().snd().clone();
    let list = slean_lean::data::vocab::message::to_list(&msgs);
    if !list.is_nil() {
        for m in list.iter() {
            println(
                slean_lean::data::vocab::message_format::message_to_string_full(m.clone(), false)
                    .as_str(),
            )?;
        }
        return user_error("parse errors in file");
    }
    // The insertion point for `add` is the first newline after the imports.
    let tail = slean_init::core_data::init::prelude::syntax_get_tail_pos_q(
        lean_types::init::prelude::Syntax::cast_ref(&header),
        false,
    );
    let pos = match tail.get() {
        Some(p) => p.as_obj().clone(),
        None => field(&parser_state, 0).clone(),
    };
    let ctx = input_ctx.into_obj();
    let source = LString::cast_ref(field(field(&ctx, 2), 0)).clone();
    let src = source.as_str();
    let start = (Nat::cast_ref(&pos).to_u64().unwrap_or(u64::MAX) as usize).min(src.len());
    let insertion = match src[start..].find('\n') {
        Some(i) => start + i + 1,
        None => src.len(),
    };
    Ok(ParsedHeader {
        path: FilePath::mk(path),
        input_ctx: ctx,
        header,
        insertion,
    })
}

/// `Lake.Shake.parseHeader srcSearchPath mod` (private): the header of a module's source file.
pub fn parse_header(src_search_path: &Obj, m: &Name) -> Result<ParsedHeader, IoError> {
    let found = slean_lean::data::util::path::find_module_with_ext(
        lean_types::List::from_obj(src_search_path.clone()),
        &LString::new("lean"),
        m.clone(),
    )?;
    let Some(path) = found.get().cloned() else {
        return user_error(&format!(
            "error: failed to find source file for {}",
            name_string(m)
        ));
    };
    let text = slean_init::system::init::system::io::read_file(&path)?;
    parse_header_from_string(text, path.to_string().clone())
}

fn syntax(o: &Obj) -> &lean_types::init::prelude::Syntax {
    lean_types::init::prelude::Syntax::cast_ref(o)
}

fn arg(o: &Obj, i: u64) -> Obj {
    slean_init::core_data::init::prelude::syntax_get_arg(syntax(o), &Nat::from_u64(i)).into_obj()
}

fn kind_name(s: &str) -> Name {
    s.split('.')
        .fold(Name::anonymous(), |n, c| Name::str(n, LString::new(c)))
}

fn is_of_kind(o: &Obj, k: &str) -> bool {
    slean_init::core_data::init::prelude::syntax_is_of_kind(syntax(o).clone(), &kind_name(k))
}

/// The optional `$[x]?` at a node: `None` for an empty one, the inner node for one argument.
fn optional(o: &Obj) -> Option<Option<Obj>> {
    if slean_init::core_data::init::meta::defs::syntax_is_none(syntax(o)) {
        Some(None)
    } else if slean_init::core_data::init::prelude::syntax_matches_null(
        syntax(o).clone(),
        &Nat::from_u64(1),
    ) {
        Some(Some(arg(o, 0)))
    } else {
        None
    }
}

/// `Lake.Shake.decodeHeader header` (private): the `module` token, the `prelude` token and the
/// imports of a header.
pub fn decode_header(stx: &Obj) -> (Option<Obj>, Option<Obj>, Vec<Obj>) {
    let decoded = (|| {
        if !is_of_kind(stx, "Lean.Parser.Module.header") {
            return None;
        }
        let module = match optional(&arg(stx, 0))? {
            None => None,
            Some(n) => {
                if !is_of_kind(&n, "Lean.Parser.Module.moduleTk") {
                    return None;
                }
                Some(arg(&n, 0))
            }
        };
        let prelude = match optional(&arg(stx, 1))? {
            None => None,
            Some(n) => {
                if !is_of_kind(&n, "Lean.Parser.Module.prelude") {
                    return None;
                }
                Some(arg(&n, 0))
            }
        };
        let imports = slean_init::core_data::init::prelude::syntax_get_args(syntax(&arg(stx, 2)))
            .iter()
            .map(|s| s.as_obj().clone())
            .collect();
        Some((module, prelude, imports))
    })();
    decoded.unwrap_or_else(|| {
        panic_at(
            "Lake.CLI.Shake",
            "_private.Lake.CLI.Shake.0.Lake.Shake.decodeHeader",
            414,
            11,
            &format!("unexpected header syntax {}", syntax_string(stx)),
        );
        (None, None, Vec::new())
    })
}

/// The syntax formatted (`toString stx`: `formatStx` at the default width).
fn syntax_string(stx: &Obj) -> String {
    let f = slean_init::core_data::init::data::format::syntax::syntax_format_stx(
        syntax(stx).clone(),
        LOption::none(),
        false,
    );
    slean_init::core_data::init::data::format::basic::pretty(
        f,
        &Nat::from_u64(120),
        Nat::from_u64(0),
        Nat::from_u64(0),
    )
    .as_str()
    .to_string()
}

/// `panic! msg` at a source position: Lean's panic message (the result is the default).
fn panic_at(module: &str, decl: &str, line: u64, col: u64, msg: &str) {
    let _: LString = ::lean_obj::retype(slean_init::system::init::util::panic_with_pos_with_decl(
        &lean_types::init::prelude::Inhabited::mk(::lean_obj::retype(LString::new(""))),
        &LString::new(module),
        &LString::new(decl),
        Nat::from_u64(line),
        Nat::from_u64(col),
        &LString::new(msg),
    ));
}

/// `Lake.Shake.decodeImport stx` (private): the import an import command denotes.
pub fn decode_import(stx: &Obj) -> Import {
    let decoded = (|| {
        if !is_of_kind(stx, "Lean.Parser.Module.import") {
            return None;
        }
        let public = optional(&arg(stx, 0))?;
        if public
            .as_ref()
            .is_some_and(|n| !is_of_kind(n, "Lean.Parser.Module.public"))
        {
            return None;
        }
        let meta = optional(&arg(stx, 1))?;
        if meta
            .as_ref()
            .is_some_and(|n| !is_of_kind(n, "Lean.Parser.Module.meta"))
        {
            return None;
        }
        let all = optional(&arg(stx, 3))?;
        if all
            .as_ref()
            .is_some_and(|n| !is_of_kind(n, "Lean.Parser.Module.all"))
        {
            return None;
        }
        if !slean_init::core_data::init::prelude::syntax_matches_null(
            syntax(&arg(stx, 5)).clone(),
            &Nat::from_u64(0),
        ) {
            return None;
        }
        let id = slean_init::core_data::init::prelude::syntax_get_id(syntax(&arg(stx, 4)));
        Some(Import {
            module: id,
            import_all: all.is_some(),
            is_exported: public.is_some(),
            is_meta: meta.is_some(),
        })
    })();
    decoded.unwrap_or_else(|| {
        panic_at(
            "Lake.CLI.Shake",
            "_private.Lake.CLI.Shake.0.Lake.Shake.decodeImport",
            419,
            11,
            &format!("unexpected syntax {}", syntax_string(stx)),
        );
        Import {
            module: Name::anonymous(),
            import_all: false,
            is_exported: true,
            is_meta: false,
        }
    })
}

/// Whether a syntax's trailing whitespace contains a marker (`stx.getTrailing?.any
/// (·.toString.contains marker)`).
fn trailing_contains(stx: &Obj, marker: &str) -> bool {
    match slean_init::core_data::init::meta::defs::syntax_get_trailing_q(syntax(stx)).get() {
        Some(ss) => substring_string(ss.as_obj()).contains(marker),
        None => false,
    }
}

/// `Substring.Raw.toString`.
fn substring_string(ss: &Obj) -> String {
    let s = LString::cast_ref(field(ss, 0)).as_str();
    let start = Nat::cast_ref(field(ss, 1)).to_u64().unwrap_or(0) as usize;
    let stop = Nat::cast_ref(field(ss, 2)).to_u64().unwrap_or(0) as usize;
    s.get(start.min(s.len())..stop.min(s.len()))
        .unwrap_or("")
        .to_string()
}

// ----- The analysis

/// `Lake.Shake.Args`, read from its Lean value.
pub struct Args {
    pub keep_implied: bool,
    pub keep_prefix: bool,
    pub keep_public: bool,
    pub add_public: bool,
    pub github_style: bool,
    pub explain: bool,
    pub trace: bool,
    pub fix: bool,
    pub mods: Vec<Name>,
    pub only_mods: Vec<Name>,
    pub add_downstream: Option<Import>,
}

impl Args {
    pub fn of_obj(o: &Obj) -> Args {
        let names = |i| {
            LArray::<Name>::cast_ref(field(o, i))
                .iter()
                .cloned()
                .collect()
        };
        Args {
            keep_implied: byte(o, 0) != 0,
            keep_prefix: byte(o, 1) != 0,
            keep_public: byte(o, 2) != 0,
            add_public: byte(o, 3) != 0,
            github_style: byte(o, 5) != 0,
            explain: byte(o, 6) != 0,
            trace: byte(o, 7) != 0,
            fix: byte(o, 8) != 0,
            mods: names(0),
            only_mods: names(1),
            add_downstream: LOption::<Obj>::cast_ref(field(o, 2))
                .get()
                .map(Import::of_obj),
        }
    }
}

/// `Lake.Shake.visitModule pkgs srcSearchPath i needs headerStx args addDownstream addOnly`
/// (private): the analysis of module `i`, its findings reported and its edits recorded.
#[allow(clippy::too_many_arguments)]
pub fn visit_module(
    s: &mut State,
    pkgs: &[Name],
    src_search_path: &Obj,
    i: usize,
    needs: &Needs,
    header_stx: &Obj,
    args: &Args,
    add_downstream: bool,
    add_only: bool,
) -> Result<(), IoError> {
    use NeedsKind as K;
    let mod_name = s.mod_names[i].clone();
    let preserve_kind = if args.add_public { K::PUB } else { K::PRIV };
    if slean_lean::env::extra_mod_uses::is_extra_rev_mod_use(&s.env, &Nat::from_u64(i as u64)) {
        s.preserve = std::mem::take(&mut s.preserve).union(preserve_kind, &Bitset::single(i));
        if args.trace {
            eprintln(&format!(
                "Preserving `{}` because of recorded extra rev use",
                name_string(&mod_name)
            ))?;
        }
    }
    // Only modules in the selected packages are processed.
    if !pkgs
        .iter()
        .any(|p| slean_lean::data::data::name::is_prefix_of(p, &mod_name))
    {
        return Ok(());
    }
    let (module_tk, prelude_tk, imports) = decode_header(header_stx);
    if module_tk
        .as_ref()
        .is_some_and(|t| trailing_contains(t, "shake: keep-downstream"))
    {
        s.preserve = std::mem::take(&mut s.preserve).union(preserve_kind, &Bitset::single(i));
    }
    let add_only = add_only
        || (!args.only_mods.is_empty()
            && !args
                .only_mods
                .iter()
                .any(|m| lean_types::externs::init::prelude::name_beq(m, &mod_name)))
        || module_tk
            .as_ref()
            .is_some_and(|t| trailing_contains(t, "shake: keep-all"));
    let n_mods = s.mods().len();
    let mut deps = needs.clone();
    let mut reasons = Reasons::new();
    // Additional preserved imports
    let init_name = Name::str(Name::anonymous(), LString::new("Init"));
    for imp_stx in &imports {
        let imp = decode_import(imp_stx);
        let j = s.module_idx(&imp.module);
        let k = K::of_import(&imp);
        let reason = if trailing_contains(imp_stx, "shake: keep") {
            Some("`shake: keep`".to_string())
        } else if args.keep_public
            && imp.is_exported
            && !slean_lean::data::data::name::is_prefix_of(&init_name, &mod_name)
        {
            Some("`--keep-public`".to_string())
        } else if add_only {
            Some("`--add-only` / `--only` / `shake: keep-all`".to_string())
        } else {
            None
        };
        if let Some(msg) = reason {
            deps = deps.union(k, &Bitset::single(j));
            reasons.insert((j, k), msg);
            if args.trace {
                eprintln(&format!("Adding `{imp}` as additional dependency"))?;
            }
        }
    }
    for j in 0..n_mods {
        for k in K::ALL {
            // `meta` is dropped while preserving; downgraded to private unless `--add-public`.
            if s.trans_deps_orig[i].has(k, j)
                && (s.preserve.has(
                    K {
                        is_meta: false,
                        is_exported: false,
                    },
                    j,
                ) || s.preserve.has(
                    K {
                        is_meta: false,
                        is_exported: true,
                    },
                    j,
                ))
            {
                let k2 = K {
                    is_meta: false,
                    is_exported: k.is_exported && args.add_public,
                };
                deps = deps.union(k2, &Bitset::single(j));
                reasons.insert(
                    (j, k2),
                    format!(
                        "`--keep-downstream`/extra rev use in `{}`",
                        name_string(&s.mod_names[j])
                    ),
                );
            }
        }
    }
    if add_downstream {
        if let Some(imp) = &args.add_downstream {
            let j = s.module_idx(&imp.module);
            let k = K::of_import(imp);
            deps = deps.union(k, &Bitset::single(j));
            reasons.insert(
                (j, k),
                if k.is_exported {
                    "`--add-public-downstream`"
                } else {
                    "`--add-downstream`"
                }
                .to_string(),
            );
        }
    }
    // The transitive reduction of `needs` in `deps`.
    if !add_only {
        for j in 0..n_mods {
            let trans = s.trans_deps[j].clone();
            for k in K::ALL {
                if deps.has(k, j) {
                    let trans = add_transitive_imps(
                        Needs::default(),
                        &Import::of_kind(k, Name::anonymous()),
                        j,
                        &trans,
                    );
                    for k2 in K::ALL {
                        let sub = trans.clone().sub(k2, &Bitset::single(j));
                        deps = deps.sub(k2, sub.get(k2));
                    }
                }
            }
        }
    }
    if prelude_tk.is_none() {
        let j = s.module_idx(&init_name);
        deps = deps
            .union(K::PUB, &Bitset::single(j))
            .union(K::META_PUB, &Bitset::single(j));
    }
    // `transDeps`: the non-reflexive transitive closure of the still-live imports.
    let mut trans_deps = Needs::default();
    let mut always_add: Vec<Import> = Vec::new();
    let mod_imports = s.imports(i);
    for imp in &mod_imports {
        let j = s.module_idx(&imp.module);
        let k = K::of_import(imp);
        if deps.has(k, j) || imp.import_all {
            let was_in_deps = deps.has(k, j);
            trans_deps = add_transitive_imps(trans_deps, imp, j, &s.trans_deps[j]);
            deps = deps.union(k, &Bitset::single(j));
            if !was_in_deps && imp.import_all {
                reasons.insert((j, k), "`import all` always being preserved".to_string());
            }
        } else if slean_lean::data::data::name::is_prefix_of(&mod_name, &imp.module) {
            // Folder-nested `public (meta)? import`s are kept, without `meta`.
            let imp2 = Import {
                is_meta: false,
                ..imp.clone()
            };
            let k2 = K {
                is_meta: false,
                ..k
            };
            if args.trace {
                eprintln(&format!("`{imp2}` is preserved as folder-nested import"))?;
            }
            trans_deps = add_transitive_imps(trans_deps, &imp2, j, &s.trans_deps[j]);
            deps = deps.union(k2, &Bitset::single(j));
            reasons.insert((j, k2), "folder-nested import".to_string());
            if !mod_imports.contains(&imp2) {
                always_add.push(imp2);
            }
        }
    }
    // Imports added back until `transDeps` covers `deps`, in descending module order so that a
    // new import implied by another new one is skipped.
    let mut kept_prefix = false;
    let mut new_trans_deps = trans_deps.clone();
    let mut to_add: Vec<Import> = Vec::new();
    for j0 in (0..n_mods).rev() {
        for k0 in K::ALL {
            if deps.has(k0, j0)
                && !new_trans_deps.has(k0, j0)
                && !new_trans_deps.has(
                    K {
                        is_exported: true,
                        ..k0
                    },
                    j0,
                )
            {
                let mut k = k0;
                let mut imp = Import::of_kind(k, s.mod_names[j0].clone());
                let mut j = j0;
                if args.trace {
                    eprintln(&format!(
                        "`{imp}` is needed{}",
                        if needs.has(k, j) { " (calculated)" } else { "" }
                    ))?;
                }
                if args.add_public
                    && !k.is_exported
                    && (s.trans_deps_orig[i].has(
                        K {
                            is_exported: true,
                            ..k
                        },
                        j,
                    ) || s.trans_deps_orig[i].has(
                        K {
                            is_exported: true,
                            is_meta: true,
                        },
                        j,
                    ))
                {
                    k = K {
                        is_exported: true,
                        ..k
                    };
                    imp = Import {
                        is_exported: true,
                        ..imp
                    };
                    if args.trace {
                        eprintln(&format!("* upgrading to `{imp}` because of `--add-public`"))?;
                    }
                    reasons.insert((j, k), "`--add-public`".to_string());
                }
                if args.keep_prefix {
                    if let Some(j2) = try_prefix(s, i, k, j, &imp.module) {
                        let orig = imp.module.clone();
                        imp = Import {
                            module: s.mod_names[j2].clone(),
                            ..imp
                        };
                        j = j2;
                        kept_prefix = true;
                        if args.trace {
                            eprintln(&format!(
                                "* upgrading to `{imp}` because of `--keep-prefix`"
                            ))?;
                        }
                        reasons.insert(
                            (j, k),
                            format!("`--keep-prefix` upgrade from `{}`", name_string(&orig)),
                        );
                    }
                }
                if !mod_imports.contains(&imp) {
                    to_add.push(imp.clone());
                }
                deps = deps.union(k, &Bitset::single(j));
                new_trans_deps = add_transitive_imps(new_trans_deps, &imp, j, &s.trans_deps[j]);
            }
        }
    }
    if kept_prefix {
        // An import replaced by `--keep-prefix` breaks the dependency order of the visit: the
        // transitive closure check is redone.
        new_trans_deps = trans_deps.clone();
        for j in (0..n_mods).rev() {
            for k in K::ALL {
                if deps.has(k, j) {
                    let imp = Import::of_kind(k, s.mod_names[j].clone());
                    if to_add.contains(&imp)
                        && (new_trans_deps.has(k, j)
                            || new_trans_deps.has(
                                K {
                                    is_exported: true,
                                    ..k
                                },
                                j,
                            ))
                    {
                        if args.trace {
                            eprintln(&format!(
                                "Removing `{imp}` from imports to be added because it is now implied"
                            ))?;
                        }
                        if let Some(p) = to_add.iter().position(|x| *x == imp) {
                            to_add.remove(p);
                        }
                        deps = deps.sub(k, &Bitset::single(j));
                    } else {
                        new_trans_deps =
                            add_transitive_imps(new_trans_deps, &imp, j, &s.trans_deps[j]);
                    }
                }
            }
        }
    }
    // Now that `toAdd` is filtered: `alwaysAdd` first.
    let mut all_add = always_add;
    all_add.extend(to_add);
    let to_add = all_add;
    // An import still not in `deps` was unused.
    let mut to_remove: Vec<Import> = Vec::new();
    for imp in &mod_imports {
        let j = s.module_idx(&imp.module);
        let k = K::of_import(imp);
        if args.keep_implied && new_trans_deps.has(k, j) {
            if args.trace && !deps.has(k, j) {
                eprintln(&format!("`{imp}` is implied by other imports"))?;
            }
        } else if !deps.has(k, j) {
            if args.trace {
                eprintln(&format!("`{imp}` is now unused"))?;
            }
            to_remove.push(imp.clone());
        } else if !k.is_exported
            && !imp.import_all
            && new_trans_deps.has(
                K {
                    is_exported: true,
                    ..k
                },
                j,
            )
        {
            // A private import goes when the public version has been added.
            if args.trace {
                eprintln(&format!(
                    "`{imp}` is already covered by `{}`",
                    Import {
                        is_exported: true,
                        ..imp.clone()
                    }
                ))?;
            }
            to_remove.push(imp.clone());
        }
    }
    for imp in &to_remove {
        edits_remove(&mut s.edits, &mod_name, imp.clone());
    }
    if !to_add.is_empty() || !to_remove.is_empty() || args.explain {
        match slean_lean::data::util::path::find_module_with_ext(
            lean_types::List::from_obj(src_search_path.clone()),
            &LString::new("lean"),
            s.mod_names[i].clone(),
        )?
        .get()
        {
            Some(path) => println(&format!("{}:", path.to_string().as_str()))?,
            None => println(&format!("{}:", name_string(&s.mod_names[i])))?,
        }
    }
    if !to_remove.is_empty() {
        println(&format!("  remove {}", imports_string(&to_remove)))?;
    }
    if args.github_style {
        // `try … catch _ => pure ()`
        let _ = github_warnings(s, src_search_path, i, &to_remove, &to_add);
    }
    for imp in &to_add {
        edits_add(&mut s.edits, &s.mod_names[i].clone(), imp.clone());
    }
    if !to_add.is_empty() {
        println(&format!("  add {}", imports_string(&to_add)))?;
    }
    // The transitive dependencies of downstream modules, recalculated.
    let mut new_i = Needs::default();
    for imp in &mod_imports {
        if !to_remove.contains(imp) {
            let j = s.module_idx(&imp.module);
            new_i = add_transitive_imps(new_i, imp, j, &s.trans_deps[j]);
        }
    }
    for imp in &to_add {
        let j = s.module_idx(&imp.module);
        new_i = add_transitive_imps(new_i, imp, j, &s.trans_deps[j]);
    }
    // The explanations read the state from before this update (`s` was read at the start).
    let explanation = if args.explain {
        get_explanations(s, i)
    } else {
        Explanations::new()
    };
    if i < s.trans_deps.len() {
        s.trans_deps[i] = new_i;
    }
    if args.explain {
        let sanitize = |n: &Name| -> String {
            if slean_init::core_data::init::prelude::name_has_macro_scopes(n) {
                // `(sanitizeName n).run' { options := {} }`
                let st = Obj::new_ctor(
                    0,
                    [
                        slean_lean::lean_globals::lean::data::options::EMPTY
                            .get()
                            .clone()
                            .into_obj(),
                        Obj::boxed(1),
                        Obj::boxed(1),
                    ],
                    0,
                )
                .finish();
                let r = slean_lean::env::hygiene::sanitize_name(
                    n.clone(),
                    lean_types::lean::hygiene::NameSanitizerState::from_obj(st),
                );
                name_string(Name::cast_ref(field(&r, 0)))
            } else {
                name_string(n)
            }
        };
        let run = |imp: &Import| -> Result<(), IoError> {
            let j = s.module_idx(&imp.module);
            let k = K::of_import(imp);
            println(&format!("  note: `{imp}` required"))?;
            let found = explanation.get(&(j, k)).or_else(|| {
                if args.add_public {
                    explanation.get(&(
                        j,
                        K {
                            is_exported: false,
                            ..k
                        },
                    ))
                } else {
                    None
                }
            });
            match found {
                Some(Some((n, c))) => println(&format!(
                    "    because `{}` refers to `{}`",
                    sanitize(n),
                    sanitize(c)
                )),
                Some(None) => println("    because of additional compile-time dependencies"),
                None => match reasons.get(&(j, k)) {
                    Some(msg) => println(&format!("    because of {msg}")),
                    None => println("    (no traced reason)"),
                },
            }
        };
        for imp in &mod_imports {
            if !to_remove.contains(imp) {
                run(imp)?;
            }
        }
        for imp in &to_add {
            run(imp)?;
        }
    }
    Ok(())
}

/// `Lake.Shake.visitModule.tryPrefix` (private): the module of the longest proper prefix of
/// `m` that `i` reaches and that publicly reaches `j`.
fn try_prefix(s: &State, i: usize, k: NeedsKind, j: usize, m: &Name) -> Option<usize> {
    let NameView::Str { pre, .. } = m.view() else {
        return None;
    };
    let p = pre.clone();
    if let Some(r) = try_prefix(s, i, k, j, &p) {
        return Some(r);
    }
    let j2 = slean_lean::env::environment::get_module_idx_q(&s.env, &p)
        .get()
        .and_then(|n| n.to_u64())? as usize;
    // `j'` must be reachable from `i` (downgrading from `meta` allowed)
    if !(s.trans_deps_orig[i].has(k, j2)
        || s.trans_deps_orig[i].has(NeedsKind { is_meta: true, ..k }, j2))
    {
        return None;
    }
    let t = add_transitive_imps(
        Needs::default(),
        &Import {
            module: p,
            import_all: false,
            is_exported: true,
            is_meta: false,
        },
        j2,
        &s.trans_deps[j2],
    );
    // `j` must be publicly reachable from `j'`
    if !(t.has(
        NeedsKind {
            is_exported: true,
            ..k
        },
        j,
    ) || t.has(
        NeedsKind {
            is_exported: true,
            is_meta: false,
        },
        j,
    )) {
        return None;
    }
    Some(j2)
}

/// The `--github-style` warnings of module `i`.
fn github_warnings(
    s: &State,
    src_search_path: &Obj,
    i: usize,
    to_remove: &[Import],
    to_add: &[Import],
) -> Result<(), IoError> {
    let h = parse_header(src_search_path, &s.mod_names[i])?;
    let (_, _, imports) = decode_header(&h.header);
    for stx in &imports {
        if to_remove.iter().any(|imp| *imp == decode_import(stx)) {
            let p = slean_init::core_data::init::prelude::syntax_get_pos_q(syntax(stx), false)
                .get()
                .cloned()
                .expect("a position");
            let pos = slean_lean::data::data::position::to_position(h.file_map(), &p);
            let (line, col) = position_parts(pos.as_obj());
            println(&format!(
                "{}:{line}:{}: warning: unused import (use `lake shake --fix` to fix this, or `lake shake --update` to ignore)",
                h.path.to_string().as_str(),
                col + 1
            ))?;
        }
    }
    if !to_add.is_empty() {
        // The insert message goes on the beginning of the last import line.
        let p = lean_types::init::prelude::PosRaw::from_obj(
            Nat::from_u64(h.insertion as u64).into_obj(),
        );
        let pos = slean_lean::data::data::position::to_position(h.file_map(), &p);
        let (line, _) = position_parts(pos.as_obj());
        println(&format!(
            "{}:{}:1: warning: add {} instead",
            h.path.to_string().as_str(),
            line.saturating_sub(1),
            imports_string(to_add)
        ))?;
    }
    Ok(())
}

/// A `Position`'s line and column.
fn position_parts(p: &Obj) -> (u64, u64) {
    (
        Nat::cast_ref(field(p, 0)).to_u64().unwrap_or(0),
        Nat::cast_ref(field(p, 1)).to_u64().unwrap_or(0),
    )
}

lean_obj::import! {
    /// `ST.Ref.get`
    fn ref_get(r: &Obj) -> Obj = "lean_st_ref_get";
}

/// `Lake.Shake.run args srcSearchPath`: the shake analysis of the root modules (Lean's search
/// path already configured); 1 when there are issues to fix (without `--fix`).
pub fn run(args_obj: Obj, src_search_path: Obj) -> Result<u32, IoError> {
    let args = Args::of_obj(&args_obj);
    // The root modules, and their packages: only their submodules are edited or reported on.
    let pkgs: Vec<Name> = args
        .mods
        .iter()
        .map(slean_init::core_data::init::meta::defs::name_get_root)
        .collect();
    let imps: Vec<lean_types::lean::setup::Import> = args
        .mods
        .iter()
        .map(|m| {
            lean_types::lean::setup::Import::from_obj(
                Import::of_kind(NeedsKind::PUB, m.clone()).to_obj(),
            )
        })
        .collect();
    let imps = LArray::from_vec(imps);
    // Every module loaded.
    let st = lean_types::externs::init::system::st::prim_mk_ref::<
        Obj,
        lean_types::lean::environment::ImportState,
    >(lean_types::lean::environment::ImportState::from_obj(
        slean_lean::lean_globals::lean::environment::INST_INHABITED_IMPORT_STATE
            .get()
            .as_obj()
            .clone(),
    ));
    // `OLeanLevel.private` (2), no artifacts, exported, no IR signatures
    slean_lean::env::module_data::import_modules_core(
        &imps,
        lean_types::lean::environment::OLeanLevel::from_repr(2),
        Obj::boxed(1),
        true,
        false,
        &st,
    )?;
    let s = lean_types::lean::environment::ImportState::from_obj(ref_get(st.as_obj()));
    let s = slean_lean::env::module_data::mark_all_exported(s);
    let env = slean_lean::env::module_data::finalize_import(
        &s,
        imps,
        slean_lean::lean_globals::lean::data::options::EMPTY
            .get()
            .clone(),
        0,
        true,
        false,
        lean_types::lean::environment::OLeanLevel::from_repr(2),
        true,
        false,
    )?;
    let header = slean_lean::env::environment::header(&env);
    if header
        .module_data()
        .iter()
        .any(|d| !lean_types::lean::environment::ModuleDataApi::is_module(d))
    {
        return user_error("`lake shake` only works with `module`s currently");
    }
    if let Some(imp) = &args.add_downstream {
        if slean_lean::env::environment::get_module_idx_q(&env, &imp.module)
            .get()
            .is_none()
        {
            return user_error(&format!(
                "cannot add `{}` downstream, it is not imported by any of the checked modules",
                name_string(&imp.module)
            ));
        }
    }
    // The one extension to initialize: the indirect module uses.
    let (env, indirect) = init_indirect_mod_uses(env)?;
    let mut s = init_state_from_env(env, indirect);
    let n = s.mods().len();
    // The needs of every module (the original computes them in parallel tasks).
    let needs: Vec<Needs> = (0..n).map(|i| calc_needs(&s, i)).collect();
    // The headers of the selected packages' modules.
    let mut headers: Vec<Result<Option<ParsedHeader>, IoError>> = Vec::new();
    for i in 0..n {
        if !pkgs
            .iter()
            .any(|p| slean_lean::data::data::name::is_prefix_of(p, &s.mod_names[i]))
        {
            headers.push(Ok(None));
        } else {
            headers.push(parse_header(&src_search_path, &s.mod_names[i].clone()).map(Some));
        }
    }
    if args.fix {
        println("The following changes will be made automatically:")?;
    }
    let mut order: Vec<usize> = (0..n).collect();
    // The modules that must not get the `--add-(public-)downstream` import (it would create a
    // cycle), visited first so that their import closures are final.
    let mut no_add_downstream = vec![true; n];
    if let Some(imp) = &args.add_downstream {
        no_add_downstream = get_import_closure(&s, s.module_idx(&imp.module));
        let (a, b): (Vec<usize>, Vec<usize>) = order
            .iter()
            .partition(|&&i| no_add_downstream.get(i).copied().unwrap_or(false));
        order = a.into_iter().chain(b).collect();
    }
    let default_header = Obj::boxed(0);
    for i in order {
        // not a Lean exception: a header's `IO` error.
        match &headers[i] {
            Ok(h) => {
                let stx = h.as_ref().map_or(&default_header, |h| &h.header);
                let add = !no_add_downstream.get(i).copied().unwrap_or(true);
                visit_module(
                    &mut s,
                    &pkgs,
                    &src_search_path,
                    i,
                    &needs[i],
                    stx,
                    &args,
                    add,
                    false,
                )?;
            }
            Err(e) => {
                println(slean_init::system::init::system::io_error::to_string(e.clone()).as_str())?
            }
        }
    }
    if !args.fix {
        // An error when there are issues.
        return Ok(u32::from(!s.edits.is_empty()));
    }
    // The edits applied to the files.
    let mut count = 0;
    for (i, header) in headers.iter().enumerate() {
        let Some((remove, add)) = s.edits.get(&NameKey(s.mod_names[i].clone())).cloned() else {
            continue;
        };
        let mut add = add;
        // `add.qsortOrd`, by `(!isExported, module.toString)`: `import M` and `meta import M` are equal
        slean_base::sort::qsort(&mut add, |a, b| {
            let key = |i: &Import| (!i.is_exported, name_string(&i.module));
            key(a) < key(b)
        });
        let Ok(Some(h)) = header else { continue }; // not a Lean exception: an `IO` error
        let (_, _, imports) = decode_header(&h.header);
        let source = h.source();
        let text = source.as_str();
        let mut pos = 0usize;
        let mut out = String::new();
        let mut seen: Vec<Import> = Vec::new();
        for stx in &imports {
            let m = decode_import(stx);
            if remove.contains(&m) || seen.contains(&m) {
                let start = syntax_pos(stx, false);
                out.push_str(
                    &text[pos.min(text.len())..start.min(text.len()).max(pos.min(text.len()))],
                );
                // The syntax's end, with the whitespace up to the first newline.
                let end = syntax_pos(stx, true).min(text.len());
                pos = match text[end..].find('\n') {
                    Some(k) => end + k + 1,
                    None => text.len(),
                };
            }
            if !seen.contains(&m) {
                seen.push(m);
            }
        }
        out.push_str(&text[pos.min(text.len())..h.insertion.max(pos).min(text.len())]);
        for m in &add {
            if !seen.contains(m) {
                seen.push(m.clone());
                out.push_str(&format!("{m}\n"));
            }
        }
        out.push_str(&text[h.insertion.min(text.len())..]);
        slean_init::system::init::system::io::write_file(&h.path, &LString::new(&out))?;
        count += 1;
    }
    if count > 0 {
        println(&format!("Successfully applied {count} suggestions."))?;
    } else {
        println("No edits required.")?;
    }
    Ok(0)
}

/// A syntax's start (`getPos?`) or end (`getTailPos?`) byte position.
fn syntax_pos(stx: &Obj, tail: bool) -> usize {
    let p = if tail {
        slean_init::core_data::init::prelude::syntax_get_tail_pos_q(syntax(stx), false)
    } else {
        slean_init::core_data::init::prelude::syntax_get_pos_q(syntax(stx), false)
    };
    p.get()
        .and_then(|p| Nat::cast_ref(p.as_obj()).to_u64())
        .expect("a position") as usize
}

/// `indirectModUseExt`'s state rebuilt from the imported entries (the one extension `shake`
/// initializes); the environment and the extension's `Std.HashMap Name (Array ModuleIdx)`.
fn init_indirect_mod_uses(env: LeanEnvironment) -> Result<(LeanEnvironment, Obj), IoError> {
    use slean_rt::containers::hash_map::HashMapExt;
    let ext = slean_lean::lean_globals::lean::extra_mod_uses::INDIRECT_MOD_USE_EXT
        .get()
        .clone();
    let env_ext =
        lean_types::lean::environment::EnvExtension::<Obj>::from_obj(field(&ext, 0).clone());
    let add_imported = field(&ext, 2).clone();
    let async_mode =
        lean_types::lean::environment::AsyncMode::from_obj(field(env_ext.as_obj(), 2).clone());
    // `EnvExtension.logWrites`: a scalar byte from v4.36 (v4.35's extension has no scalars).
    let unlogged = byte(env_ext.as_obj(), 0) != 0;
    // `default`: `([], {})`, the state of a simple persistent extension
    let empty_map =
        lean_types::lean_std::data::hash_map::basic::HashMap::<Name, Obj>::empty().into_obj();
    let default_state =
        Obj::new_ctor(0, [lean_types::List::<Obj>::nil().into_obj(), empty_map], 0).finish();
    let inst = slean_lean::env::environment::inst_inhabited_persistent_env_extension_state(
        lean_types::init::prelude::Inhabited::from_obj(default_state),
    );
    let is: Obj = slean_lean::env::environment::get_state_unsafe(
        &lean_types::init::prelude::Inhabited::from_obj(inst.into_obj()),
        &env_ext,
        env.clone(),
        &async_mode,
        Name::anonymous(),
        false,
    );
    let imported = field(&is, 0).clone();
    // `addImportedFn is.importedEntries { env, opts := {} }` (ImportM)
    let ctx = Obj::new_ctor(
        0,
        [
            env.clone().into_obj(),
            slean_lean::lean_globals::lean::data::options::EMPTY
                .get()
                .clone()
                .into_obj(),
        ],
        0,
    )
    .finish();
    let r = lean_obj::closure::Closure::from_obj(add_imported).into_apply(vec![
        imported.clone(),
        ctx,
        Obj::boxed(0),
    ]);
    let rc = r.ctor().expect("an EIO result");
    if rc.tag() != 0 {
        return Err(IoError::from_obj(rc.field(0).clone()));
    }
    let new_state = rc.field(0).clone();
    let full = lean_obj::Shared::new(Obj::new_ctor(0, [imported, new_state.clone()], 0).finish());
    let f = lean_obj::closure::Closure::from_fn(1, move |_| full.get().clone());
    let env = if unlogged {
        slean_lean::env::environment::panic_unlogged_write(env_ext.clone(), &env)
    } else {
        env
    };
    // `AsyncMode.sync`
    let sync = lean_types::lean::environment::AsyncMode::from_obj(Obj::boxed(0));
    let env = slean_lean::env::environment::modify_state_core(
        env_ext,
        env,
        f.into_obj(),
        &sync,
        Name::anonymous(),
        true,
    );
    // `getState`: the simple extension's state is its second component
    Ok((env, field(&new_state, 1).clone()))
}

// ----- Port entries: declarations at their compiled types.

/// `Lake.Shake.run args srcSearchPath`.
#[lean_obj::lean_export("Lake.Shake.run", io, boxed)]
pub fn run_port(args: Obj, src_search_path: lean_types::List<FilePath>) -> Result<u32, IoError> {
    run(args, src_search_path.into_obj())
}

/// `Lake.Shake.addTransitiveImps transImps imp j impTransImps` (private).
#[lean_obj::lean_export("_private.Lake.CLI.Shake.0.Lake.Shake.addTransitiveImps", boxed)]
pub fn add_transitive_imps_port(
    trans_imps: Obj,
    imp: &lean_types::lean::setup::Import,
    j: &Nat,
    imp_trans: &Obj,
) -> Obj {
    let j = j.to_u64().expect("a module index") as usize;
    add_transitive_imps(
        Needs::of_obj(&trans_imps),
        &Import::of_obj(imp.as_obj()),
        j,
        &Needs::of_obj(imp_trans),
    )
    .to_obj()
}

/// `Lake.Shake.isDeclMeta' env declName` (private).
#[lean_obj::lean_export("_private.Lake.CLI.Shake.0.Lake.Shake.isDeclMeta'", boxed)]
pub fn is_decl_meta_prime_port(env: LeanEnvironment, decl: Name) -> bool {
    is_decl_meta_prime(&env, &decl)
}

/// `Lake.Shake.NeedsKind.ofImport imp` (private).
#[lean_obj::lean_export("_private.Lake.CLI.Shake.0.Lake.Shake.NeedsKind.ofImport", boxed)]
pub fn needs_kind_of_import_port(imp: &lean_types::lean::setup::Import) -> Obj {
    NeedsKind::of_import(&Import::of_obj(imp.as_obj())).to_obj()
}

/// `Lake.Shake.Bitset.has s i` (private).
#[lean_obj::lean_export("_private.Lake.CLI.Shake.0.Lake.Shake.Bitset.has", boxed)]
pub fn bitset_has_port(s: &Obj, i: &Nat) -> bool {
    i.to_u64()
        .is_some_and(|i| Bitset::of_nat(Nat::cast_ref(s)).has(i as usize))
}

/// `Lake.Shake.Needs.get needs k` (private).
#[lean_obj::lean_export("_private.Lake.CLI.Shake.0.Lake.Shake.Needs.get", boxed)]
pub fn needs_get_port(needs: &Obj, k: &Obj) -> Obj {
    Needs::of_obj(needs)
        .get(NeedsKind::of_obj(k))
        .to_nat()
        .into_obj()
}

/// `Lake.Shake.Needs.has needs k i` (private).
#[lean_obj::lean_export("_private.Lake.CLI.Shake.0.Lake.Shake.Needs.has", boxed)]
pub fn needs_has_port(needs: &Obj, k: &Obj, i: &Nat) -> bool {
    i.to_u64()
        .is_some_and(|i| Needs::of_obj(needs).has(NeedsKind::of_obj(k), i as usize))
}

/// `Lake.Shake.Needs.set needs k s` (private).
#[lean_obj::lean_export("_private.Lake.CLI.Shake.0.Lake.Shake.Needs.set", boxed)]
pub fn needs_set_port(needs: Obj, k: &Obj, s: Obj) -> Obj {
    Needs::of_obj(&needs)
        .set(NeedsKind::of_obj(k), Bitset::of_nat(Nat::cast_ref(&s)))
        .to_obj()
}

/// `Lake.Shake.Needs.union needs k s` (private).
#[lean_obj::lean_export("_private.Lake.CLI.Shake.0.Lake.Shake.Needs.union", boxed)]
pub fn needs_union_port(needs: Obj, k: &Obj, s: Obj) -> Obj {
    Needs::of_obj(&needs)
        .union(NeedsKind::of_obj(k), &Bitset::of_nat(Nat::cast_ref(&s)))
        .to_obj()
}

/// `Lake.Shake.Needs.sub needs k s` (private).
#[lean_obj::lean_export("_private.Lake.CLI.Shake.0.Lake.Shake.Needs.sub", boxed)]
pub fn needs_sub_port(needs: Obj, k: &Obj, s: Obj) -> Obj {
    Needs::of_obj(&needs)
        .sub(NeedsKind::of_obj(k), &Bitset::of_nat(Nat::cast_ref(&s)))
        .to_obj()
}

/// `Lake.Shake.calcNeeds s i` (private) on its Lean objects: code Lean exports for inlining
/// (`Lake.Shake.run`'s `Array.mapFinIdxMUnsafe` specialization) reaches it by symbol. It reads only
/// `s.env` and `s.indirectModUses`, `Lake.Shake.State`'s fields 0 and 6 (every field an object).
#[lean_obj::lean_export("_private.Lake.CLI.Shake.0.Lake.Shake.calcNeeds")]
pub fn calc_needs_port(s: Obj, i: Nat) -> Obj {
    let c = s.ctor().expect("a Lake.Shake.State");
    let env: LeanEnvironment = lean_obj::Value::from_obj(c.field(0).clone());
    let st = State::new(env, c.field(6).clone());
    calc_needs(&st, i.to_u64().expect("a module index") as usize).to_obj()
}

/// `Lake.Shake.decodeImport stx` (private).
#[lean_obj::lean_export("_private.Lake.CLI.Shake.0.Lake.Shake.decodeImport")]
pub fn decode_import_port(
    stx: lean_types::init::prelude::TSyntax,
) -> lean_types::lean::setup::Import {
    lean_types::lean::setup::Import::from_obj(decode_import(stx.as_obj()).to_obj())
}

// ----- The module's closed terms, built in Rust (spec 002 FR16).

lean_obj::import! {
    pap fn compare_on_pap(beta: Obj, alpha: Obj, ord: Obj, f: Obj) -> lean_obj::closure::Closure = "l_compareOn___boxed" / 6;
    pap fn ord_bool_pap() -> lean_obj::closure::Closure = "l_instOrdBool___lam__0___boxed" / 2;
    pap fn string_compare_pap() -> lean_obj::closure::Closure = "l_String_compare___boxed" / 2;
    pap fn import_key_pap() -> lean_obj::closure::Closure = "l___private_Lake_CLI_Shake_0__Lake_Shake_instOrdImport__lake___lam__0" / 1;
    /// `lexOrd` (the order of pairs, its components' orders)
    fn lex_ord(a: Obj, b: Obj) -> Obj = "l_lexOrd___redArg";
}

/// `Lake.Shake.instInhabitedNeeds.default`: the derived `⟨0, 0, 0, 0⟩` (empty bitsets).
pub fn inst_inhabited_needs() -> Obj {
    let z = || Nat::from_u64(0).into_obj();
    Obj::new_ctor(0, [z(), z(), z(), z()], 0).finish()
}

/// `Lake.Shake.instInhabitedBitset.default`, `Lake.Shake.instInhabitedBitset` and
/// `Lake.Shake.Bitset.instEmptyCollectionBitset` (private): the empty bitset (`0`).
#[lean_obj::lean_export(
    "_private.Lake.CLI.Shake.0.Lake.Shake.Bitset.instEmptyCollectionBitset",
    module = "Lake.CLI.Shake"
)]
#[lean_obj::lean_export(
    "_private.Lake.CLI.Shake.0.Lake.Shake.instInhabitedBitset",
    module = "Lake.CLI.Shake"
)]
pub fn bitset_empty() -> Obj {
    Nat::from_u64(0).into_obj()
}

/// `Lake.Shake.instOrdImport_lake` (private, local): `compareOn fun imp => (!imp.isExported,
/// imp.module.toString)`.
#[lean_obj::lean_export(
    "_private.Lake.CLI.Shake.0.Lake.Shake.instOrdImport_lake",
    module = "Lake.CLI.Shake"
)]
pub fn inst_ord_import() -> Obj {
    let ord = lex_ord(ord_bool_pap().into_obj(), string_compare_pap().into_obj());
    compare_on_pap(
        Obj::boxed(0),
        Obj::boxed(0),
        ord,
        import_key_pap().into_obj(),
    )
    .into_obj()
}

/// `Lake.Shake.Needs.empty` (private): `default`.
#[lean_obj::lean_export(
    "_private.Lake.CLI.Shake.0.Lake.Shake.Needs.empty",
    module = "Lake.CLI.Shake"
)]
pub fn needs_empty() -> Obj {
    inst_inhabited_needs()
}

/// `Lake.Shake.Needs.modify` (private): `needs.set k (f (needs.get k))`.
#[lean_obj::lean_export("_private.Lake.CLI.Shake.0.Lake.Shake.Needs.modify", boxed)]
pub fn needs_modify(needs: Obj, k: &Obj, f: Obj) -> Obj {
    let old = needs_get_port(&needs, k);
    let new = lean_obj::closure::Closure::from_obj(f).into_apply1(old);
    needs_set_port(needs, k, new)
}

/// A `NeedsKind` (`isExported`, `isMeta`: two bytes, no objects).
fn needs_kind(is_exported: bool, is_meta: bool) -> Obj {
    Obj::new_ctor(0, [], 2)
        .u8(0, is_exported as u8)
        .u8(1, is_meta as u8)
        .finish()
}

/// `Lake.Shake.NeedsKind.priv` (private): `{isExported := false, isMeta := false}`.
#[lean_obj::lean_export(
    "_private.Lake.CLI.Shake.0.Lake.Shake.NeedsKind.priv",
    module = "Lake.CLI.Shake"
)]
pub fn needs_kind_priv() -> Obj {
    needs_kind(false, false)
}

/// `Lake.Shake.NeedsKind.pub` (private): `{isExported := true, isMeta := false}`.
#[lean_obj::lean_export(
    "_private.Lake.CLI.Shake.0.Lake.Shake.NeedsKind.pub",
    module = "Lake.CLI.Shake"
)]
pub fn needs_kind_pub() -> Obj {
    needs_kind(true, false)
}

/// `Lake.Shake.NeedsKind.metaPriv` (private): `{isExported := false, isMeta := true}`.
#[lean_obj::lean_export(
    "_private.Lake.CLI.Shake.0.Lake.Shake.NeedsKind.metaPriv",
    module = "Lake.CLI.Shake"
)]
pub fn needs_kind_meta_priv() -> Obj {
    needs_kind(false, true)
}

/// `Lake.Shake.NeedsKind.metaPub` (private): `{isExported := true, isMeta := true}`.
#[lean_obj::lean_export(
    "_private.Lake.CLI.Shake.0.Lake.Shake.NeedsKind.metaPub",
    module = "Lake.CLI.Shake"
)]
pub fn needs_kind_meta_pub() -> Obj {
    needs_kind(true, true)
}

/// `instOrdImport_lake._lam_0 imp`: `(!imp.isExported, imp.module.toString)`, the key the local
/// `Ord Import` compares on (`compareOn` under `lexOrd`).
#[lean_obj::lean_export("_private.Lake.CLI.Shake.0.Lake.Shake.instOrdImport_lake._lam_0")]
pub fn import_key_lam(imp: Obj) -> Obj {
    let c = imp.ctor().expect("an Import");
    let exported = c.u8(1) != 0;
    let module = slean_init::core_data::init::data::to_string::name::name_to_string(
        lean_types::init::prelude::Name::cast_ref(c.field(0)).clone(),
        true,
    );
    Obj::new_ctor(
        0,
        [Obj::boxed(usize::from(!exported)), module.into_obj()],
        0,
    )
    .finish()
}

/// The compiled code of this module's derived instances that no derive writes (spec 002 FR17).
#[path = "shake/derived.rs"]
pub mod derived;
