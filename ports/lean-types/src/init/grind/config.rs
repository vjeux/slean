//! Lean module `Init.Grind.Config`: its structures and inductive types as Rust items (spec 016):
//! `#[lean_struct]`/`#[lean_enum]` lay out each constructor from its fields' types, and
//! `#[derive(Lean..)]` writes Lean's derived instances (spec 016).

#[lean_obj::lean_struct("Lean.Grind.Config")]
#[derive(LeanBEq, LeanInhabited, LeanConfig)]
#[lean(default =<Config as ConfigApi>:: mk (false, false, false, false, false, lean_obj::Nat::from_u64 (1024), lean_obj::Nat::from_u64 (9), lean_obj::Nat::from_u64 (5), lean_obj::Nat::from_u64 (8), lean_obj::Nat::from_u64 (8), lean_obj::Nat::from_u64 (1000), true, true, true, false, false, false, lean_obj::Nat::from_u64 (1000), true, false, true, true, true, false, true, false, true, true, true, false, lean_obj::Nat::from_u64 (0), true, lean_obj::Nat::from_u64 (100000), lean_obj::Nat::from_u64 (1024), true, true, lean_obj::Nat::from_u64 (10000), lean_obj::Nat::from_u64 (8), lean_obj::Nat::from_u64 (16), true, true, lean_obj::Nat::from_u64 (1000), lean_obj::Nat::from_u64 (1048576), true, true, true, lean_obj::Nat::from_u64 (10), lean_obj::Nat::from_u64 (50), true, false, true, true ,<crate::Option<lean_obj::Nat> as crate::OptionApi<_>>:: none ()))]
#[lean(proj = "Lean.Grind.Config.trace", of = "trace")]
#[lean(proj = "Lean.Grind.Config.markInstances", of = "markInstances")]
#[lean(proj = "Lean.Grind.Config.lax", of = "lax")]
#[lean(proj = "Lean.Grind.Config.suggestions", of = "suggestions")]
#[lean(proj = "Lean.Grind.Config.locals", of = "locals")]
#[lean(proj = "Lean.Grind.Config.branches", of = "branches")]
#[lean(proj = "Lean.Grind.Config.splits", of = "splits")]
#[lean(proj = "Lean.Grind.Config.ematch", of = "ematch")]
#[lean(proj = "Lean.Grind.Config.gen", of = "gen")]
#[lean(proj = "Lean.Grind.Config.genLocal", of = "genLocal")]
#[lean(proj = "Lean.Grind.Config.instances", of = "instances")]
#[lean(proj = "Lean.Grind.Config.matchEqs", of = "matchEqs")]
#[lean(proj = "Lean.Grind.Config.splitMatch", of = "splitMatch")]
#[lean(proj = "Lean.Grind.Config.splitIte", of = "splitIte")]
#[lean(proj = "Lean.Grind.Config.splitIndPred", of = "splitIndPred")]
#[lean(proj = "Lean.Grind.Config.splitImp", of = "splitImp")]
#[lean(proj = "Lean.Grind.Config.filterFacts", of = "filterFacts")]
#[lean(proj = "Lean.Grind.Config.canonHeartbeats", of = "canonHeartbeats")]
#[lean(proj = "Lean.Grind.Config.ext", of = "ext")]
#[lean(proj = "Lean.Grind.Config.extAll", of = "extAll")]
#[lean(proj = "Lean.Grind.Config.etaStruct", of = "etaStruct")]
#[lean(proj = "Lean.Grind.Config.funext", of = "funext")]
#[lean(proj = "Lean.Grind.Config.lookahead", of = "lookahead")]
#[lean(proj = "Lean.Grind.Config.verbose", of = "verbose")]
#[lean(proj = "Lean.Grind.Config.clean", of = "clean")]
#[lean(proj = "Lean.Grind.Config.qlia", of = "qlia")]
#[lean(proj = "Lean.Grind.Config.mbtc", of = "mbtc")]
#[lean(proj = "Lean.Grind.Config.zetaDelta", of = "zetaDelta")]
#[lean(proj = "Lean.Grind.Config.zeta", of = "zeta")]
#[lean(proj = "Lean.Grind.Config.distrib", of = "distrib")]
#[lean(proj = "Lean.Grind.Config.maxChar", of = "maxChar")]
#[lean(proj = "Lean.Grind.Config.ring", of = "ring")]
#[lean(proj = "Lean.Grind.Config.ringSteps", of = "ringSteps")]
#[lean(proj = "Lean.Grind.Config.ringMaxDegree", of = "ringMaxDegree")]
#[lean(proj = "Lean.Grind.Config.linarith", of = "linarith")]
#[lean(proj = "Lean.Grind.Config.lia", of = "lia")]
#[lean(proj = "Lean.Grind.Config.liaSteps", of = "liaSteps")]
#[lean(proj = "Lean.Grind.Config.liaReorders", of = "liaReorders")]
#[lean(proj = "Lean.Grind.Config.liaReorderCases", of = "liaReorderCases")]
#[lean(proj = "Lean.Grind.Config.hom", of = "hom")]
#[lean(proj = "Lean.Grind.Config.ac", of = "ac")]
#[lean(proj = "Lean.Grind.Config.acSteps", of = "acSteps")]
#[lean(proj = "Lean.Grind.Config.exp", of = "exp")]
#[lean(proj = "Lean.Grind.Config.abstractProof", of = "abstractProof")]
#[lean(proj = "Lean.Grind.Config.inj", of = "inj")]
#[lean(proj = "Lean.Grind.Config.order", of = "order")]
#[lean(proj = "Lean.Grind.Config.min", of = "min")]
#[lean(proj = "Lean.Grind.Config.detailed", of = "detailed")]
#[lean(proj = "Lean.Grind.Config.useSorry", of = "useSorry")]
#[lean(proj = "Lean.Grind.Config.revert", of = "revert")]
#[lean(proj = "Lean.Grind.Config.funCC", of = "funCC")]
#[lean(proj = "Lean.Grind.Config.reducible", of = "reducible")]
#[lean(proj = "Lean.Grind.Config.maxSuggestions", of = "maxSuggestions")]
#[lean(arg = trace, ty = bool)]
#[lean(arg = mark_instances, ty = bool)]
#[lean(arg = lax, ty = bool)]
#[lean(arg = suggestions, ty = bool)]
#[lean(arg = locals, ty = bool)]
#[lean(arg = branches, ty = lean_obj::Nat)]
#[lean(arg = splits, ty = lean_obj::Nat)]
#[lean(arg = ematch, ty = lean_obj::Nat)]
#[lean(arg = r#gen, ty = lean_obj::Nat)]
#[lean(arg = gen_local, ty = lean_obj::Nat)]
#[lean(arg = instances, ty = lean_obj::Nat)]
#[lean(arg = match_eqs, ty = bool)]
#[lean(arg = split_match, ty = bool)]
#[lean(arg = split_ite, ty = bool)]
#[lean(arg = split_ind_pred, ty = bool)]
#[lean(arg = split_imp, ty = bool)]
#[lean(arg = filter_facts, ty = bool)]
#[lean(arg = canon_heartbeats, ty = lean_obj::Nat)]
#[lean(arg = ext, ty = bool)]
#[lean(arg = ext_all, ty = bool)]
#[lean(arg = eta_struct, ty = bool)]
#[lean(arg = funext, ty = bool)]
#[lean(arg = lookahead, ty = bool)]
#[lean(arg = verbose, ty = bool)]
#[lean(arg = clean, ty = bool)]
#[lean(arg = qlia, ty = bool)]
#[lean(arg = mbtc, ty = bool)]
#[lean(arg = zeta_delta, ty = bool)]
#[lean(arg = zeta, ty = bool)]
#[lean(arg = distrib, ty = bool)]
#[lean(arg = max_char, ty = lean_obj::Nat)]
#[lean(arg = ring, ty = bool)]
#[lean(arg = ring_steps, ty = lean_obj::Nat)]
#[lean(arg = ring_max_degree, ty = lean_obj::Nat)]
#[lean(arg = linarith, ty = bool)]
#[lean(arg = lia, ty = bool)]
#[lean(arg = lia_steps, ty = lean_obj::Nat)]
#[lean(arg = lia_reorders, ty = lean_obj::Nat)]
#[lean(arg = lia_reorder_cases, ty = lean_obj::Nat)]
#[lean(arg = hom, ty = bool)]
#[lean(arg = ac, ty = bool)]
#[lean(arg = ac_steps, ty = lean_obj::Nat)]
#[lean(arg = exp, ty = lean_obj::Nat)]
#[lean(arg = abstract_proof, ty = bool)]
#[lean(arg = inj, ty = bool)]
#[lean(arg = order, ty = bool)]
#[lean(arg = min, ty = lean_obj::Nat)]
#[lean(arg = detailed, ty = lean_obj::Nat)]
#[lean(arg = use_sorry, ty = bool)]
#[lean(arg = revert, ty = bool)]
#[lean(arg = fun_cc, ty = bool)]
#[lean(arg = reducible, ty = bool)]
#[lean(arg = max_suggestions, ty = crate::Option<lean_obj::Nat>)]
#[lean(struct_ctor = "Lean.Grind.Config.mk")]
pub struct Config {
    trace: bool,
    mark_instances: bool,
    lax: bool,
    suggestions: bool,
    locals: bool,
    branches: lean_obj::Nat,
    splits: lean_obj::Nat,
    ematch: lean_obj::Nat,
    r#gen: lean_obj::Nat,
    gen_local: lean_obj::Nat,
    instances: lean_obj::Nat,
    match_eqs: bool,
    split_match: bool,
    split_ite: bool,
    split_ind_pred: bool,
    split_imp: bool,
    filter_facts: bool,
    canon_heartbeats: lean_obj::Nat,
    ext: bool,
    ext_all: bool,
    eta_struct: bool,
    funext: bool,
    lookahead: bool,
    verbose: bool,
    clean: bool,
    qlia: bool,
    mbtc: bool,
    zeta_delta: bool,
    zeta: bool,
    distrib: bool,
    max_char: lean_obj::Nat,
    ring: bool,
    ring_steps: lean_obj::Nat,
    ring_max_degree: lean_obj::Nat,
    linarith: bool,
    lia: bool,
    lia_steps: lean_obj::Nat,
    lia_reorders: lean_obj::Nat,
    lia_reorder_cases: lean_obj::Nat,
    hom: bool,
    ac: bool,
    ac_steps: lean_obj::Nat,
    exp: lean_obj::Nat,
    abstract_proof: bool,
    inj: bool,
    order: bool,
    min: lean_obj::Nat,
    detailed: lean_obj::Nat,
    use_sorry: bool,
    revert: bool,
    #[lean("funCC")]
    fun_cc: bool,
    reducible: bool,
    max_suggestions: crate::Option<lean_obj::Nat>,
}

#[lean_obj::lean_struct("Lean.Grind.ConfigInteractive", trivial)]
#[derive(LeanConfig)]
#[lean(arg = to_config, ty = Config)]
#[lean(struct_ctor = "Lean.Grind.ConfigInteractive.mk")]
pub struct ConfigInteractive {
    to_config: Config,
}

#[lean_obj::lean_struct("Lean.Grind.CutsatConfig", trivial)]
#[derive(LeanConfig)]
#[lean(arg = to_noop_config, ty = NoopConfig)]
#[lean(struct_ctor = "Lean.Grind.CutsatConfig.mk")]
pub struct CutsatConfig {
    to_noop_config: NoopConfig,
}

#[lean_obj::lean_struct("Lean.Grind.GrobnerConfig", trivial)]
#[derive(LeanConfig)]
#[lean(arg = to_noop_config, ty = NoopConfig)]
#[lean(struct_ctor = "Lean.Grind.GrobnerConfig.mk")]
pub struct GrobnerConfig {
    to_noop_config: NoopConfig,
}

#[lean_obj::lean_struct("Lean.Grind.LinarithConfig", trivial)]
#[derive(LeanConfig)]
#[lean(arg = to_noop_config, ty = NoopConfig)]
#[lean(struct_ctor = "Lean.Grind.LinarithConfig.mk")]
pub struct LinarithConfig {
    to_noop_config: NoopConfig,
}

#[lean_obj::lean_struct("Lean.Grind.NoopConfig", trivial)]
#[derive(LeanConfig)]
#[lean(arg = to_config, ty = Config)]
#[lean(struct_ctor = "Lean.Grind.NoopConfig.mk")]
pub struct NoopConfig {
    to_config: Config,
}

#[lean_obj::lean_struct("Lean.Grind.OrderConfig", trivial)]
#[derive(LeanConfig)]
#[lean(arg = to_noop_config, ty = NoopConfig)]
#[lean(struct_ctor = "Lean.Grind.OrderConfig.mk")]
pub struct OrderConfig {
    to_noop_config: NoopConfig,
}

/// The kind markers of this module's types (`lean_obj::Kind`).
pub mod kinds {
    pub struct Config;
    pub struct ConfigInteractive;
    pub struct CutsatConfig;
    pub struct GrobnerConfig;
    pub struct LinarithConfig;
    pub struct NoopConfig;
    pub struct OrderConfig;
}
