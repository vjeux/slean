//! Startup code of `Lean.PrettyPrinter.Delaborator.Options`
//! (`src/Lean/PrettyPrinter/Delaborator/Options.lean`): its 49 `register_builtin_option`s'
//! `initFn`s (each registers the option and returns it; `ref := decl_name%`, the option's `Lean.…`
//! constant). The getters stay in `delab_options.rs`. Ported by compiler-ir for runtime (the
//! coordinator's startup work).

crate::builtin_options! {
    namespace "Lean";
    #[lean_obj::lean_export("_private.Lean.PrettyPrinter.Delaborator.Options.0.Lean.initFn._@.Lean.PrettyPrinter.Delaborator.Options.4080382135._hygCtx._hyg.4", io, boxed)] init_fn_pp_max_steps = "pp.maxSteps": Nat = 5000,
        "(pretty printer) maximum number of expressions to visit, after which terms will pretty print as `⋯`";
    #[lean_obj::lean_export("_private.Lean.PrettyPrinter.Delaborator.Options.0.Lean.initFn._@.Lean.PrettyPrinter.Delaborator.Options.2147881510._hygCtx._hyg.4", io, boxed)] init_fn_pp_all = "pp.all": Bool = false,
        "(pretty printer) display coercions, implicit parameters, proof terms, fully qualified names, universe, and disable beta reduction and notations during pretty printing";
    #[lean_obj::lean_export("_private.Lean.PrettyPrinter.Delaborator.Options.0.Lean.initFn._@.Lean.PrettyPrinter.Delaborator.Options.3540906103._hygCtx._hyg.4", io, boxed)] init_fn_pp_notation = "pp.notation": Bool = true,
        "(pretty printer) disable/enable notation (infix, mixfix, postfix operators and unicode characters)";
    #[lean_obj::lean_export("_private.Lean.PrettyPrinter.Delaborator.Options.0.Lean.initFn._@.Lean.PrettyPrinter.Delaborator.Options.2924075583._hygCtx._hyg.4", io, boxed)] init_fn_pp_parens = "pp.parens": Bool = false,
        "(pretty printer) if set to true, notation is wrapped in parentheses regardless of precedence";
    #[lean_obj::lean_export("_private.Lean.PrettyPrinter.Delaborator.Options.0.Lean.initFn._@.Lean.PrettyPrinter.Delaborator.Options.41206397._hygCtx._hyg.4", io, boxed)] init_fn_pp_unicode = "pp.unicode": Bool = true,
        "(pretty printer) if set to false, avoid using non-unicode symbols when formatting";
    #[lean_obj::lean_export("_private.Lean.PrettyPrinter.Delaborator.Options.0.Lean.initFn._@.Lean.PrettyPrinter.Delaborator.Options.238768327._hygCtx._hyg.4", io, boxed)] init_fn_pp_unicode_fun = "pp.unicode.fun": Bool = false,
        "(pretty printer) if set to true, use unicode `↦` notation for functions";
    #[lean_obj::lean_export("_private.Lean.PrettyPrinter.Delaborator.Options.0.Lean.initFn._@.Lean.PrettyPrinter.Delaborator.Options.3406008996._hygCtx._hyg.4", io, boxed)] init_fn_pp_match = "pp.match": Bool = true,
        "(pretty printer) disable/enable 'match' notation";
    #[lean_obj::lean_export("_private.Lean.PrettyPrinter.Delaborator.Options.0.Lean.initFn._@.Lean.PrettyPrinter.Delaborator.Options.1900330263._hygCtx._hyg.4", io, boxed)] init_fn_pp_sorry_source = "pp.sorrySource": Bool = false,
        "(pretty printer) if true, pretty print 'sorry' with its originating source position, if available";
    #[lean_obj::lean_export("_private.Lean.PrettyPrinter.Delaborator.Options.0.Lean.initFn._@.Lean.PrettyPrinter.Delaborator.Options.141571828._hygCtx._hyg.4", io, boxed)] init_fn_pp_coercions = "pp.coercions": Bool = true,
        "(pretty printer) hide coercion applications";
    #[lean_obj::lean_export("_private.Lean.PrettyPrinter.Delaborator.Options.0.Lean.initFn._@.Lean.PrettyPrinter.Delaborator.Options.2458050899._hygCtx._hyg.4", io, boxed)] init_fn_pp_coercions_types = "pp.coercions.types": Bool = false,
        "(pretty printer) display coercion applications with a type ascription";
    #[lean_obj::lean_export("_private.Lean.PrettyPrinter.Delaborator.Options.0.Lean.initFn._@.Lean.PrettyPrinter.Delaborator.Options.1378879936._hygCtx._hyg.4", io, boxed)] init_fn_pp_universes = "pp.universes": Bool = false,
        "(pretty printer) display universe";
    #[lean_obj::lean_export("_private.Lean.PrettyPrinter.Delaborator.Options.0.Lean.initFn._@.Lean.PrettyPrinter.Delaborator.Options.2604662143._hygCtx._hyg.4", io, boxed)] init_fn_pp_full_names = "pp.fullNames": Bool = false,
        "(pretty printer) display fully qualified names";
    #[lean_obj::lean_export("_private.Lean.PrettyPrinter.Delaborator.Options.0.Lean.initFn._@.Lean.PrettyPrinter.Delaborator.Options.3140146471._hygCtx._hyg.4", io, boxed)] init_fn_pp_private_names = "pp.privateNames": Bool = false,
        "(pretty printer) display internal names assigned to private declarations";
    #[lean_obj::lean_export("_private.Lean.PrettyPrinter.Delaborator.Options.0.Lean.initFn._@.Lean.PrettyPrinter.Delaborator.Options.697692632._hygCtx._hyg.4", io, boxed)] init_fn_pp_fun_binder_types = "pp.funBinderTypes": Bool = false,
        "(pretty printer) display types of lambda parameters";
    #[lean_obj::lean_export("_private.Lean.PrettyPrinter.Delaborator.Options.0.Lean.initFn._@.Lean.PrettyPrinter.Delaborator.Options.3322021038._hygCtx._hyg.4", io, boxed)] init_fn_pp_pi_binder_types = "pp.piBinderTypes": Bool = true,
        "(pretty printer) display types of pi parameters";
    #[lean_obj::lean_export("_private.Lean.PrettyPrinter.Delaborator.Options.0.Lean.initFn._@.Lean.PrettyPrinter.Delaborator.Options.1652516111._hygCtx._hyg.4", io, boxed)] init_fn_pp_pi_binder_names = "pp.piBinderNames": Bool = false,
        "(pretty printer) display names for pi parameters, even if they are unused; when `pp.piBinderNames.hygienic` is false then unused hygienic parameters are not displayed.";
    #[lean_obj::lean_export("_private.Lean.PrettyPrinter.Delaborator.Options.0.Lean.initFn._@.Lean.PrettyPrinter.Delaborator.Options.218093965._hygCtx._hyg.4", io, boxed)] init_fn_pp_pi_binder_names_hygienic = "pp.piBinderNames.hygienic": Bool = false,
        "(pretty printer) if false, disables displaying names for unused pi parameters with hygienic names.";
    #[lean_obj::lean_export("_private.Lean.PrettyPrinter.Delaborator.Options.0.Lean.initFn._@.Lean.PrettyPrinter.Delaborator.Options.3638865395._hygCtx._hyg.4", io, boxed)] init_fn_pp_foralls = "pp.foralls": Bool = true,
        "(pretty printer) display pi types that are propositions using `∀` notation rather than with dependent arrows";
    #[lean_obj::lean_export("_private.Lean.PrettyPrinter.Delaborator.Options.0.Lean.initFn._@.Lean.PrettyPrinter.Delaborator.Options.565042913._hygCtx._hyg.4", io, boxed)] init_fn_pp_let_var_types = "pp.letVarTypes": Bool = false,
        "(pretty printer) display types of let-bound variables";
    #[lean_obj::lean_export("_private.Lean.PrettyPrinter.Delaborator.Options.0.Lean.initFn._@.Lean.PrettyPrinter.Delaborator.Options.1352222462._hygCtx._hyg.4", io, boxed)] init_fn_pp_nat_lit = "pp.natLit": Bool = false,
        "(pretty printer) display raw natural number literals with `nat_lit` prefix";
    #[lean_obj::lean_export("_private.Lean.PrettyPrinter.Delaborator.Options.0.Lean.initFn._@.Lean.PrettyPrinter.Delaborator.Options.1240114214._hygCtx._hyg.4", io, boxed)] init_fn_pp_numeric_types = "pp.numericTypes": Bool = false,
        "(pretty printer) display types of numeric literals";
    #[lean_obj::lean_export("_private.Lean.PrettyPrinter.Delaborator.Options.0.Lean.initFn._@.Lean.PrettyPrinter.Delaborator.Options.1325818894._hygCtx._hyg.4", io, boxed)] init_fn_pp_mdata = "pp.mdata": Bool = false,
        "(pretty printer) displays a representation of mdata annotations";
    #[lean_obj::lean_export("_private.Lean.PrettyPrinter.Delaborator.Options.0.Lean.initFn._@.Lean.PrettyPrinter.Delaborator.Options.2248579234._hygCtx._hyg.4", io, boxed)] init_fn_pp_instantiate_m_vars = "pp.instantiateMVars": Bool = true,
        "(pretty printer) instantiate mvars before delaborating";
    #[lean_obj::lean_export("_private.Lean.PrettyPrinter.Delaborator.Options.0.Lean.initFn._@.Lean.PrettyPrinter.Delaborator.Options.2409783491._hygCtx._hyg.4", io, boxed)] init_fn_pp_mvars = "pp.mvars": Bool = true,
        "(pretty printer) display names of metavariables when true, and otherwise display them as '?_' (for expression metavariables) and as '_' (for universe level metavariables)";
    #[lean_obj::lean_export("_private.Lean.PrettyPrinter.Delaborator.Options.0.Lean.initFn._@.Lean.PrettyPrinter.Delaborator.Options.406403817._hygCtx._hyg.4", io, boxed)] init_fn_pp_mvars_levels = "pp.mvars.levels": Bool = true,
        "(pretty printer) display universe level metavariables as `?u.22` when true, and otherwise display them as '_'. When either 'pp.mvars' or 'pp.mvars.anonymous' is false, this is 'false' as well.";
    #[lean_obj::lean_export("_private.Lean.PrettyPrinter.Delaborator.Options.0.Lean.initFn._@.Lean.PrettyPrinter.Delaborator.Options.1488711282._hygCtx._hyg.4", io, boxed)] init_fn_pp_mvars_anonymous = "pp.mvars.anonymous": Bool = true,
        "(pretty printer) display names for auto-generated metavariables such as `?m.22` when true, and otherwise display them as '?_' (for expression metavariables) and as '_' (for universe level metavariables). When 'pp.mvars' is false, this is 'false' as well.";
    #[lean_obj::lean_export("_private.Lean.PrettyPrinter.Delaborator.Options.0.Lean.initFn._@.Lean.PrettyPrinter.Delaborator.Options.1250207126._hygCtx._hyg.4", io, boxed)] init_fn_pp_mvars_with_type = "pp.mvars.withType": Bool = false,
        "(pretty printer) display metavariables with a type ascription";
    #[lean_obj::lean_export("_private.Lean.PrettyPrinter.Delaborator.Options.0.Lean.initFn._@.Lean.PrettyPrinter.Delaborator.Options.1210529748._hygCtx._hyg.4", io, boxed)] init_fn_pp_mvars_delayed = "pp.mvars.delayed": Bool = false,
        "(pretty printer) display delayed assigned metavariables when true, otherwise display what they are assigned to";
    #[lean_obj::lean_export("_private.Lean.PrettyPrinter.Delaborator.Options.0.Lean.initFn._@.Lean.PrettyPrinter.Delaborator.Options.2308334303._hygCtx._hyg.4", io, boxed)] init_fn_pp_fvars_anonymous = "pp.fvars.anonymous": Bool = true,
        "(pretty printer) display names for loose free variables (not in the local context) such as `_fvar.22` when true, and otherwise display them as `_fvar._`. Useful for stabilizing output in `#guard_msgs`.";
    #[lean_obj::lean_export("_private.Lean.PrettyPrinter.Delaborator.Options.0.Lean.initFn._@.Lean.PrettyPrinter.Delaborator.Options.547122284._hygCtx._hyg.4", io, boxed)] init_fn_pp_beta = "pp.beta": Bool = false,
        "(pretty printer) apply beta-reduction when pretty printing";
    #[lean_obj::lean_export("_private.Lean.PrettyPrinter.Delaborator.Options.0.Lean.initFn._@.Lean.PrettyPrinter.Delaborator.Options.343083742._hygCtx._hyg.4", io, boxed)] init_fn_pp_structure_instances = "pp.structureInstances": Bool = true,
        "(pretty printer) display structure instances using the '{ fieldName := fieldValue, ... }' notation, or using '⟨fieldValue, ... ⟩' if structure is tagged with the '@[pp_using_anonymous_constructor]' attribute";
    #[lean_obj::lean_export("_private.Lean.PrettyPrinter.Delaborator.Options.0.Lean.initFn._@.Lean.PrettyPrinter.Delaborator.Options.1368066901._hygCtx._hyg.4", io, boxed)] init_fn_pp_structure_instances_flatten = "pp.structureInstances.flatten": Bool = true,
        "(pretty printer) flatten nested structure instances for parent projections";
    #[lean_obj::lean_export("_private.Lean.PrettyPrinter.Delaborator.Options.0.Lean.initFn._@.Lean.PrettyPrinter.Delaborator.Options.2070467515._hygCtx._hyg.4", io, boxed)] init_fn_pp_structure_instances_defaults = "pp.structureInstances.defaults": Bool = false,
        "(pretty printer) if false, omit structure instance fields that equal their default values";
    #[lean_obj::lean_export("_private.Lean.PrettyPrinter.Delaborator.Options.0.Lean.initFn._@.Lean.PrettyPrinter.Delaborator.Options.3525746343._hygCtx._hyg.4", io, boxed)] init_fn_pp_field_notation = "pp.fieldNotation": Bool = true,
        "(pretty printer) use field notation when pretty printing, including for structure projections, unless '@[pp_nodot]' is applied";
    #[lean_obj::lean_export("_private.Lean.PrettyPrinter.Delaborator.Options.0.Lean.initFn._@.Lean.PrettyPrinter.Delaborator.Options.1807480764._hygCtx._hyg.4", io, boxed)] init_fn_pp_field_notation_generalized = "pp.fieldNotation.generalized": Bool = true,
        "(pretty printer) when `pp.fieldNotation` is true, enable using generalized field notation when the argument for field notation is the first explicit argument";
    #[lean_obj::lean_export("_private.Lean.PrettyPrinter.Delaborator.Options.0.Lean.initFn._@.Lean.PrettyPrinter.Delaborator.Options.74134663._hygCtx._hyg.4", io, boxed)] init_fn_pp_explicit = "pp.explicit": Bool = false,
        "(pretty printer) display implicit arguments";
    #[lean_obj::lean_export("_private.Lean.PrettyPrinter.Delaborator.Options.0.Lean.initFn._@.Lean.PrettyPrinter.Delaborator.Options.2610318467._hygCtx._hyg.4", io, boxed)] init_fn_pp_structure_instance_types = "pp.structureInstanceTypes": Bool = false,
        "(pretty printer) display type of structure instances";
    #[lean_obj::lean_export("_private.Lean.PrettyPrinter.Delaborator.Options.0.Lean.initFn._@.Lean.PrettyPrinter.Delaborator.Options.714017495._hygCtx._hyg.4", io, boxed)] init_fn_pp_safe_shadowing = "pp.safeShadowing": Bool = true,
        "(pretty printer) allow variable shadowing if there is no collision";
    #[lean_obj::lean_export("_private.Lean.PrettyPrinter.Delaborator.Options.0.Lean.initFn._@.Lean.PrettyPrinter.Delaborator.Options.4108030048._hygCtx._hyg.4", io, boxed)] init_fn_pp_tag_app_fns = "pp.tagAppFns": Bool = false,
        "(pretty printer) tag all constants that are the function in a function application";
    #[lean_obj::lean_export("_private.Lean.PrettyPrinter.Delaborator.Options.0.Lean.initFn._@.Lean.PrettyPrinter.Delaborator.Options.760538935._hygCtx._hyg.4", io, boxed)] init_fn_pp_proofs = "pp.proofs": Bool = false,
        "(pretty printer) display proofs when true, and replace proofs appearing within expressions by `⋯` when false";
    #[lean_obj::lean_export("_private.Lean.PrettyPrinter.Delaborator.Options.0.Lean.initFn._@.Lean.PrettyPrinter.Delaborator.Options.2268496730._hygCtx._hyg.4", io, boxed)] init_fn_pp_proofs_with_type = "pp.proofs.withType": Bool = false,
        "(pretty printer) when `pp.proofs` is false, adds a type ascription to the omitted proof";
    #[lean_obj::lean_export("_private.Lean.PrettyPrinter.Delaborator.Options.0.Lean.initFn._@.Lean.PrettyPrinter.Delaborator.Options.1672848969._hygCtx._hyg.4", io, boxed)] init_fn_pp_proofs_threshold = "pp.proofs.threshold": Nat = 0,
        "(pretty printer) when `pp.proofs` is false, controls the complexity of proofs at which they begin being replaced with `⋯`";
    #[lean_obj::lean_export("_private.Lean.PrettyPrinter.Delaborator.Options.0.Lean.initFn._@.Lean.PrettyPrinter.Delaborator.Options.3524043324._hygCtx._hyg.4", io, boxed)] init_fn_pp_instances = "pp.instances": Bool = true,
        "(pretty printer) if set to false, replace inst-implicit arguments to explicit applications with placeholders";
    #[lean_obj::lean_export("_private.Lean.PrettyPrinter.Delaborator.Options.0.Lean.initFn._@.Lean.PrettyPrinter.Delaborator.Options.2232209702._hygCtx._hyg.4", io, boxed)] init_fn_pp_instance_types = "pp.instanceTypes": Bool = false,
        "(pretty printer) when printing explicit applications, show the types of inst-implicit arguments";
    #[lean_obj::lean_export("_private.Lean.PrettyPrinter.Delaborator.Options.0.Lean.initFn._@.Lean.PrettyPrinter.Delaborator.Options.750911636._hygCtx._hyg.4", io, boxed)] init_fn_pp_deep_terms = "pp.deepTerms": Bool = false,
        "(pretty printer) display deeply nested terms, replacing them with `⋯` if set to false";
    #[lean_obj::lean_export("_private.Lean.PrettyPrinter.Delaborator.Options.0.Lean.initFn._@.Lean.PrettyPrinter.Delaborator.Options.1327993095._hygCtx._hyg.4", io, boxed)] init_fn_pp_deep_terms_threshold = "pp.deepTerms.threshold": Nat = 50,
        "(pretty printer) when `pp.deepTerms` is false, the depth at which terms start being replaced with `⋯`";
    #[lean_obj::lean_export("_private.Lean.PrettyPrinter.Delaborator.Options.0.Lean.initFn._@.Lean.PrettyPrinter.Delaborator.Options.3077001566._hygCtx._hyg.4", io, boxed)] init_fn_pp_motives_pi = "pp.motives.pi": Bool = true,
        "(pretty printer) print all motives that return pi types";
    #[lean_obj::lean_export("_private.Lean.PrettyPrinter.Delaborator.Options.0.Lean.initFn._@.Lean.PrettyPrinter.Delaborator.Options.3637927591._hygCtx._hyg.4", io, boxed)] init_fn_pp_motives_non_const = "pp.motives.nonConst": Bool = false,
        "(pretty printer) print all motives that are not constant functions";
    #[lean_obj::lean_export("_private.Lean.PrettyPrinter.Delaborator.Options.0.Lean.initFn._@.Lean.PrettyPrinter.Delaborator.Options.1858164116._hygCtx._hyg.4", io, boxed)] init_fn_pp_motives_all = "pp.motives.all": Bool = false,
        "(pretty printer) print all motives";
}
