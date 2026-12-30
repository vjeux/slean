//! spec 001 FR3 under DEC-7: whether two module files hold the same module but for the proofs of
//! theorems (a theorem's `_proof_N` auxiliary theorems, statements included, being part of its proof). vjeux's Dec 14 decision lets slean prove a theorem differently (omega's pruned case
//! splits) as long as everything else is the reference's, so the files can differ in bytes while
//! holding the same module: the same imports, declaration names, kinds, universe parameters and
//! types, the same values for every declaration but a theorem, and the same extension entries,
//! except that a theorem's axioms (`exportedAxiomsExt`, computed from its proof) may be fewer, and that slean's leaves out of
//! what constants were declared as (`privateConstKindsExt`) what isn't so of the module's own (spec 014 FR112).

use crate::error::{Result, corrupt};
use crate::image::{Image, Ptr};
use crate::module::ModuleData;
use slean_base::code_exts::CodeExt;
use slean_base::hash::table::{FxHashMap, FxHashSet};
use slean_base::name;
use slean_base::names::{Name, NameLit, Part};

/// The constructor indices of `ConstantInfo.defnInfo` and `.thmInfo` (src/Lean/Declaration.lean).
const DEFN_INFO: u8 = 1;
const THM_INFO: u8 = 2;

/// `Expr.lit`'s constructor index (src/Lean/Expr.lean).
const EXPR_LIT: u8 = 9;

/// `Literal.strVal`'s constructor index.
const STR_VAL: u8 = 1;

/// The name of the extension whose entries are each theorem's axioms.
pub const EXPORTED_AXIOMS: NameLit =
    name!("_private.Lean.Util.CollectAxioms.0.Lean.exportedAxiomsExt");

/// The name of the extension whose entries are what constants were declared as.
pub const DECLARED_KINDS: NameLit =
    name!("_private.Lean.OriginalConstKind.0.Lean.privateConstKindsExt");

/// The extension whose entries are the module's IR declarations (a module without the module system
/// keeps its IR in its `.olean`).
const IR_DECLS: NameLit = CodeExt::Functions.name();

/// spec 001 DEC-9: the extensions whose entries are compiled declarations or their signatures, whose
/// free variables are `_uniq.<N>` names from Lean's name generator (`Core.ngen`): compared entry by
/// entry up to a consistent renaming of those names, each entry on its own (a declaration's free
/// variables are its own: the compiler refreshes them when it reads a declaration back).
const UNIQ_RENAMED: [(NameLit, Renamed); 4] = [
    (name!("Lean.Compiler.LCNF.baseExt"), Renamed::Lcnf),
    (name!("Lean.Compiler.LCNF.monoExt"), Renamed::Lcnf),
    (name!("Lean.Compiler.LCNF.impureSigExt"), Renamed::Plain),
    (
        name!(
            "_private.Lean.Compiler.LCNF.Specialize.0.Lean.Compiler.LCNF.Specialize.specCacheExt"
        ),
        Renamed::Wide,
    ),
];

/// spec 001 DEC-9: the extensions whose entries each carry a whole metavariable context (Mathlib's
/// `fun_prop` theorems: a `RefinedDiscrTree.LazyEntry`'s `mctx`, its local contexts and the terms
/// over its metavariables), compared entry by entry up to a renaming of their `_uniq.<N>` names,
/// with their `PersistentHashMap`s compared as maps (a map's trie follows its keys' hashes, so that
/// a renaming reshapes it) and a term's or level's cached hash allowed to differ where a renamed
/// name below it explains it.
const MCTX_RENAMED: [NameLit; 2] = [
    name!("Mathlib.Meta.FunProp.transitionTheoremsExt"),
    name!("Mathlib.Meta.FunProp.morTheoremsExt"),
];

/// spec 001 DEC-9: the extensions whose entries are a set (their state is a `PHashSet`): a module
/// exports them in the order it added them, which follows a hash map's traversal of keys that name
/// Lean's name generator numbered (`recordSimpUses` visits a simp call's used theorems, a
/// `PHashMap` of `Origin`s whose local hypotheses are `_uniq.<N>`), so a renumbering reorders them:
/// compared as multisets (vjeux, Dec 18: Stage 4a's native simp may take another number of fresh
/// names, and 8 Mathlib modules exported the same `ExtraModUse`s in another order).
const UNORDERED: NameLit = name!("_private.Lean.ExtraModUses.0.Lean.extraModUses");

/// How an extension's entries compare up to a renaming of their generated names (spec 001 DEC-9).
#[derive(Clone, Copy, PartialEq, Eq)]
enum Renamed {
    /// Compiled declarations: their join points' parameters in the order their bodies read them.
    Lcnf,
    /// Structurally.
    Plain,
    /// Structurally, the compiler's fresh binder names renamed too.
    Wide,
    /// Structurally, with maps compared as maps and cached hashes as functions of what they hash
    /// ([`MCTX_RENAMED`]).
    Mctx,
}

/// How two equivalent module files differ.
#[derive(Debug, Default, PartialEq, Eq)]
pub struct Equivalence {
    /// The theorems whose proofs differ.
    pub proofs_differ: Vec<Name>,
    /// The theorems with fewer axioms in the second file.
    pub fewer_axioms: Vec<Name>,
    /// spec 014 FR112: the names of which the first file says that they were declared as something that the module has no constant for, and the second nothing.
    pub not_declared: Vec<Name>,
    /// The auxiliary theorems of a theorem's proof (`<theorem>._proof_N`: part of that proof, DEC-7)
    /// whose statements differ.
    pub auxiliaries_differ: Vec<Name>,
    /// spec 001 DEC-9: the extensions ([`UNIQ_RENAMED`], [`MCTX_RENAMED`], and the IR declarations
    /// the caller compares) whose entries are the reference's only up to a consistent renaming of
    /// their `_uniq.<N>` names.
    pub uniq_renamed: Vec<Name>,
    /// spec 001 DEC-9: the extensions ([`UNORDERED`]) whose entries are the reference's in another
    /// order.
    pub reordered: Vec<Name>,
    /// spec 028 DEC-9: the `bv_decide` LRAT certificates (`<theorem>._cert_def_<n>`, a definition
    /// of a `String` literal) whose literal differs, all else the reference's: CaDiCaL breaks its
    /// ties as the C++ standard library it is built with does (DIFFERENCES.md, "`bv_decide`
    /// certificates on Linux"). Each proof was checked when its module was built.
    pub certificates_differ: Vec<Name>,
}

impl Equivalence {
    /// The differences that are explained ones (spec 028 DEC-9), for a verdict to name, if any.
    pub fn explained(&self) -> Option<String> {
        (!self.certificates_differ.is_empty()).then(|| {
            let names: Vec<String> = self.certificates_differ.iter().map(Name::to_string).collect();
            format!(
                "bv_decide certificates {} differ by CaDiCaL's standard-library tie-breaks (DIFFERENCES.md \"`bv_decide` certificates on Linux\", spec 028 DEC-9)",
                names.join(", ")
            )
        })
    }
}

/// spec 028 DEC-9: whether `name` is a `bv_decide` LRAT certificate's, `<theorem>._cert_def_<n>`
/// (`Lean.Elab.Term.mkAuxName `_cert_def` in `TacticContext.new`: digits and underscores).
fn is_certificate(name: &Name) -> bool {
    let Some(Part::Str(last)) = name.last() else {
        return false;
    };
    let n = last.strip_prefix("_cert_def_");
    n.is_some_and(|n| !n.is_empty() && n.bytes().all(|b| b.is_ascii_digit() || b == b'_'))
}

/// spec 028 DEC-9: the certificate literals found to differ (the reference's text, slean's), which
/// stand for each other wherever the module holds them: bv_decide `addAndCompile`s each
/// certificate, so its compiled declarations carry the literal too.
type Certificates = std::rc::Rc<Vec<(String, String)>>;

/// spec 028 DEC-9: the two literals of certificate declarations that differ only in them: both
/// definitions with the same name, universe parameters, type, hints, safety and `all`, and a
/// string literal for value on each side (`None`: they differ otherwise).
fn certificate_literals(
    cmp: &mut Cmp<'_>,
    cx: crate::image::Obj<'_>,
    cy: crate::image::Obj<'_>,
) -> Result<Option<(String, String)>> {
    if cx.tag() != DEFN_INFO || cy.tag() != DEFN_INFO {
        return Ok(None);
    }
    let (a, b) = (cmp.a, cmp.b);
    // `DefinitionVal`: `toConstantVal`, `value`, `hints`, `all`, and `safety` among the scalars.
    let (dx, dy) = (
        a.ctor(cx.field(0)?, "DefinitionVal")?,
        b.ctor(cy.field(0)?, "DefinitionVal")?,
    );
    if dx.num_objs() != 4 || dy.num_objs() != 4 || dx.scalar_u8(0)? != dy.scalar_u8(0)? {
        return Ok(None);
    }
    for i in [0, 2, 3] {
        if !cmp.same(dx.field(i)?, dy.field(i)?)? {
            return Ok(None);
        }
    }
    // `Expr.lit (.strVal s)`: `s`.
    let string_literal = |img: &Image, e: Ptr| -> Result<Option<String>> {
        if e.is_scalar() {
            return Ok(None);
        }
        let e = img.obj(e)?;
        if !e.is_ctor() || e.tag() != EXPR_LIT {
            return Ok(None);
        }
        let l = e.field(0)?;
        if l.is_scalar() || !img.obj(l)?.is_ctor() || img.obj(l)?.tag() != STR_VAL {
            return Ok(None);
        }
        Ok(Some(img.str(img.obj(l)?.field(0)?)?.to_string()))
    };
    Ok(
        match (
            string_literal(a, dx.field(1)?)?,
            string_literal(b, dy.field(1)?)?,
        ) {
            (Some(x), Some(y)) => Some((x, y)),
            _ => None,
        },
    )
}

/// Whether the first image (the reference's module) and the second (slean's) hold the same
/// module but for theorem proofs (see the module doc); `Err` names the first difference.
pub fn equivalent(reference: &Image, slean: &Image) -> Result<Equivalence> {
    equivalent_with(reference, slean, &|_, _| false)
}

/// [`equivalent`], with the modules' IR declarations (`Lean.IR.declMapExt`, entries this crate
/// cannot decode) the reference's when they differ in bytes but `ir` says the two modules' IR is the
/// same (spec 001 DEC-9: slean-oracle compares it up to the renumbering).
pub fn equivalent_with(
    reference: &Image,
    slean: &Image,
    ir: &dyn Fn(&Image, &Image) -> bool,
) -> Result<Equivalence> {
    let a = ModuleData::read(reference, reference.root())?;
    let b = ModuleData::read(slean, slean.root())?;
    let mut cmp = Cmp {
        a: reference,
        b: slean,
        equal: FxHashSet::default(),
        uniq: None,
        certificates: Certificates::default(),
    };
    let mut certificates = Vec::new();
    let mut out = Equivalence::default();
    let differ = |what: String| corrupt(format!("the modules differ: {what}"));
    if a.is_module != b.is_module || a.imports.len() != b.imports.len() {
        return Err(differ("their headers".into()));
    }
    for (x, y) in a.imports.iter().zip(&b.imports) {
        if (x.import_all, x.is_exported, x.is_meta) != (y.import_all, y.is_exported, y.is_meta)
            || !cmp.same(x.module, y.module)?
        {
            return Err(differ("their imports".into()));
        }
    }
    let mut names = |xs: &[Ptr], ys: &[Ptr]| -> Result<Option<String>> {
        let same = xs.len() == ys.len() && cmp.all_same(xs, ys)?;
        Ok((!same).then(|| names_apart(reference, slean, xs, ys)))
    };
    if let Some(why) = names(&a.const_names, &b.const_names)? {
        return Err(differ(format!("their declaration names{why}")));
    }
    // (Other helper functions of its compiled code. The rest is compared all the same, and what differs is said: else such a
    // difference, once it's known, would hide every other of that module.)
    let helpers = names(&a.extra_const_names, &b.extra_const_names)?;
    if a.constants.len() != b.constants.len() {
        return Err(differ("their declaration counts".into()));
    }
    // The module's theorems, whose `_proof_N` auxiliaries are parts of their proofs.
    let mut theorems = FxHashSet::default();
    for (&c, &name) in a.constants.iter().zip(&a.const_names) {
        if reference.ctor(c, "ConstantInfo")?.tag() == THM_INFO {
            theorems.insert(reference.name(name)?);
        }
    }
    let auxiliary = |name: &Name| {
        let mut before = name.parts();
        let its = before.rfind(|part| matches!(part, Part::Str(s) if s.starts_with("_proof_")));
        its.is_some() && theorems.contains(&before.collect())
    };
    // spec 001 DEC-7: `<theorem>._f`, the functional a theorem's recursion compiles to, a definition
    // whose value holds that theorem's proof (Stage 4a's native simp, Dec 18:
    // Mathlib.Analysis.Real.Pi.Irrational's `cosPoly_natDegree_le._f`).
    let functional =
        |name: &Name| name.last() == Some(Part::Str("_f")) && theorems.contains(&name.prefix());
    for ((&x, &y), &name) in a.constants.iter().zip(&b.constants).zip(&a.const_names) {
        let name = reference.name(name)?;
        let (cx, cy) = (
            reference.ctor(x, "ConstantInfo")?,
            slean.ctor(y, "ConstantInfo")?,
        );
        if cx.tag() == THM_INFO && cy.tag() == THM_INFO {
            // `TheoremVal`: `toConstantVal` (name, universe parameters, type), `value`, `all`.
            let (tx, ty) = (
                reference.ctor(cx.field(0)?, "TheoremVal")?,
                slean.ctor(cy.field(0)?, "TheoremVal")?,
            );
            if tx.num_objs() != 3 || ty.num_objs() != 3 {
                return Err(differ(format!("the shape of theorem {name}")));
            }
            if !cmp.same(tx.field(2)?, ty.field(2)?)? {
                return Err(differ(format!(
                    "the `all` list of theorem {name}{}",
                    first_apart(reference, slean, tx.field(2)?, ty.field(2)?)
                )));
            }
            if !cmp.same(tx.field(0)?, ty.field(0)?)? {
                // `ConstantVal`: `name`, `levelParams`, `type`; an auxiliary's type may differ.
                let (vx, vy) = (
                    reference.ctor(tx.field(0)?, "ConstantVal")?,
                    slean.ctor(ty.field(0)?, "ConstantVal")?,
                );
                if !auxiliary(&name)
                    || vx.num_objs() != 3
                    || vy.num_objs() != 3
                    || !cmp.same(vx.field(0)?, vy.field(0)?)?
                    || !cmp.same(vx.field(1)?, vy.field(1)?)?
                {
                    return Err(differ(format!(
                        "the statement of theorem {name}{}",
                        constant_val_part(&mut cmp, &vx, &vy)
                    )));
                }
                out.auxiliaries_differ.push(name.clone());
            }
            if !cmp.same(tx.field(1)?, ty.field(1)?)? {
                out.proofs_differ.push(name);
            }
        } else if cx.tag() == DEFN_INFO
            && cy.tag() == DEFN_INFO
            && functional(&name)
            && !cmp.same(x, y)?
        {
            // `DefinitionVal`: `toConstantVal`, `value`, `hints`, `all`, and the safety scalar:
            // all but the value compared.
            let (dx, dy) = (
                reference.ctor(cx.field(0)?, "DefinitionVal")?,
                slean.ctor(cy.field(0)?, "DefinitionVal")?,
            );
            if dx.num_objs() != 4
                || dy.num_objs() != 4
                || dx.scalars() != dy.scalars()
                || ![0, 2, 3].iter().try_fold(true, |ok, &i| -> Result<bool> {
                    Ok(ok && cmp.same(dx.field(i)?, dy.field(i)?)?)
                })?
            {
                return Err(differ(format!(
                    "declaration {name}{}",
                    declaration_part(&mut cmp, cx.tag(), cy.tag(), x, y)
                )));
            }
            out.proofs_differ.push(name);
        } else if !cmp.same(x, y)? {
            match is_certificate(&name)
                .then(|| certificate_literals(&mut cmp, cx, cy))
                .transpose()?
                .flatten()
            {
                Some(literals) => {
                    certificates.push(literals);
                    out.certificates_differ.push(name);
                }
                None => {
                    return Err(differ(format!(
                        "declaration {name}{}",
                        declaration_part(&mut cmp, cx.tag(), cy.tag(), x, y)
                    )));
                }
            }
        }
    }
    cmp.certificates = Certificates::new(certificates);
    if a.entries.len() != b.entries.len() {
        return Err(differ("their extensions".into()));
    }
    let mut apart = Vec::new();
    for (&(nx, ex), &(ny, ey)) in a.entries.iter().zip(&b.entries) {
        if !cmp.same(nx, ny)? {
            let names = |img: &Image, es: &[(_, _)]| -> Vec<String> {
                es.iter()
                    .map(|&(n, _)| img.name_string(n).unwrap_or_default())
                    .collect()
            };
            let (ra, sb) = (names(reference, &a.entries), names(slean, &b.entries));
            let i = ra.iter().zip(&sb).position(|(x, y)| x != y).unwrap_or(0);
            return Err(differ(format!(
                "their extensions' names: entry {i} is {} in the reference, {} here (reference {:?}, slean {:?})",
                ra.get(i).cloned().unwrap_or_default(),
                sb.get(i).cloned().unwrap_or_default(),
                &ra[i.saturating_sub(2)..(i + 3).min(ra.len())],
                &sb[i.saturating_sub(2)..(i + 3).min(sb.len())]
            )));
        }
        if cmp.same(ex, ey)? {
            continue;
        }
        let ext = reference.name(nx)?;
        match entries_apart(&mut cmp, &ext, ex, ey, ir, &mut out)? {
            None => {}
            Some(why) if helpers.is_none() => {
                return Err(differ(format!("the entries of {ext}{why}")));
            }
            Some(_) => apart.push(ext),
        }
    }
    let Some(helpers) = helpers else {
        return Ok(out);
    };
    let entries = match &apart[..] {
        [] => String::new(),
        apart => {
            let apart: Vec<String> = apart.iter().map(Name::to_string).collect();
            format!(", and the entries of {}", apart.join(", "))
        }
    };
    Err(differ(format!("their auxiliary names{helpers}{entries}")))
}

/// How the entries `ex` and `ey` of the extension `ext` differ but for what an equivalence allows, which `out` gets: `None`
/// if they don't.
fn entries_apart(
    cmp: &mut Cmp<'_>,
    ext: &Name,
    ex: Ptr,
    ey: Ptr,
    ir: &dyn Fn(&Image, &Image) -> bool,
    out: &mut Equivalence,
) -> Result<Option<String>> {
    let (reference, slean) = (cmp.a, cmp.b);
    let is = |lit: NameLit| lit.is(ext.parts());
    let renamed = UNIQ_RENAMED.into_iter().find(|&(lit, _)| is(lit));
    let mctx = MCTX_RENAMED.into_iter().any(is);
    if let Some(how) = renamed.map_or(mctx.then_some(Renamed::Mctx), |(_, how)| Some(how)) {
        if let Some((i, why)) = uniq_mismatch(reference, slean, ex, ey, how, &cmp.certificates)? {
            let why = if why.is_empty() {
                why
            } else {
                format!("; {why}")
            };
            let entry = entry_at(reference, slean, ex, ey, i);
            return Ok(Some(format!("{entry}{why}")));
        }
        out.uniq_renamed.push(ext.clone());
        return Ok(None);
    }
    if is(UNORDERED) {
        if !same_as_multisets(reference, slean, ex, ey)? {
            return Ok(Some(multisets_apart(reference, slean, ex, ey)));
        }
        out.reordered.push(ext.clone());
        return Ok(None);
    }
    if is(IR_DECLS) && ir(reference, slean) {
        out.uniq_renamed.push(ext.clone());
        return Ok(None);
    }
    if is(EXPORTED_AXIOMS) {
        fewer_axioms(cmp, ex, ey, out)?;
        return Ok(None);
    }
    if is(DECLARED_KINDS) {
        without_what_isnt_so(cmp, ex, ey, out)?;
        return Ok(None);
    }
    if !same_up_to_renaming(reference, slean, ex, ey, &cmp.certificates)? {
        return Ok(Some(first_unequal(
            reference,
            slean,
            ex,
            ey,
            &cmp.certificates,
        )));
    }
    out.uniq_renamed.push(ext.clone());
    Ok(None)
}

/// What differs in two declarations, for a difference's message: their kinds, or the first of
/// their type and their value (the declaration's `ConstantVal` and the field after it) that differs.
fn declaration_part(cmp: &mut Cmp<'_>, kx: u8, ky: u8, x: Ptr, y: Ptr) -> String {
    const KINDS: [&str; 8] = [
        "axiom",
        "definition",
        "theorem",
        "opaque",
        "quotient",
        "inductive",
        "constructor",
        "recursor",
    ];
    let kind = |k: u8| KINDS.get(k as usize).copied().unwrap_or("declaration");
    if kx != ky {
        return format!(": a {} in the reference, a {} here", kind(kx), kind(ky));
    }
    let mut part = || -> Result<(&'static str, String)> {
        let (vx, vy) = (
            cmp.a.obj(cmp.a.obj(x)?.field(0)?)?,
            cmp.b.obj(cmp.b.obj(y)?.field(0)?)?,
        );
        let (cx, cy) = (cmp.a.obj(vx.field(0)?)?, cmp.b.obj(vy.field(0)?)?);
        Ok(if !cmp.same(cx.field(2)?, cy.field(2)?)? {
            (
                "its type",
                first_apart(cmp.a, cmp.b, cx.field(2)?, cy.field(2)?),
            )
        } else if vx.num_objs() > 1 && !cmp.same(vx.field(1)?, vy.field(1)?)? {
            (
                "its value",
                first_apart(cmp.a, cmp.b, vx.field(1)?, vy.field(1)?),
            )
        } else {
            ("its other fields", String::new())
        })
    };
    let (what, apart) = part().unwrap_or(("unreadable", String::new()));
    format!(" (a {}: {what}{apart})", kind(kx))
}

/// Which part of two theorems' `ConstantVal`s (`name levelParams type`) differs, and where it parts,
/// for a difference's message: its type, its universe parameters or its name.
fn constant_val_part(
    cmp: &mut Cmp<'_>,
    vx: &crate::image::Obj<'_>,
    vy: &crate::image::Obj<'_>,
) -> String {
    let mut part = || -> Result<String> {
        for (k, what) in [
            (2, "its type"),
            (1, "its universe parameters"),
            (0, "its name"),
        ] {
            if !cmp.same(vx.field(k)?, vy.field(k)?)? {
                return Ok(format!(
                    " ({what}{})",
                    first_apart(cmp.a, cmp.b, vx.field(k)?, vy.field(k)?)
                ));
            }
        }
        Ok(String::new())
    };
    part().unwrap_or_default()
}

/// Where two extensions' entries part, for a difference's message: the first entry not the same
/// byte for byte (its position and the first name found in it, which names a compiled declaration
/// or a rule), or both counts when they differ.
fn first_unequal(a: &Image, b: &Image, ex: Ptr, ey: Ptr, certificates: &Certificates) -> String {
    let (Ok(xs), Ok(ys)) = (a.array(ex), b.array(ey)) else {
        return String::new();
    };
    let (xs, ys): (Vec<Ptr>, Vec<Ptr>) = (xs.collect(), ys.collect());
    if xs.len() != ys.len() {
        return format!(": {} entries in the reference, {} here", xs.len(), ys.len());
    }
    let mut cmp = Cmp {
        a,
        b,
        equal: FxHashSet::default(),
        uniq: None,
        certificates: certificates.clone(),
    };
    for (i, (&x, &y)) in xs.iter().zip(&ys).enumerate() {
        if !cmp.same(x, y).unwrap_or(false) {
            return format!(
                ": entry {i} of {} ({} in the reference, {} here)",
                xs.len(),
                entry_label(a, x),
                entry_label(b, y)
            ) + &first_apart(a, b, x, y);
        }
    }
    String::new()
}

/// Entry `i` of two extensions' entries, for a difference's message (both counts when they differ).
fn entry_at(a: &Image, b: &Image, ex: Ptr, ey: Ptr, i: usize) -> String {
    let (Ok(xs), Ok(ys)) = (a.array(ex), b.array(ey)) else {
        return String::new();
    };
    let (xs, ys): (Vec<Ptr>, Vec<Ptr>) = (xs.collect(), ys.collect());
    match (xs.get(i), ys.get(i)) {
        (Some(&x), Some(&y)) if xs.len() == ys.len() => {
            format!(
                ": entry {i} of {} ({} in the reference, {} here)",
                xs.len(),
                entry_label(a, x),
                entry_label(b, y)
            ) + &first_apart(a, b, x, y)
        }
        _ => format!(": {} entries in the reference, {} here", xs.len(), ys.len()),
    }
}

/// Where two objects of the same shape first part, walked side by side children first (at most
/// 100,000 objects, 400 deep), for a difference's message: `; first apart at <path>: <what>`, each
/// step of the path a constructor's tag and the field taken; names compare as names and strings
/// as strings, and an object's own scalars (a cached hash, flags) only once its children agree.
fn first_apart(a: &Image, b: &Image, x: Ptr, y: Ptr) -> String {
    struct Walk<'i> {
        a: &'i Image,
        b: &'i Image,
        seen: FxHashSet<(Ptr, Ptr)>,
    }
    impl Walk<'_> {
        fn apart(&mut self, p: Ptr, q: Ptr, path: &str, depth: usize) -> Option<String> {
            if p.is_scalar() || q.is_scalar() {
                return (p != q).then(|| format!("at {path}: boxed {} | {}", p.0 >> 1, q.0 >> 1));
            }
            if depth > 400 || self.seen.len() > 100_000 || !self.seen.insert((p, q)) {
                return None;
            }
            if let (Ok(np), Ok(nq)) = (self.a.name(p), self.b.name(q)) {
                return (np != nq).then(|| format!("at {path}: name {np} | {nq}"));
            }
            let (op, oq) = (self.a.obj(p).ok()?, self.b.obj(q).ok()?);
            if let (Ok(sp), Ok(sq)) = (op.str(), oq.str()) {
                return (sp != sq).then(|| format!("at {path}: string {sp:?} | {sq:?}"));
            }
            if op.tag() != oq.tag() || op.num_objs() != oq.num_objs() {
                return Some(format!(
                    "at {path}: constructor {} with {} fields | {} with {}",
                    op.tag(),
                    op.num_objs(),
                    oq.tag(),
                    oq.num_objs()
                ));
            }
            let children: Vec<(Ptr, Ptr)> = op.children().into_iter().zip(oq.children()).collect();
            for (i, (cp, cq)) in children.into_iter().enumerate() {
                if let Some(r) = self.apart(cp, cq, &format!("{path}/{}.{i}", op.tag()), depth + 1)
                {
                    return Some(r);
                }
            }
            (op.scalars() != oq.scalars()).then(|| {
                format!(
                    "at {path}: scalars {:02x?} | {:02x?}",
                    op.scalars(),
                    oq.scalars()
                )
            })
        }
    }
    let mut w = Walk {
        a,
        b,
        seen: FxHashSet::default(),
    };
    w.apart(x, y, "", 0)
        .map(|r| format!("; first apart {r}"))
        .unwrap_or_default()
}

/// The first `Name` among an entry's fields and theirs (two levels down), or its constructor.
fn entry_label(img: &Image, p: Ptr) -> String {
    let name = |q: Ptr| {
        (!q.is_scalar())
            .then(|| img.name_string(q).ok())
            .flatten()
            .filter(|s| s != "[anonymous]")
    };
    let Ok(o) = img.obj(p) else {
        return "?".into();
    };
    for f in o.fields() {
        if let Some(s) = name(f) {
            return s;
        }
        if let Ok(g) = img.obj(f) {
            if let Some(s) = g.fields().find_map(name) {
                return s;
            }
        }
    }
    format!("a constructor {} with {} fields", o.tag(), o.num_objs())
}

/// spec 001 DEC-9: any other extension's entries, all of them up to one consistent renaming of
/// their `_uniq.<N>` names, their `PersistentHashMap`s compared as maps and a cached hash in an
/// object's first scalar word where a renamed name below it explains it (an Aesop rule set's rules
/// named by fresh names, Mathlib's `measurability`; Verso docstrings' local contexts).
fn same_up_to_renaming(
    a: &Image,
    b: &Image,
    ex: Ptr,
    ey: Ptr,
    certificates: &Certificates,
) -> Result<bool> {
    Cmp {
        a,
        b,
        equal: FxHashSet::default(),
        certificates: certificates.clone(),
        uniq: Some(Uniq {
            maps: true,
            ..Uniq::default()
        }),
    }
    .same(ex, ey)
}

/// spec 001 DEC-9: [`UNORDERED`]'s entries, the reference's and slean's, as multisets: each entry of
/// the reference's the same as one of slean's, each of slean's used once.
fn same_as_multisets(a: &Image, b: &Image, ex: Ptr, ey: Ptr) -> Result<bool> {
    let xs: Vec<Ptr> = a.array(ex)?.collect();
    let mut ys: Vec<Option<Ptr>> = b.array(ey)?.map(Some).collect();
    if xs.len() != ys.len() {
        return Ok(false);
    }
    let mut cmp = Cmp {
        a,
        b,
        equal: FxHashSet::default(),
        uniq: None,
        certificates: Certificates::default(),
    };
    'x: for x in xs {
        for slot in ys.iter_mut() {
            if let Some(y) = *slot
                && cmp.same(x, y)?
            {
                *slot = None;
                continue 'x;
            }
        }
        return Ok(false);
    }
    Ok(true)
}

/// Where two modules' name lists part, for a difference's message: their counts when they differ,
/// the names each side alone has (five of each at most), or, with the same names, the first
/// position where their orders part.
fn names_apart(a: &Image, b: &Image, xs: &[Ptr], ys: &[Ptr]) -> String {
    let names = |img: &Image, ps: &[Ptr]| -> Vec<Name> {
        let name = |&p| img.name(p).unwrap_or_else(|_| name!("_").into());
        ps.iter().map(name).collect()
    };
    let (nx, ny) = (names(a, xs), names(b, ys));
    let set = |v: &[Name]| -> FxHashSet<Name> { v.iter().cloned().collect() };
    let (sx, sy) = (set(&nx), set(&ny));
    let only = |v: &[Name], other: &FxHashSet<Name>| -> Vec<String> {
        let only = v.iter().filter(|n| !other.contains(*n));
        let mut only: Vec<String> = only.map(Name::to_string).collect();
        if only.len() > 5 {
            let more = only.split_off(5).len();
            only.push(format!("{more} more"));
        }
        only
    };
    let (ox, oy) = (only(&nx, &sy), only(&ny, &sx));
    let mut parts = Vec::new();
    if nx.len() != ny.len() {
        parts.push(format!("{} in the reference, {} here", nx.len(), ny.len()));
    }
    if !ox.is_empty() {
        parts.push(format!("only in the reference: {}", ox.join(", ")));
    }
    if !oy.is_empty() {
        parts.push(format!("only here: {}", oy.join(", ")));
    }
    if ox.is_empty()
        && oy.is_empty()
        && let Some(i) = nx.iter().zip(&ny).position(|(x, y)| x != y)
    {
        parts.push(format!(
            "the same names in another order, first apart at #{i}: {} | {}",
            nx[i], ny[i]
        ));
    }
    if parts.is_empty() {
        String::new()
    } else {
        format!(" ({})", parts.join("; "))
    }
}

/// Which of [`UNORDERED`]'s entries one side alone has, for a difference's message: each by its
/// first name and its scalar bytes (an `ExtraModUse`: its module, `isExported` and `isMeta`), five of
/// each side at most, with the counts when they differ.
fn multisets_apart(a: &Image, b: &Image, ex: Ptr, ey: Ptr) -> String {
    let (Ok(xs), Ok(ys)) = (a.array(ex), b.array(ey)) else {
        return String::new();
    };
    let xs: Vec<Ptr> = xs.collect();
    let mut ys: Vec<Option<Ptr>> = ys.map(Some).collect();
    let (nx, ny) = (xs.len(), ys.len());
    let mut cmp = Cmp {
        a,
        b,
        equal: FxHashSet::default(),
        uniq: None,
        certificates: Certificates::default(),
    };
    let mut only_x = Vec::new();
    'x: for x in xs {
        for slot in ys.iter_mut() {
            if let Some(y) = *slot
                && cmp.same(x, y).unwrap_or(false)
            {
                *slot = None;
                continue 'x;
            }
        }
        only_x.push(x);
    }
    let text = |img: &Image, p: Ptr| {
        let scalars = img.obj(p).map(|o| o.scalars().to_vec()).unwrap_or_default();
        format!("{} {scalars:?}", entry_label(img, p))
    };
    let mut parts = Vec::new();
    if nx != ny {
        parts.push(format!("{nx} in the reference, {ny} here"));
    }
    let ox: Vec<String> = only_x.iter().take(5).map(|&p| text(a, p)).collect();
    let oy: Vec<String> = ys.iter().flatten().take(5).map(|&p| text(b, p)).collect();
    if !ox.is_empty() {
        parts.push(format!("only in the reference: {}", ox.join(", ")));
    }
    if !oy.is_empty() {
        parts.push(format!("only here: {}", oy.join(", ")));
    }
    if parts.is_empty() {
        String::new()
    } else {
        format!(" ({})", parts.join("; "))
    }
}

/// `exportedAxiomsExt`'s entries, `(declaration, axioms)` pairs: the same declarations, each
/// with the reference's axioms or some of them (a proof that skips work may use fewer).
fn fewer_axioms(cmp: &mut Cmp<'_>, ex: Ptr, ey: Ptr, out: &mut Equivalence) -> Result<()> {
    let (a, b) = (cmp.a, cmp.b);
    let xs: Vec<Ptr> = a.array(ex)?.collect();
    let ys: Vec<Ptr> = b.array(ey)?.collect();
    let differ = || corrupt("the modules differ: the entries of exportedAxiomsExt");
    if xs.len() != ys.len() {
        return Err(differ());
    }
    for (&x, &y) in xs.iter().zip(&ys) {
        let (px, py) = (a.ctor(x, "Prod")?, b.ctor(y, "Prod")?);
        if !cmp.same(px.field(0)?, py.field(0)?)? {
            return Err(differ());
        }
        let names = |img: &Image, p: Ptr| -> Result<FxHashSet<Name>> {
            img.array(p)?.map(|n| img.name(n)).collect()
        };
        let (ax, ay) = (names(a, px.field(1)?)?, names(b, py.field(1)?)?);
        if !ay.is_subset(&ax) {
            return Err(differ());
        }
        if ay.len() < ax.len() {
            out.fewer_axioms.push(a.name(px.field(0)?)?);
        }
    }
    Ok(())
}

/// `privateConstKindsExt`'s entries, `(declaration, kind)` pairs: slean's are those of the reference's that are so of a constant of the module, all of them and in the same order
/// (spec 014 FR112). An entry that isn't so is of a theorem or a definition that the kernel refused, or whose statement is wrong, its error dropped.
fn without_what_isnt_so(cmp: &mut Cmp<'_>, ex: Ptr, ey: Ptr, out: &mut Equivalence) -> Result<()> {
    let (a, b) = (cmp.a, cmp.b);
    let differ = || corrupt("the modules differ: the entries of privateConstKindsExt");
    // (of the last part, which has all constants: both modules have the same, or this isn't asked)
    let own = ModuleData::read(a, a.root())?.constants.into_iter();
    let own = own.map(|c| {
        let c = crate::decode::constant_at(a, c)?;
        Ok((a.name(c.name())?, c.kind_number()))
    });
    let own: FxHashMap<Name, u64> = own.collect::<Result<_>>()?;
    let mut theirs = b.array(ey)?.collect::<Vec<_>>().into_iter().peekable();
    for x in a.array(ex)? {
        let (name, kind) = {
            let x = a.ctor(x, "Prod")?;
            (a.name(x.field(0)?)?, x.field(1)?.unbox())
        };
        let is_so = kind.is_some() && own.get(&name).copied() == kind;
        match theirs.next_if(|_| is_so) {
            Some(y) if cmp.same(x, y)? => {}
            None if !is_so => out.not_declared.push(name),
            _ => return Err(differ()),
        }
    }
    match theirs.next() {
        None => Ok(()),
        Some(_) => Err(differ()),
    }
}

/// spec 001 DEC-9: [`UNIQ_RENAMED`]'s and [`MCTX_RENAMED`]'s entries, the reference's and slean's,
/// compared one by one, each up to its own consistent renaming of `_uniq.<N>` names (a renaming
/// merging two names or splitting one is no renaming: the entries differ): the first entry that
/// differs (the shorter count when the counts differ) with where a compiled declaration parts, `None`
/// when every entry is the same.
fn uniq_mismatch(
    a: &Image,
    b: &Image,
    ex: Ptr,
    ey: Ptr,
    how: Renamed,
    certificates: &Certificates,
) -> Result<Option<(usize, String)>> {
    let xs: Vec<Ptr> = a.array(ex)?.collect();
    let ys: Vec<Ptr> = b.array(ey)?.collect();
    if xs.len() != ys.len() {
        return Ok(Some((xs.len().min(ys.len()), String::new())));
    }
    let mut plain = FxHashMap::default();
    for (i, (&x, &y)) in xs.iter().zip(&ys).enumerate() {
        let mut cmp = Cmp {
            a,
            b,
            equal: FxHashSet::default(),
            certificates: certificates.clone(),
            uniq: Some(Uniq {
                wide: how == Renamed::Wide,
                maps: how == Renamed::Mctx,
                ..Uniq::default()
            }),
        };
        let (same, why) = if how == Renamed::Lcnf {
            let mut l = Lcnf {
                cmp: &mut cmp,
                plain: &mut plain,
                why: None,
                jumps: FxHashMap::default(),
                done: FxHashMap::default(),
                unused: vec![],
            };
            (l.decl(x, y)?, l.why)
        } else {
            (cmp.same(x, y)?, None)
        };
        if !same {
            return Ok(Some((i, why.unwrap_or_default())));
        }
    }
    Ok(None)
}

/// spec 001 DEC-9: two compiled declarations (`Lean.Compiler.LCNF.Decl`, Lean v4.36.0's object
/// layouts: `Code`, `FunDecl`, `Cases`, `Alt`) compared up to their `_uniq` renaming and, for each
/// join point, the order of its parameters: Lean's compiler orders a join point's parameters by its
/// free variables' names, hash first, so a renaming reorders them (and its jumps' arguments). They are
/// told apart by what the join point's jumps give them ([`Lcnf::parameters`]); everything else, a
/// declaration's own parameters and a local function's included, compares in its exact order.
struct Lcnf<'c, 'a> {
    cmp: &'c mut Cmp<'a>,
    /// Whether an object of the reference's holds no generated name ([`Lcnf::plain`]).
    plain: &'c mut FxHashMap<u64, bool>,
    /// Where the comparison first found the two sides apart, for a difference's message.
    why: Option<String>,
    /// The arguments of the jumps seen so far to each join point (by the reference's name for it), jump by
    /// jump.
    jumps: FxHashMap<Vec<u64>, Vec<Jump>>,
    /// Which parameter is which, of each join point that is done.
    done: FxHashMap<Vec<u64>, Vec<(usize, usize)>>,
    /// The join points that nothing jumps to, for the end ([`Lcnf::unused`]).
    unused: Vec<(Ptr, Ptr)>,
}

/// The arguments of a jump on the two sides.
type Jump = (Vec<Ptr>, Vec<Ptr>);

/// `Code`'s constructors (src/Lean/Compiler/LCNF/Basic.lean).
const CODE_LET: u8 = 0;
const CODE_FUN: u8 = 1;
const CODE_JP: u8 = 2;
const CODE_JMP: u8 = 3;
const CODE_CASES: u8 = 4;
#[cfg(test)]
const CODE_RETURN: u8 = 5;

impl<'a> Lcnf<'_, 'a> {
    /// The two sides are apart here (the first place recorded).
    fn no(&mut self, at: &str) -> Result<bool> {
        self.why
            .get_or_insert_with(|| format!("the compiled code parts in {at} of equiv.rs"));
        Ok(false)
    }

    /// A `Decl`: `toSignature` (its own parameters in their order), `value`, `inlineAttr?`, and its
    /// scalars, `value`'s code compared as code.
    fn decl(&mut self, x: Ptr, y: Ptr) -> Result<bool> {
        let (ox, oy) = (self.cmp.a.obj(x)?, self.cmp.b.obj(y)?);
        if !ox.is_ctor() || !oy.is_ctor() || ox.num_objs() != 3 || oy.num_objs() != 3 {
            return self.cmp.same(x, y);
        }
        if ox.tag() != oy.tag() || ox.scalars() != oy.scalars() {
            return self.no("decl, check 1");
        }
        if !self.cmp.same(ox.field(0)?, oy.field(0)?)?
            || !self.cmp.same(ox.field(2)?, oy.field(2)?)?
        {
            return self.no("decl, check 2");
        }
        // `DeclValue.code code` (constructor 0), else compared as it is.
        let (vx, vy) = (ox.field(1)?, oy.field(1)?);
        let (dx, dy) = (self.cmp.a.obj(vx)?, self.cmp.b.obj(vy)?);
        if dx.is_ctor()
            && dy.is_ctor()
            && dx.tag() == 0
            && dy.tag() == 0
            && dx.num_objs() == 1
            && dy.num_objs() == 1
        {
            return Ok(self.code(dx.field(0)?, dy.field(0)?)? && self.unused()?);
        }
        self.cmp.same(vx, vy)
    }

    fn code(&mut self, x: Ptr, y: Ptr) -> Result<bool> {
        // A `let`, `fun` or `jp`'s continuation is the next turn of the loop, not a call: code is
        // long chains of them.
        let (mut x, mut y) = (x, y);
        loop {
            if x.is_scalar() || y.is_scalar() {
                return self.cmp.same(x, y);
            }
            let (a, b) = (self.cmp.a, self.cmp.b);
            let (ox, oy) = (a.obj(x)?, b.obj(y)?);
            if !ox.is_ctor()
                || !oy.is_ctor()
                || ox.tag() != oy.tag()
                || ox.num_objs() != oy.num_objs()
                || ox.scalars() != oy.scalars()
            {
                return self.no("code, check 1");
            }
            match ox.tag() {
                CODE_LET => {
                    if !self.cmp.same(ox.field(0)?, oy.field(0)?)? {
                        // `LetDecl`: `fvarId binderName type value`: which part differs.
                        const PARTS: [&str; 4] = ["variable", "binder name", "type", "value"];
                        let (dx, dy) = (a.obj(ox.field(0)?)?, b.obj(oy.field(0)?)?);
                        let part = (0..dx.num_objs().min(dy.num_objs()).min(4))
                            .find(|&k| {
                                let saved = self.cmp.uniq.clone();
                                let same = dx
                                    .field(k)
                                    .and_then(|p| dy.field(k).and_then(|q| self.cmp.same(p, q)));
                                self.cmp.uniq = saved;
                                !same.unwrap_or(false)
                            })
                            .map_or("its shape", |k| PARTS[k]);
                        let name = |img: &Image, d: &crate::image::Obj<'_>| {
                            d.field(1)
                                .and_then(|n| img.name_string(n))
                                .unwrap_or_default()
                        };
                        return self.no(&format!(
                            "a let's {part} (let {} in the reference, {} here)",
                            name(a, &dx),
                            name(b, &dy)
                        ));
                    }
                }
                CODE_JP => {
                    let (jx, jy) = (ox.field(0)?, oy.field(0)?);
                    return self.join_point((jx, ox.field(1)?), (jy, oy.field(1)?));
                }
                CODE_FUN => {
                    if !self.fun_decl(ox.field(0)?, oy.field(0)?)? {
                        return self.inside(ox.field(0)?);
                    }
                }
                _ => return self.code_end(x, y),
            }
            (x, y) = (ox.field(1)?, oy.field(1)?);
        }
    }

    /// Code that ends a chain: a jump, a `cases`, or anything else compared as it is.
    fn code_end(&mut self, x: Ptr, y: Ptr) -> Result<bool> {
        let (a, b) = (self.cmp.a, self.cmp.b);
        let (ox, oy) = (a.obj(x)?, b.obj(y)?);
        match ox.tag() {
            CODE_JMP => {
                if !self.cmp.same(ox.field(0)?, oy.field(0)?)? {
                    return self.no("code_end, check 1");
                }
                let (ax, ay) = (
                    self.cmp.a.array(ox.field(1)?)?.collect::<Vec<_>>(),
                    self.cmp.b.array(oy.field(1)?)?.collect::<Vec<_>>(),
                );
                if ax.len() != ay.len() {
                    return self.no("code_end, check 2");
                }
                // (compared once every jump to the join point is known: [`Lcnf::join_point`])
                let jp = uniq_number(a, ox.field(0)?)?.unwrap_or_default();
                if let Some(jumps) = self.jumps.get_mut(&jp) {
                    jumps.push((ax, ay));
                    return Ok(true);
                }
                let given: Vec<(Ptr, Ptr)> = match self.done.get(&jp) {
                    Some(pairs) if pairs.len() == ax.len() => {
                        pairs.iter().map(|&(i, j)| (ax[i], ay[j])).collect()
                    }
                    _ => ax.into_iter().zip(ay).collect(),
                };
                for (x, y) in given {
                    if !self.cmp.same(x, y)? {
                        return self.no("code_end, check 3");
                    }
                }
                Ok(true)
            }
            CODE_CASES => {
                // `Cases.mk typeName resultType discr alts`; each `Alt`'s code compared as code.
                let (cx, cy) = (self.cmp.a.obj(ox.field(0)?)?, self.cmp.b.obj(oy.field(0)?)?);
                if !cx.is_ctor() || !cy.is_ctor() || cx.num_objs() != 4 || cy.num_objs() != 4 {
                    return self.cmp.same(x, y);
                }
                for k in 0..3 {
                    if !self.cmp.same(cx.field(k)?, cy.field(k)?)? {
                        return self.no("code_end, check 6");
                    }
                }
                let (ax, ay) = (
                    self.cmp.a.array(cx.field(3)?)?.collect::<Vec<_>>(),
                    self.cmp.b.array(cy.field(3)?)?.collect::<Vec<_>>(),
                );
                if ax.len() != ay.len() {
                    return self.no("code_end, check 7");
                }
                for (&p, &q) in ax.iter().zip(&ay) {
                    let (op, oq) = (self.cmp.a.obj(p)?, self.cmp.b.obj(q)?);
                    if !op.is_ctor()
                        || !oq.is_ctor()
                        || op.tag() != oq.tag()
                        || op.num_objs() != oq.num_objs()
                        || op.num_objs() == 0
                    {
                        return self.no("code_end, check 8");
                    }
                    // The code is an alternative's last field (`alt ctorName params code`, `default code`).
                    let last = op.num_objs() - 1;
                    for k in 0..last {
                        if !self.cmp.same(op.field(k)?, oq.field(k)?)? {
                            return self.no("code_end, check 9");
                        }
                    }
                    if !self.code(op.field(last)?, oq.field(last)?)? {
                        return self.no("code_end, check 10");
                    }
                }
                Ok(true)
            }
            _ => self.cmp.same(x, y),
        }
    }

    /// The two sides part inside the local function or join point `d` of the reference's: its binder
    /// name (`FunDecl` field 1) added to where.
    fn inside(&mut self, d: Ptr) -> Result<bool> {
        let name = self.cmp.a.obj(d).and_then(|d| d.field(1));
        let name = name.and_then(|n| self.cmp.a.name_string(n));
        self.no("code, check 3")?;
        if let Some(w) = self.why.as_mut() {
            w.push_str(&format!(", in {}", name.unwrap_or_default()));
        }
        Ok(false)
    }

    /// A `FunDecl` (`mk fvarId binderName params type value`) of a local function, its parameters in
    /// their order.
    fn fun_decl(&mut self, x: Ptr, y: Ptr) -> Result<bool> {
        let (ox, oy) = (self.cmp.a.obj(x)?, self.cmp.b.obj(y)?);
        if !ox.is_ctor() || !oy.is_ctor() || ox.num_objs() != 5 || oy.num_objs() != 5 {
            return self.cmp.same(x, y);
        }
        // (its name, parameters and type)
        for k in 0..4 {
            if !self.cmp.same(ox.field(k)?, oy.field(k)?)? {
                return self.no("fun_decl, check 1");
            }
        }
        self.code(ox.field(4)?, oy.field(4)?)
    }

    /// A join point (its `FunDecl`) and the code after it, on each side. That code comes first: its jumps
    /// say which parameter of one side is which of the other's.
    fn join_point(&mut self, (x, after_x): (Ptr, Ptr), (y, after_y): (Ptr, Ptr)) -> Result<bool> {
        let (a, b) = (self.cmp.a, self.cmp.b);
        let (ox, oy) = (a.obj(x)?, b.obj(y)?);
        if !ox.is_ctor() || !oy.is_ctor() || ox.num_objs() != 5 || oy.num_objs() != 5 {
            return Ok(self.cmp.same(x, y)? && self.code(after_x, after_y)?);
        }
        let Some(jp) = uniq_number(a, ox.field(0)?)? else {
            return self.no("join_point, check 1");
        };
        for k in [0, 1] {
            if !self.cmp.same(ox.field(k)?, oy.field(k)?)? {
                return self.no("join_point, check 2");
            }
        }
        self.jumps.insert(jp.clone(), vec![]);
        if !self.code(after_x, after_y)? {
            return Ok(false);
        }
        let jumps = self.jumps.remove(&jp).unwrap_or_default();
        if jumps.is_empty() {
            self.unused.push((x, y));
            return Ok(true);
        }
        let px: Vec<Ptr> = a.array(ox.field(2)?)?.collect();
        let py: Vec<Ptr> = b.array(oy.field(2)?)?.collect();
        let Some(pairs) = self.parameters(&px, &py, &jumps)? else {
            self.no("a join point's parameters")?;
            return self.inside(x);
        };
        self.done.insert(jp, pairs.clone());
        let (order_x, order_y): (Vec<usize>, Vec<usize>) = pairs.into_iter().unzip();
        if !self.arrow(ox.field(3)?, oy.field(3)?, &order_x, &order_y)?
            || !self.code(ox.field(4)?, oy.field(4)?)?
        {
            return self.inside(x);
        }
        Ok(true)
    }

    /// The join points that nothing jumps to, once all else is compared: no jump says which of their parameters is
    /// which, so the first use does. (Lean leaves some, never run, until its later passes: `emitLetDecl.emitReuse` of
    /// v4.33's library.)
    fn unused(&mut self) -> Result<bool> {
        let (a, b) = (self.cmp.a, self.cmp.b);
        while let Some((x, y)) = self.unused.pop() {
            let (ox, oy) = (a.obj(x)?, b.obj(y)?);
            let px: Vec<Ptr> = a.array(ox.field(2)?)?.collect();
            let py: Vec<Ptr> = b.array(oy.field(2)?)?.collect();
            if parameter_names(a, &px)? != parameter_names(b, &py)? {
                self.no("a join point's parameters")?;
                return self.inside(x);
            }
            if !self.code(ox.field(4)?, oy.field(4)?)? {
                return self.inside(x);
            }
            // (those that the body uses have their partners now, and any other goes to one of its type)
            let mut pairs: Vec<(usize, usize)> = vec![];
            for used in [true, false] {
                for (i, &p) in px.iter().enumerate() {
                    let p = a.obj(p)?;
                    let name =
                        |img: &Image, o: &crate::image::Obj<'_>| generated(img, o.field(0)?, false);
                    let of_p = name(a, &p)?.unwrap_or_default();
                    let uniq = self.cmp.uniq.as_ref().expect("a renaming");
                    if uniq.ab.contains_key(&of_p) != used || pairs.iter().any(|q| q.0 == i) {
                        continue;
                    }
                    for (j, &q) in py.iter().enumerate() {
                        let q = b.obj(q)?;
                        let of_q = name(b, &q)?.unwrap_or_default();
                        let uniq = self.cmp.uniq.as_ref().expect("a renaming");
                        let one = match used {
                            true => uniq.one(&of_p, &of_q),
                            false => !uniq.ba.contains_key(&of_q),
                        };
                        if one
                            && pairs.iter().all(|p| p.1 != j)
                            && p.scalars() == q.scalars()
                            && self.types(p.field(2)?, q.field(2)?)?
                        {
                            pairs.push((i, j));
                            break;
                        }
                    }
                }
            }
            let all = pairs.len() == px.len();
            for &(i, j) in &pairs {
                for k in [0, 2] {
                    if !self
                        .cmp
                        .same(a.obj(px[i])?.field(k)?, b.obj(py[j])?.field(k)?)?
                    {
                        return self.inside(x);
                    }
                }
            }
            // (another of these, inside this one's scope and so compared after it, may jump to it)
            if let Some(jp) = uniq_number(a, ox.field(0)?)? {
                self.done.insert(jp, pairs.clone());
            }
            let (order_x, order_y): (Vec<usize>, Vec<usize>) = pairs.into_iter().unzip();
            if !all || !self.arrow(ox.field(3)?, oy.field(3)?, &order_x, &order_y)? {
                return self.inside(x);
            }
        }
        Ok(true)
    }

    /// Which parameter of the one side's join point is which of the other's (`Param`: `fvarId binderName
    /// type`, and its borrow flag): the same type and flag, and every jump gives the two the same. Those of
    /// one side that no jump tells apart always hold the same, so that one name stands for them all
    /// ([`Uniq::stands_for`]). `None` when the two sides' parameters don't match so.
    fn parameters(
        &mut self,
        px: &[Ptr],
        py: &[Ptr],
        jumps: &[Jump],
    ) -> Result<Option<Vec<(usize, usize)>>> {
        let (a, b) = (self.cmp.a, self.cmp.b);
        let n = px.len();
        let counted = |(x, y): &Jump| x.len() == n && y.len() == n;
        if py.len() != n || !jumps.iter().all(counted) {
            return Ok(None);
        }
        if parameter_names(a, px)? != parameter_names(b, py)? {
            return Ok(None);
        }
        // Each of the reference's, with those of slean's that are given the same.
        let mut like: Vec<(Vec<usize>, Vec<usize>)> = vec![];
        for (i, &p) in px.iter().enumerate() {
            let mut same = vec![];
            for (j, &q) in py.iter().enumerate() {
                let (op, oq) = (a.obj(p)?, b.obj(q)?);
                if op.num_objs() == 3
                    && oq.num_objs() == 3
                    && op.scalars() == oq.scalars()
                    && self.arguments(jumps, i, j)?
                    && self.types(op.field(2)?, oq.field(2)?)?
                {
                    same.push(j);
                }
            }
            match like.iter_mut().find(|(_, js)| *js == same) {
                Some((is, _)) => is.push(i),
                None => like.push((vec![i], same)),
            }
        }
        if like.iter().any(|(is, js)| is.len() != js.len()) {
            return Ok(None);
        }
        for (is, js) in &like {
            for (side, ps, those) in [(0, px, is), (1, py, js)] {
                let img = if side == 0 { a } else { b };
                let mut of = Vec::with_capacity(those.len());
                for &k in those {
                    of.push(generated(img, img.obj(ps[k])?.field(0)?, false)?);
                }
                let mut of = of.into_iter();
                let uniq = self.cmp.uniq.as_mut().expect("a renaming");
                let first = of.next().flatten();
                for other in of.flatten() {
                    if let Some(first) = &first {
                        uniq.stands_for[side].insert(other, first.clone());
                    }
                }
            }
            let (x, y) = (a.obj(px[is[0]])?.field(0)?, b.obj(py[js[0]])?.field(0)?);
            if !self.cmp.same(x, y)? {
                return Ok(None);
            }
        }
        let pairs = like.into_iter().flat_map(|(is, js)| is.into_iter().zip(js));
        let pairs: Vec<(usize, usize)> = pairs.collect();
        // (a type may name another of the parameters: which one it is, is known only now)
        for &(i, j) in &pairs {
            let (x, y) = (a.obj(px[i])?.field(2)?, b.obj(py[j])?.field(2)?);
            if !self.cmp.same(x, y)? {
                return Ok(None);
            }
        }
        Ok(Some(pairs))
    }

    /// Whether every one of `jumps` gives the reference's parameter `i` what it gives slean's `j`. (`Arg`:
    /// `erased`, `fvar fvarId` or `type expr`.)
    fn arguments(&mut self, jumps: &[Jump], i: usize, j: usize) -> Result<bool> {
        const FVAR: u8 = 1;
        let (a, b) = (self.cmp.a, self.cmp.b);
        let variable = |img: &Image, p: Ptr| -> Result<Option<(String, Vec<u64>)>> {
            if p.is_scalar() || img.part_of(p.0).is_none() {
                return Ok(None);
            }
            let o = img.obj(p)?;
            match o.is_ctor() && o.tag() == FVAR && o.num_objs() == 1 {
                true => generated(img, o.field(0)?, false),
                false => Ok(None),
            }
        };
        for (x, y) in jumps {
            let same = match (variable(a, x[i])?, variable(b, y[j])?) {
                (Some(x), Some(y)) => self.cmp.uniq.as_ref().is_some_and(|u| u.one(&x, &y)),
                (None, None) => self.types(x[i], y[j])?,
                _ => false,
            };
            if !same {
                return Ok(false);
            }
        }
        Ok(true)
    }

    /// Whether two types may be the same: the renaming, and what is known by it, are left as they are.
    fn types(&mut self, x: Ptr, y: Ptr) -> Result<bool> {
        if self.plain(x)? {
            return self.cmp.same(x, y);
        }
        let (equal, uniq) = (FxHashSet::default(), self.cmp.uniq.clone());
        Cmp {
            a: self.cmp.a,
            b: self.cmp.b,
            equal,
            uniq,
            certificates: self.cmp.certificates.clone(),
        }
        .same(x, y)
    }

    /// Whether the reference's `x` holds no generated name, as most types: there is nothing to rename.
    fn plain(&mut self, x: Ptr) -> Result<bool> {
        let (a, mut met, mut todo) = (self.cmp.a, vec![], vec![x]);
        let mut plain = true;
        while let Some(p) = todo.pop() {
            if p.is_scalar() || a.part_of(p.0).is_none() {
                continue;
            }
            match self.plain.get(&p.0) {
                Some(true) => {}
                Some(false) => plain = false,
                None if generated(a, p, false)?.is_some() => plain = false,
                None => {
                    self.plain.insert(p.0, true);
                    met.push(p.0);
                    todo.extend(a.obj(p)?.children());
                }
            }
            if !plain {
                for p in &met {
                    self.plain.remove(p);
                }
                self.plain.insert(x.0, false);
                return Ok(false);
            }
        }
        Ok(true)
    }

    /// A join point's type, an arrow over its parameters in their order (`Expr.forallE`,
    /// constructor 7: `binderName binderType body`): its domains compared in the order taken for
    /// the parameters, then its result; not such an arrow, compared as it is.
    fn arrow(&mut self, tx: Ptr, ty: Ptr, order_x: &[usize], order_y: &[usize]) -> Result<bool> {
        const FORALL: u8 = 7;
        let peel = |img: &Image, mut t: Ptr, n: usize| -> Result<Option<(Vec<Ptr>, Ptr)>> {
            let mut domains = Vec::with_capacity(n);
            for _ in 0..n {
                if t.is_scalar() || img.part_of(t.0).is_none() {
                    return Ok(None);
                }
                let o = img.obj(t)?;
                if !o.is_ctor() || o.tag() != FORALL || o.num_objs() != 3 {
                    return Ok(None);
                }
                domains.push(o.field(1)?);
                t = o.field(2)?;
            }
            Ok(Some((domains, t)))
        };
        let (a, b) = (self.cmp.a, self.cmp.b);
        let (Some((dx, rx)), Some((dy, ry))) =
            (peel(a, tx, order_x.len())?, peel(b, ty, order_y.len())?)
        else {
            return self.cmp.same(tx, ty);
        };
        for (&i, &j) in order_x.iter().zip(order_y) {
            if !self.cmp.same(dx[i], dy[j])? {
                return self.no("arrow, check 1");
            }
        }
        self.cmp.same(rx, ry)
    }
}

/// The binder names of a join point's parameters: their stems and their numbers. They are numbered by position
/// (`_y.3`, `_y.4`, `val.5`, …: one counter, its numbers handed out after the order was taken), so a renaming that
/// swaps two parameters swaps their numbers too (Stage 4a, Dec 18: `_y.15` and `val.16` against `val.15` and `_y.16`
/// in Mathlib.Tactic.Translate.Reorder): each is a multiset.
fn parameter_names(img: &Image, ps: &[Ptr]) -> Result<(Vec<Name>, Vec<Name>)> {
    let (mut stems, mut numbers) = (vec![], vec![]);
    for &p in ps {
        let name = img.name(img.obj(p)?.field(1)?)?;
        match name.last() {
            Some(number @ (Part::Num(_) | Part::Big(_))) => {
                numbers.push(Name::ANONYMOUS.with(number));
                stems.push(name.prefix());
            }
            _ => stems.push(name),
        }
    }
    stems.sort();
    numbers.sort_unstable();
    Ok((stems, numbers))
}

/// The numbers of the name `_uniq.<N>` (or `_uniq.<N>.<M>…`, a child generator's: LCNF's fresh
/// variables are `_uniq.318.245`) at `p` in `img`, innermost last, else `None`: `Name.num` objects
/// of small numbers down to `Name.str .anonymous "_uniq"`.
fn uniq_number(img: &Image, p: Ptr) -> Result<Option<Vec<u64>>> {
    Ok(generated(img, p, false)?.map(|(_, numbers)| numbers))
}

/// A generated name at `p` in `img`: its prefix and numbers. `_uniq.<N>…` ([`uniq_number`]), and
/// with `wide` any `_<word>.<N>…` (the compiler's fresh binder names: `_jp.4137`, `_x.12`).
fn generated(img: &Image, p: Ptr, wide: bool) -> Result<Option<(String, Vec<u64>)>> {
    let inside = |q: Ptr| !q.is_scalar() && img.part_of(q.0).is_some();
    let mut numbers = Vec::new();
    let mut q = p;
    loop {
        if !inside(q) {
            return Ok(None);
        }
        let o = img.obj(q)?;
        if !o.is_ctor() || o.num_objs() != 2 {
            return Ok(None);
        }
        let (prefix, last) = (o.field(0)?, o.field(1)?);
        match o.tag() {
            2 => match last.unbox() {
                Some(n) => numbers.push(n),
                None => return Ok(None),
            },
            1 if !numbers.is_empty() && prefix == Ptr::boxed(0) && inside(last) => {
                let s = img.str(last)?;
                if !(s == "_uniq" || wide && s.len() > 1 && s.starts_with('_')) {
                    return Ok(None);
                }
                numbers.reverse();
                return Ok(Some((s.to_string(), numbers)));
            }
            _ => return Ok(None),
        }
        q = prefix;
    }
}

/// A renaming of `_uniq.<N>` names being built, both ways (each name of one side stands for one
/// name of the other).
#[derive(Clone, Default)]
struct Uniq {
    /// Whether the compiler's fresh binder names (`_jp.<N>`, `_x.<N>`, …) are renamed too, each
    /// prefix on its own (the specialization cache's keys hold them).
    wide: bool,
    /// Whether `PersistentHashMap`s compare as maps, and a term's or level's cached hash may differ
    /// where a renamed name below it explains it ([`MCTX_RENAMED`]).
    maps: bool,
    ab: FxHashMap<(String, Vec<u64>), (String, Vec<u64>)>,
    ba: FxHashMap<(String, Vec<u64>), (String, Vec<u64>)>,
    /// Each side's names that another of that side stands for, both always holding the same (a join
    /// point's parameters, [`Lcnf::parameters`]).
    stands_for: [FxHashMap<(String, Vec<u64>), (String, Vec<u64>)>; 2],
    /// With `maps`: the pairs compared that hold a name renamed to another number (the names
    /// themselves, and what holds them), which a differing cached hash needs below it.
    moved: FxHashSet<(u64, u64)>,
    /// With `maps`: each pair of objects compared, its pairs of children.
    kids: FxHashMap<(u64, u64), Vec<(u64, u64)>>,
}

impl Uniq {
    /// The name that stands for `n` of side `side`: itself, if no other does.
    fn of(&self, side: usize, n: (String, Vec<u64>)) -> (String, Vec<u64>) {
        self.stands_for[side].get(&n).cloned().unwrap_or(n)
    }

    /// Whether the renaming has the reference's `i` as slean's `j`.
    fn one(&self, i: &(String, Vec<u64>), j: &(String, Vec<u64>)) -> bool {
        let i = self.stands_for[0].get(i).unwrap_or(i);
        let j = self.stands_for[1].get(j).unwrap_or(j);
        self.ab.get(i) == Some(j)
    }
}

/// A pair of `PersistentHashMap`s met while comparing ([`Uniq::maps`]): each side's entries, and
/// whether its keys the renaming could not name yet were put back once already for the rest of the
/// comparison to name them.
struct MapPair {
    a: Vec<(Ptr, Ptr)>,
    b: Vec<(Ptr, Ptr)>,
    again: bool,
}

/// A map key, as maps are paired: a generated name ([`generated`]) through the renaming, any other
/// name as it is, a boxed scalar by its value (an Aesop forward rule's `Std.HashSet` of premise
/// indices, Mathlib.LinearAlgebra.FreeProduct.Basic's `default` rule set under Stage 4a).
#[derive(Clone, PartialEq, Eq, Hash)]
enum Key {
    Generated((String, Vec<u64>)),
    Named(Name),
    Scalar(u64),
}

fn key_of(img: &Image, k: Ptr, wide: bool) -> Result<Option<Key>> {
    if k.is_scalar() {
        return Ok(Some(Key::Scalar(k.0)));
    }
    if let Some(g) = generated(img, k, wide)? {
        return Ok(Some(Key::Generated(g)));
    }
    Ok(img.name(k).ok().map(Key::Named))
}

/// The entries of the `PersistentHashMap` (or `Std.HashMap`, below) at `p` (src/Lean/Data/PersistentHashMap.lean, Lean
/// v4.36.0: the map is its root `Node.entries`, an array of 32 entries, each `null` (boxed 2), a key
/// and its value (`entry`), or a child node (`ref`); a child `Node.collision` holds keys and values
/// side by side), else `None` when `p` is not one.
fn map_entries(img: &Image, p: Ptr) -> Result<Option<Vec<(Ptr, Ptr)>>> {
    let ctor = |q: Ptr| -> Result<Option<crate::image::Obj<'_>>> {
        if q.is_scalar() || img.part_of(q.0).is_none() {
            return Ok(None);
        }
        let o = img.obj(q)?;
        Ok((o.is_ctor() && o.scalars().is_empty()).then_some(o))
    };
    let mut out = vec![];
    let mut todo = vec![(p, true)];
    while let Some((q, root)) = todo.pop() {
        let Some(node) = ctor(q)? else {
            return Ok(None);
        };
        match (node.tag(), node.num_objs()) {
            (0, 1) => {
                let es = node.field(0)?;
                if es.is_scalar()
                    || img.part_of(es.0).is_none()
                    || img.obj(es)?.array_len().ok() != Some(32)
                {
                    return Ok(None);
                }
                for e in img.array(es)? {
                    if e == Ptr::boxed(2) {
                        continue;
                    }
                    let Some(entry) = ctor(e)? else {
                        return Ok(None);
                    };
                    match (entry.tag(), entry.num_objs()) {
                        (0, 2) => out.push((entry.field(0)?, entry.field(1)?)),
                        (1, 1) => todo.push((entry.field(0)?, false)),
                        _ => return Ok(None),
                    }
                }
            }
            (0, 2) if root => {
                // A `Std.HashMap`'s `Raw` (Std/Data/DHashMap/RawDef.lean: its `size` and its
                // `buckets`, a power-of-two array of `AssocList`s, `nil` boxed 0 and `cons key value
                // tail`), each bucket's entries in the order they were inserted, which a renaming
                // that reorders the insertions changes (Stage 4a, Dec 18: two `Nat` keys of one bucket
                // of Mathlib.LinearAlgebra.FreeProduct.Basic's `default` entry, 5 and 11, swapped).
                let (size, buckets) = (node.field(0)?, node.field(1)?);
                if !size.is_scalar() || buckets.is_scalar() || img.part_of(buckets.0).is_none() {
                    return Ok(None);
                }
                if !img
                    .obj(buckets)?
                    .array_len()
                    .is_ok_and(|n| n >= 8 && n.is_power_of_two())
                {
                    return Ok(None);
                }
                for bucket in img.array(buckets)? {
                    let mut cell = bucket;
                    while cell != Ptr::boxed(0) {
                        let Some(cons) = ctor(cell)? else {
                            return Ok(None);
                        };
                        if cons.tag() != 1 || cons.num_objs() != 3 {
                            return Ok(None);
                        }
                        out.push((cons.field(0)?, cons.field(1)?));
                        cell = cons.field(2)?;
                    }
                }
                if size.unbox() != Some(out.len() as u64) {
                    return Ok(None);
                }
            }
            (1, 2) if !root => {
                let ks: Vec<Ptr> = img.array(node.field(0)?)?.collect();
                let vs: Vec<Ptr> = img.array(node.field(1)?)?.collect();
                if ks.len() != vs.len() {
                    return Ok(None);
                }
                out.extend(ks.into_iter().zip(vs));
            }
            _ => return Ok(None),
        }
    }
    Ok(Some(out))
}

/// Structural equality of objects across two images, each pair of objects compared once.
struct Cmp<'a> {
    a: &'a Image,
    b: &'a Image,
    /// Pairs found equal, or being compared.
    equal: FxHashSet<(u64, u64)>,
    /// spec 001 DEC-9: with a renaming, two `_uniq.<N>` names are the same when the renaming maps
    /// one to the other (extending it when neither is mapped yet).
    uniq: Option<Uniq>,
    /// spec 028 DEC-9: the certificate literals that stand for each other.
    certificates: Certificates,
}

impl Cmp<'_> {
    fn all_same(&mut self, xs: &[Ptr], ys: &[Ptr]) -> Result<bool> {
        for (&x, &y) in xs.iter().zip(ys) {
            if !self.same(x, y)? {
                return Ok(false);
            }
        }
        Ok(true)
    }

    /// Whether `x` (of the first image) and `y` (of the second) are the same value: a scalar its
    /// word, an object outside its image (of an imported module, at that module's address) its
    /// address, an object of its image its kind, scalar data and children, compared in turn.
    fn same(&mut self, x: Ptr, y: Ptr) -> Result<bool> {
        let mut added = Vec::new();
        let r = self.same_in(x, y, &mut added);
        if !matches!(r, Ok(true)) {
            // The pairs met before a difference were not all compared to their leaves.
            for p in added {
                self.equal.remove(&p);
            }
        }
        r
    }

    fn same_in(&mut self, x: Ptr, y: Ptr, added: &mut Vec<(u64, u64)>) -> Result<bool> {
        let maps_on = self.uniq.as_ref().is_some_and(|u| u.maps);
        let start = added.len();
        let mut todo = vec![(x, y)];
        // spec 001 DEC-9 (`Uniq::maps`): the maps met, paired once the rest has named their keys,
        // and the term and level pairs whose cached hashes differ, each to be explained by a
        // renamed name below it.
        let mut maps: Vec<MapPair> = vec![];
        let mut hashes: Vec<(u64, u64)> = vec![];
        loop {
            while let Some((x, y)) = todo.pop() {
                if x.is_scalar() || y.is_scalar() {
                    if x != y {
                        return Ok(false);
                    }
                    continue;
                }
                let (inside_a, inside_b) =
                    (self.a.part_of(x.0).is_some(), self.b.part_of(y.0).is_some());
                if !inside_a || !inside_b {
                    if inside_a || inside_b || x != y {
                        return Ok(false);
                    }
                    continue;
                }
                if let Some(wide) = self.uniq.as_ref().map(|u| u.wide)
                    && let (Some(i), Some(j)) =
                        (generated(self.a, x, wide)?, generated(self.b, y, wide)?)
                {
                    if i.0 != j.0 {
                        return Ok(false);
                    }
                    let u = self.uniq.as_mut().expect("a renaming");
                    if u.maps && i != j {
                        u.moved.insert((x.0, y.0));
                    }
                    let (i, j) = (u.of(0, i), u.of(1, j));
                    match (u.ab.get(&i), u.ba.get(&j)) {
                        (None, None) => {
                            u.ab.insert(i.clone(), j.clone());
                            u.ba.insert(j, i);
                        }
                        (Some(j2), Some(i2)) if *j2 == j && *i2 == i => {}
                        _ => return Ok(false),
                    }
                    continue;
                }
                if !self.equal.insert((x.0, y.0)) {
                    continue;
                }
                added.push((x.0, y.0));
                if maps_on
                    && let (Some(ea), Some(eb)) = (map_entries(self.a, x)?, map_entries(self.b, y)?)
                {
                    if ea.len() != eb.len() {
                        return Ok(false);
                    }
                    maps.push(MapPair {
                        a: ea,
                        b: eb,
                        again: false,
                    });
                    continue;
                }
                let (ox, oy) = (self.a.obj(x)?, self.b.obj(y)?);
                if ox.tag() != oy.tag() || ox.other() != oy.other() {
                    return Ok(false);
                }
                let same_data = if ox.is_ctor() {
                    let (sx, sy) = (ox.scalars(), oy.scalars());
                    if ox.num_objs() != oy.num_objs() || sx.len() != sy.len() {
                        false
                    } else if sx == sy {
                        true
                    } else if maps_on && sx.len() >= 8 && sx[8..] == sy[8..] {
                        // A cached hash in the first scalar word (an `Expr`'s or `Level`'s `Data`,
                        // whose other bits follow its structure; Aesop's `RuleName.hash`), to be
                        // explained by a renamed name below it.

                        hashes.push((x.0, y.0));
                        true
                    } else {
                        false
                    }
                } else if let (Ok(sx), Ok(sy)) = (ox.str(), oy.str()) {
                    sx == sy
                        || self
                            .certificates
                            .iter()
                            .any(|(a, b)| a.as_str() == sx && b.as_str() == sy)
                } else if let (Ok(sx), Ok(sy)) = (ox.sarray(), oy.sarray()) {
                    sx == sy
                } else if let (Ok(mx), Ok(my)) = (ox.mpz_limbs(), oy.mpz_limbs()) {
                    mx == my
                } else {
                    // An array, or a runtime object compared by its children.
                    ox.array_len().ok() == oy.array_len().ok()
                };
                let (cx, cy) = (ox.children(), oy.children());
                if !same_data || cx.len() != cy.len() {
                    return Ok(false);
                }
                if maps_on {
                    let kids = cx.iter().zip(&cy).map(|(a, b)| (a.0, b.0)).collect();
                    self.uniq
                        .as_mut()
                        .expect("a renaming")
                        .kids
                        .insert((x.0, y.0), kids);
                }
                todo.extend(cx.into_iter().zip(cy));
            }
            let Some(m) = maps.pop() else {
                break;
            };
            if !self.pair_map(m, &mut maps, &mut todo)? {
                return Ok(false);
            }
        }
        Ok(!maps_on || self.hashes_explained(&added[start..], &hashes))
    }

    /// spec 001 DEC-9: pairs a map's entries by key, pushing each pair of keys and of values to
    /// `todo`: a generated key with the entry of the name the renaming maps it to, any other key
    /// with the entry of the same name. Keys the renaming does not name yet are put back once for
    /// the rest of the comparison to name them, then each is tried against the entries left (the
    /// first whose key and value compare equal).
    fn pair_map(
        &mut self,
        m: MapPair,
        maps: &mut Vec<MapPair>,
        todo: &mut Vec<(Ptr, Ptr)>,
    ) -> Result<bool> {
        let wide = self.uniq.as_ref().is_some_and(|u| u.wide);
        let mut index = FxHashMap::default();
        for (j, &(k, _)) in m.b.iter().enumerate() {
            let Some(key) = key_of(self.b, k, wide)? else {
                return Ok(false);
            };
            if index.insert(key, j).is_some() {
                return Ok(false);
            }
        }
        let mut used = vec![false; m.b.len()];
        let mut open = vec![];
        for &(ka, va) in &m.a {
            let Some(key) = key_of(self.a, ka, wide)? else {
                return Ok(false);
            };
            let key = match key {
                Key::Generated(g) => match self.uniq.as_ref().and_then(|u| u.ab.get(&g)) {
                    Some(to) => Key::Generated(to.clone()),
                    None => {
                        open.push((ka, va));
                        continue;
                    }
                },
                named => named,
            };
            match index.get(&key) {
                Some(&j) if !used[j] => {
                    used[j] = true;
                    todo.push((ka, m.b[j].0));
                    todo.push((va, m.b[j].1));
                }
                _ => return Ok(false),
            }
        }
        if open.is_empty() {
            return Ok(true);
        }
        let rest: Vec<(Ptr, Ptr)> =
            m.b.iter()
                .zip(&used)
                .filter(|&(_, &u)| !u)
                .map(|(&e, _)| e)
                .collect();
        if !m.again {
            maps.insert(
                0,
                MapPair {
                    a: open,
                    b: rest,
                    again: true,
                },
            );
            return Ok(true);
        }
        let mut rest: Vec<Option<(Ptr, Ptr)>> = rest.into_iter().map(Some).collect();
        'keys: for (ka, va) in open {
            for slot in &mut rest {
                let Some((kb, vb)) = *slot else {
                    continue;
                };
                let saved = self.uniq.clone();
                if self.same(ka, kb)? && self.same(va, vb)? {
                    *slot = None;
                    continue 'keys;
                }
                self.uniq = saved;
            }
            return Ok(false);
        }
        Ok(true)
    }

    /// spec 001 DEC-9: whether each of `hashes` (pairs of terms or levels whose cached hashes
    /// differ) holds a name renamed to another number below it, found over the pairs `visited`
    /// (the comparison's, children after their parents) to a fixed point.
    fn hashes_explained(&mut self, visited: &[(u64, u64)], hashes: &[(u64, u64)]) -> bool {
        let u = self.uniq.as_mut().expect("a renaming");
        let (moved, kids) = (&mut u.moved, &u.kids);
        loop {
            let mut changed = false;
            for p in visited.iter().rev() {
                if !moved.contains(p)
                    && kids
                        .get(p)
                        .is_some_and(|ks| ks.iter().any(|k| moved.contains(k)))
                {
                    moved.insert(*p);
                    changed = true;
                }
            }
            if !changed {
                break;
            }
        }
        hashes.iter().all(|p| moved.contains(p))
    }
}

/// Whether `b` can be part of a name (`[A-Za-z0-9_]`).
fn is_word(b: u8) -> bool {
    b.is_ascii_alphanumeric() || b == b'_'
}

/// spec 001 FR1, DEC-9: each side's `?m.<N>`, `?u.<N>`, `_uniq.<N>` and `_fvar.<N>` (the IDs
/// Lean's name generator mints) renumbered by first appearance, each kind on its own from 1:
/// texts that differ only in the generated counters' values read the same, while two IDs merged
/// into one, or one split into two, still differ. A `_fvar.` right after a letter, digit or `_` is
/// part of another name and stays; `_uniq.` is renumbered there too (a completion item names a
/// free variable `f_uniq.52`: its user name glued to its unique name). The oracle compares outputs
/// through it, and `#guard_msgs` its docstring with the messages.
pub fn alpha_ids(text: &str) -> String {
    let b = text.as_bytes();
    let mut maps: [std::collections::HashMap<&str, usize>; 4] = Default::default();
    let mut out = String::with_capacity(text.len());
    let (mut i, mut last) = (0, 0);
    while i < b.len() {
        let boundary = i == 0 || !is_word(b[i - 1]);
        let prefix = if b[i..].starts_with(b"?m.") {
            Some((0, 3))
        } else if b[i..].starts_with(b"?u.") {
            Some((1, 3))
        } else if b[i..].starts_with(b"_uniq.") {
            Some((2, 6))
        } else if boundary && b[i..].starts_with(b"_fvar.") {
            Some((3, 6))
        } else {
            None
        };
        let Some((kind, len)) = prefix else {
            i += 1;
            continue;
        };
        let start = i + len;
        let mut j = start;
        while j < b.len() && b[j].is_ascii_digit() {
            j += 1;
        }
        if j == start {
            i += 1;
            continue;
        }
        let next = maps[kind].len() + 1;
        let n = *maps[kind].entry(&text[start..j]).or_insert(next);
        out.push_str(&text[last..start]);
        out.push_str(&n.to_string());
        (i, last) = (j, j);
    }
    out.push_str(&text[last..]);
    out
}

/// spec 001 FR1, DEC-9: two texts are the same up to [`alpha_ids`].
pub fn same_up_to_ids(a: &str, b: &str) -> bool {
    a == b || alpha_ids(a) == alpha_ids(b)
}

/// spec 001 DEC-9: whether `haystack` holds `needle` up to a consistent renaming of the generated
/// IDs: a part of `haystack` that is `needle` once each of `needle`'s IDs is mapped to one of the
/// same kind, two IDs never to one (`#guard_msgs (substring := true)`).
pub fn contains_up_to_ids(haystack: &str, needle: &str) -> bool {
    if haystack.contains(needle) {
        return true;
    }
    let renamed = alpha_ids(needle);
    // The IDs' numbers, each at most 20 digits long: a match is at most this much longer.
    let ids = renamed
        .as_bytes()
        .windows(2)
        .filter(|w| w[0] == b'.' && w[1].is_ascii_digit())
        .count();
    if renamed == needle && ids == 0 {
        return false;
    }
    // Where `needle`'s first ID's number starts: the text before it must be in `haystack` as is.
    let head = renamed
        .as_bytes()
        .windows(2)
        .position(|w| w[0] == b'.' && w[1].is_ascii_digit())
        .map_or(renamed.len(), |p| p + 1);
    let head = &renamed[..head];
    haystack.match_indices(head).any(|(p, _)| {
        let mut end = (p + needle.len() + 20 * ids + 1).min(haystack.len());
        while !haystack.is_char_boundary(end) {
            end -= 1;
        }
        alpha_ids(&haystack[p..end]).starts_with(&renamed)
    })
}

#[cfg(test)]
mod tests {
    use super::*;
    use slean_base::names::{self, Part};
    use slean_base::sync::atomic::{AtomicUsize, Ordering};
    use std::path::PathBuf;

    /// tests/data/equiv: Equiv.lean.txt (lean-bench core/omega's `disj`, its hypotheses named so the
    /// unused-variables linter is quiet, and `def d : Nat := 1`) compiled by Lean v4.36.0
    /// (stock.olean) and by slean with omega's case-split pruning (spec 001 DEC-7, since deleted),
    /// whose pruned proof uses fewer hypotheses (slean.olean: `disj._proof_1_1` has fewer binders); def2.olean is Lean's for the same
    /// file with `d := 2`.
    /// spec 028 DEC-9: a `bv_decide` certificate whose literal differs, all else the reference's,
    /// is an explained difference (tests/data/equiv/Cert.lean.txt); any other change in the same
    /// module, or a certificate whose type differs, is still a difference.
    #[test]
    fn certificate_literals_are_explained_differences() {
        let (a, b) = (open("cert_a.olean"), open("cert_b.olean"));
        let e = equivalent(&a, &b).unwrap();
        assert_eq!(e.certificates_differ, [name!("t._cert_def_1_2").into()]);
        assert!(e.explained().unwrap().contains("t._cert_def_1_2"));
        assert_eq!(equivalent(&a, &a).unwrap().explained(), None);
        for other in ["cert_other.olean", "cert_both.olean"] {
            let err = equivalent(&a, &open(other)).unwrap_err().to_string();
            assert!(err.contains("declaration t"), "{other}: {err}");
        }
        let err = equivalent(&a, &open("cert_type.olean"))
            .unwrap_err()
            .to_string();
        assert!(err.contains("the modules differ"), "{err}");
        let is = |name: names::NameLit| is_certificate(&name.into());
        assert!(is(name!("incRefHugeMt_spec._cert_def_1_74")));
        assert!(!is(name!("t._cert_def_x")) && !is(name!("t._cert_def_")));
    }

    fn open(name: &str) -> Image {
        let p = PathBuf::from(env!("CARGO_MANIFEST_DIR"))
            .join("tests/data/equiv")
            .join(name);
        let mut bytes = std::fs::read(&p).unwrap();
        // (every branch's tests read them, as files of its own release: spec 017 FR2)
        bytes[40..80].copy_from_slice(slean_base::lean_release::GITHASH.as_bytes());
        // Those of Lean v4.36.0 in v4.37's format: the data's length before it, two empty tables after it. The data is
        // where it was in memory, 8 bytes further into a file whose base is 8 less.
        if bytes[5] == 2 {
            bytes[5] = 4;
            let base = u64::from_le_bytes(bytes[80..88].try_into().unwrap()) - 8;
            bytes[80..88].copy_from_slice(&base.to_le_bytes());
            let len = (bytes.len() - 88) as u64;
            bytes.splice(88..88, len.to_le_bytes());
            bytes.extend([0; 8]);
        }
        Image::from_parts(vec![crate::image::Part::from_vec(p, bytes).unwrap()]).unwrap()
    }

    /// The `_uniq.<N>` names reachable from [`UNIQ_RENAMED`]'s entries in `img`: (extension, entry
    /// index, the name object, `N`).
    fn uniq_names(img: &Image) -> Vec<(Name, usize, Ptr, Vec<u64>)> {
        let m = ModuleData::read(img, img.root()).unwrap();
        let mut out = Vec::new();
        for &(n, e) in &m.entries {
            let ext = img.name(n).unwrap();
            if !is_uniq_renamed(&ext) {
                continue;
            }
            for (i, entry) in img.array(e).unwrap().enumerate() {
                let (mut todo, mut seen) = (vec![entry], FxHashSet::default());
                while let Some(p) = todo.pop() {
                    if p.is_scalar() || img.part_of(p.0).is_none() || !seen.insert(p.0) {
                        continue;
                    }
                    if let Some(k) = uniq_number(img, p).unwrap() {
                        out.push((ext.clone(), i, p, k));
                        continue;
                    }
                    todo.extend(img.obj(p).unwrap().children());
                }
            }
        }
        out
    }

    fn is_uniq_renamed(ext: &Name) -> bool {
        UNIQ_RENAMED.iter().any(|(lit, _)| lit.is(ext.parts()))
    }

    /// `uniq.olean` with each listed `_uniq` name object's number replaced (its `Nat` field: the
    /// object's second word after its header).
    fn renumbered(img: &Image, renames: &[(Ptr, u64)]) -> Image {
        let part = &img.parts()[0];
        let mut bytes = part.bytes().to_vec();
        for &(p, k) in renames {
            let at = (p.0 - part.base()) as usize + 16;
            bytes[at..at + 8].copy_from_slice(&Ptr::boxed(k).0.to_le_bytes());
        }
        Image::from_parts(vec![
            crate::image::Part::from_vec(PathBuf::from("renumbered.olean"), bytes).unwrap(),
        ])
        .unwrap()
    }

    /// spec 001 DEC-9: a module whose compiled declarations' free variables (`_uniq.<N>` in
    /// baseExt, monoExt and impureSigExt, tests/data/equiv/Uniq.lean.txt compiled by Lean v4.36.0)
    /// are renumbered consistently is the reference's module; one where two of a declaration's free
    /// variables become one is not (positive control).
    #[test]
    fn compiled_declarations_compare_up_to_renumbered_free_variables() {
        let stock = open("uniq.olean");
        let names = uniq_names(&stock);
        assert!(names.len() >= 3, "{names:?}");
        let last = |k: &[u64]| *k.last().expect("a number");
        let shifted: Vec<(Ptr, u64)> = names
            .iter()
            .map(|(_, _, p, k)| (*p, last(k) + 1000))
            .collect();
        let e = equivalent(&stock, &renumbered(&stock, &shifted)).unwrap();
        assert!(!e.uniq_renamed.is_empty(), "{e:?}");
        assert!(e.uniq_renamed.iter().all(is_uniq_renamed), "{e:?}");
        assert_eq!(equivalent(&stock, &stock).unwrap(), Equivalence::default());
        // Two distinct free variables of one entry made one: no renaming maps them.
        let (ext, i, p, _) = names[0].clone();
        let k0 = names[0].3.clone();
        let other = names
            .iter()
            .find(|(x, j, q, k)| {
                *x == ext
                    && *j == i
                    && *q != p
                    && *k != k0
                    && k[..k.len() - 1] == k0[..k0.len() - 1]
            })
            .expect("an entry with two free variables");
        let err = equivalent(&stock, &renumbered(&stock, &[(p, last(&other.3))]))
            .unwrap_err()
            .to_string();
        assert!(err.contains(&format!("the entries of {ext}")), "{err}");
    }

    /// The ctor objects reachable from `p` in `img`.
    fn reachable(img: &Image, p: Ptr) -> Vec<Ptr> {
        let (mut todo, mut seen, mut out) = (vec![p], FxHashSet::default(), Vec::new());
        while let Some(q) = todo.pop() {
            if q.is_scalar() || img.part_of(q.0).is_none() || !seen.insert(q.0) {
                continue;
            }
            let o = img.obj(q).unwrap();
            if o.is_ctor() {
                out.push(q);
            }
            todo.extend(o.children());
        }
        out
    }

    /// How [`jp_swapped`] changes `pick`'s join point.
    #[derive(Clone, Copy, PartialEq)]
    enum Swap {
        /// Its first two parameters' roles: variables, types and borrow flags (names by position).
        Roles,
        /// The same with their names (a variable's own name goes with it).
        RolesAndNames,
        /// Its jumps' arguments alone.
        JumpsOnly,
        /// [`Swap::Roles`] with the first parameter renamed (its name made its variable's).
        Renamed,
    }

    /// `pick`'s join point (Uniq.lean.txt) in each LCNF entry of `img`, changed as `how` says: a
    /// renumbering swaps its first two parameters' roles, its arrow type's first two domains, and
    /// every jump to it passes its first two arguments the other way round.
    fn jp_swapped(img: &Image, how: Swap) -> Image {
        let part = &img.parts()[0];
        let mut bytes = part.bytes().to_vec();
        let at = |p: Ptr| (p.0 - part.base()) as usize;
        let mut done = FxHashSet::default();
        let mut swap = |bytes: &mut Vec<u8>, x: usize, y: usize, n: usize| {
            if done.insert((x, y)) {
                for k in 0..n {
                    bytes.swap(x + k, y + k);
                }
            }
        };
        let m = ModuleData::read(img, img.root()).unwrap();
        let mut found = 0;
        for &(n, e) in &m.entries {
            if !img
                .name_string(n)
                .unwrap()
                .starts_with("Lean.Compiler.LCNF.")
                || img.name_string(n).unwrap().ends_with("SigExt")
            {
                continue;
            }
            for d in img.array(e).unwrap() {
                let sig = img.obj(img.obj(d).unwrap().field(0).unwrap()).unwrap();
                if img.name_string(sig.field(0).unwrap()).unwrap() != "pick" {
                    continue;
                }
                let objs = reachable(img, d);
                let jp = objs
                    .iter()
                    .map(|&p| img.obj(p).unwrap())
                    .find(|o| {
                        o.tag() == CODE_JP
                            && o.num_objs() == 2
                            && img
                                .obj(o.field(0).unwrap())
                                .is_ok_and(|f| f.is_ctor() && f.num_objs() == 5)
                    })
                    .expect("pick's join point");
                let fd = img.obj(jp.field(0).unwrap()).unwrap();
                let key = uniq_number(img, fd.field(0).unwrap()).unwrap().unwrap();
                let ps: Vec<Ptr> = img.array(fd.field(2).unwrap()).unwrap().collect();
                assert!(ps.len() >= 2);
                found += 1;
                if how != Swap::JumpsOnly {
                    let (p0, p1) = (at(ps[0]), at(ps[1]));
                    swap(&mut bytes, p0 + 8, p1 + 8, 8); // fvarId
                    if how == Swap::RolesAndNames {
                        swap(&mut bytes, p0 + 16, p1 + 16, 8); // binderName
                    }
                    if how == Swap::Renamed {
                        let fvar = img.obj(ps[0]).unwrap().field(0).unwrap();
                        bytes[p0 + 16..p0 + 24].copy_from_slice(&fvar.0.to_le_bytes());
                    }
                    swap(&mut bytes, p0 + 24, p1 + 24, 8); // type
                    swap(&mut bytes, p0 + 32, p1 + 32, 8); // borrow and padding
                    let f0 = img.obj(fd.field(3).unwrap()).unwrap();
                    let f1 = img.obj(f0.field(2).unwrap()).unwrap();
                    assert_eq!((f0.tag(), f1.tag()), (7, 7), "an arrow");
                    swap(
                        &mut bytes,
                        at(fd.field(3).unwrap()) + 16,
                        at(f0.field(2).unwrap()) + 16,
                        8,
                    );
                    let _ = f1;
                }
                for &p in &objs {
                    let o = img.obj(p).unwrap();
                    if o.tag() == CODE_JMP
                        && o.num_objs() == 2
                        && uniq_number(img, o.field(0).unwrap()).unwrap().as_ref() == Some(&key)
                    {
                        let args = at(o.field(1).unwrap());
                        swap(&mut bytes, args + 24, args + 32, 8);
                    }
                }
            }
        }
        assert!(found >= 2, "pick in baseExt and monoExt");
        Image::from_parts(vec![
            crate::image::Part::from_vec(PathBuf::from("swapped.olean"), bytes).unwrap(),
        ])
        .unwrap()
    }

    /// spec 001 DEC-9: a join point whose parameters' roles are permuted (as Lean orders them by
    /// their free variables' names, hash first, so that a renumbering reorders them), with its
    /// type's domains and its jumps' arguments to match, is the same compiled declaration, its
    /// fresh names by position or its variables' names going with them (tests/pkg/homo); the jumps'
    /// arguments alone permuted are not, nor is a parameter renamed (positive controls).
    #[test]
    fn join_points_compare_up_to_their_parameters_order() {
        let stock = open("uniq.olean");
        for how in [Swap::Roles, Swap::RolesAndNames] {
            let e = equivalent(&stock, &jp_swapped(&stock, how)).unwrap();
            let mono = name!("Lean.Compiler.LCNF.monoExt").into();
            assert!(e.uniq_renamed.contains(&mono), "{e:?}");
        }
        for how in [Swap::JumpsOnly, Swap::Renamed] {
            let err = equivalent(&stock, &jp_swapped(&stock, how))
                .unwrap_err()
                .to_string();
            assert!(err.contains("the entries of Lean.Compiler.LCNF."), "{err}");
        }
    }

    /// spec 001 DEC-9: the compiler's fresh binder names (`_y.<N>`, `_jp.<N>`) are generated names
    /// only where the renaming is wide (the specialization cache's keys); `_uniq.<N>` always is.
    #[test]
    fn fresh_binder_names_are_renamed_only_where_wide() {
        let stock = open("uniq.olean");
        let objs = reachable(&stock, stock.root());
        // A fresh binder name (`_x.3`, `_y.4`: one word after `_`, one number) and a `_uniq.<N>`.
        let fresh = |s: &str| {
            s.split_once('.').is_some_and(|(w, n)| {
                w.len() > 1
                    && w != "_uniq"
                    && w.starts_with('_')
                    && w[1..].bytes().all(|c| c.is_ascii_alphabetic())
                    && !n.is_empty()
                    && n.bytes().all(|c| c.is_ascii_digit())
            })
        };
        let name = |want: &dyn Fn(&str) -> bool| {
            objs.iter()
                .copied()
                .find(|&p| stock.name_string(p).is_ok_and(|s| want(&s)))
                .expect("a name")
        };
        let (y, u) = (name(&fresh), name(&|s: &str| s.starts_with("_uniq.")));
        let word = stock.name_string(y).unwrap();
        let word = word.split('.').next().unwrap();
        assert!(
            matches!(generated(&stock, y, true).unwrap(), Some((p, n)) if p == word && n.len() == 1)
        );
        assert_eq!(generated(&stock, y, false).unwrap(), None);
        assert!(generated(&stock, u, false).unwrap().is_some());
    }

    /// spec 001 DEC-9: IR declarations kept in an `.olean` (`Lean.IR.declMapExt`, Uniq.lean.txt
    /// being without the module system) that differ are the reference's only when the caller's IR
    /// comparison says so (slean-oracle's `ir_equiv`); without it they differ (positive control).
    #[test]
    fn ir_declarations_in_a_module_file_go_to_the_callers_comparison() {
        let stock = open("uniq.olean");
        let m = ModuleData::read(&stock, stock.root()).unwrap();
        let (_, decls) = *m
            .entries
            .iter()
            .find(|&&(n, _)| stock.name_is(n, IR_DECLS).unwrap())
            .expect("IR declarations");
        // A boxed number in an IR declaration (a variable's index) changed.
        let part = &stock.parts()[0];
        let field = reachable(&stock, decls)
            .into_iter()
            .find_map(|p| {
                let o = stock.obj(p).unwrap();
                (0..o.num_objs()).find_map(|i| {
                    let f = o.field(i).unwrap();
                    f.unbox()
                        .filter(|&n| n > 0)
                        .map(|n| ((p.0 - part.base()) as usize + 8 + 8 * i, n))
                })
            })
            .expect("a boxed number");
        let mut bytes = part.bytes().to_vec();
        bytes[field.0..field.0 + 8].copy_from_slice(&Ptr::boxed(field.1 + 100).0.to_le_bytes());
        let changed = Image::from_parts(vec![
            crate::image::Part::from_vec(PathBuf::from("ir.olean"), bytes).unwrap(),
        ])
        .unwrap();
        let err = equivalent(&stock, &changed).unwrap_err().to_string();
        assert!(err.contains("the entries of Lean.IR.declMapExt"), "{err}");
        let e = equivalent_with(&stock, &changed, &|_, _| true).unwrap();
        assert_eq!(e.uniq_renamed, [IR_DECLS.into()]);
    }

    /// spec 001 DEC-7: a module whose only difference is a theorem's proof is the reference's
    /// module (FR3 under DEC-7); a different definition value is not (positive control).
    #[test]
    fn modules_differing_only_in_proofs_are_equivalent() {
        let stock = open("stock.olean");
        let e = equivalent(&stock, &open("slean.olean")).unwrap();
        assert_eq!(e.auxiliaries_differ, [name!("disj._proof_1_1").into()]);
        assert!(
            e.proofs_differ.contains(&name!("disj._proof_1_1").into()),
            "{e:?}"
        );
        assert_eq!(
            equivalent(&stock, &open("stock.olean")).unwrap(),
            Equivalence::default()
        );
        let err = equivalent(&stock, &open("def2.olean"))
            .unwrap_err()
            .to_string();
        assert!(err.contains("declaration d"), "{err}");
    }

    /// spec 040 FR88: other names of helper functions hide no other difference of a module: a declaration that differs too is
    /// named instead of them, and the extensions whose entries differ are named with them.
    #[test]
    fn other_helpers_hide_no_other_difference() {
        let other_helper = |img: Image| {
            let mut bytes = img.parts()[0].bytes().to_vec();
            let at: Vec<usize> = bytes
                .windows(7)
                .enumerate()
                .filter(|(_, w)| w == b"_boxed\0")
                .map(|(i, _)| i)
                .collect();
            assert!(!at.is_empty());
            for i in at {
                bytes[i + 5] = b'e';
            }
            let part = crate::image::Part::from_vec(PathBuf::from("other.olean"), bytes);
            Image::from_parts(vec![part.unwrap()]).unwrap()
        };
        let said = |name: &str| {
            let r = equivalent(&open("recdef.olean"), &other_helper(open(name)));
            r.unwrap_err().to_string()
        };
        let names = "their auxiliary names (only in the reference: dbl._boxed; only here: dbl._boxee), and the entries of ";
        let alone = said("recdef.olean");
        assert!(
            alone.contains(names) && alone.contains("Lean.IR.declMapExt"),
            "{alone}"
        );
        assert!(said("recdef2.olean").contains("declaration dbl"));
    }

    /// spec 001 DEC-7: a theorem's `_f` (the functional structural recursion compiles it to, a
    /// definition holding the proof) is part of its proof: the same theorem proved otherwise is the
    /// reference's module, `cosLe._f` among the proofs that differ; a recursive
    /// definition's `_f` with another value is not (positive control).
    #[test]
    fn a_theorems_functional_is_part_of_its_proof() {
        let e = equivalent(&open("functional.olean"), &open("functional2.olean")).unwrap();
        assert!(e.proofs_differ.contains(&name!("cosLe._f").into()), "{e:?}");
        let err = equivalent(&open("recdef.olean"), &open("recdef2.olean"))
            .unwrap_err()
            .to_string();
        assert!(err.contains("declaration dbl"), "{err}");
    }

    /// The module `M` of this text, as stock Lean compiles it.
    fn compiled(text: &str) -> Image {
        static HOW_MANY: AtomicUsize = AtomicUsize::new(0);
        let stock = slean_test_env::stock_toolchain().unwrap_or_else(|e| panic!("{e}"));
        let one = HOW_MANY.fetch_add(1, Ordering::Relaxed);
        let dir = std::env::temp_dir().join(format!("slean-equiv-{}-{one}", std::process::id()));
        std::fs::create_dir_all(&dir).unwrap();
        std::fs::write(dir.join("M.lean"), text).unwrap();
        let mut lean = std::process::Command::new(stock.join("bin/lean"));
        lean.args(["-o", "M.olean", "M.lean"]).current_dir(&dir);
        assert!(lean.status().unwrap().success(), "{text}");
        let image = Image::open_module(&dir.join("M.olean")).unwrap();
        let _ = std::fs::remove_dir_all(&dir);
        image
    }

    /// spec 002 FR45, spec 001 DEC-7: what may differ is a theorem's own by the parts of its name. The definition `«A.B»._f` is
    /// not the theorem `A.B`'s, and the axiom `«A.x»` is not `A.x`, though each two have one text without quotes.
    #[test]
    fn what_a_theorem_may_differ_in_is_its_own() {
        let module = |axiom: &str, theorem: &str, value: u32| {
            // (every declaration is at one place in each)
            compiled(&format!(
                "axiom A.x : 1 = 1\naxiom «A.x» : 1 = 1\ntheorem t : 1 = 1 := ({axiom:5})\n\
                 theorem {theorem} : True := trivial\nnoncomputable def «A.B»._f : Nat := {value}\n"
            ))
        };
        let refused = |a: &Image, b: &Image| equivalent(a, b).unwrap_err().to_string();
        let one = module("A.x", "A.B", 1);
        let why = refused(&one, &module("«A.x»", "A.B", 1));
        assert!(why.contains("the entries of exportedAxiomsExt"), "{why}");
        let why = refused(&one, &module("A.x", "A.B", 2));
        assert!(why.contains("declaration «A.B»._f"), "{why}");
        let its = [1, 2].map(|value| module("A.x", "«A.B»", value));
        let its = equivalent(&its[0], &its[1]).unwrap().proofs_differ;
        let functional: Name = [Part::Str("A.B"), Part::Str("_f")].into_iter().collect();
        assert_eq!(its, [functional]);
    }

    /// spec 014 FR112: what the reference says of a constant that the module hasn't, or has as another kind, may be missing, and nothing else: not what's so of one, nor may there be more,
    /// or something else of one.
    #[test]
    fn what_isnt_so_of_a_modules_constants_may_be_missing() {
        // (each list is written by hand: as the reference has it, and as it's compared with that)
        let with = |says: &str| {
            compiled(&format!(
                "import Lean\naxiom one : True\ntheorem two : True := trivial\ndef three := 3\nopen Lean in\nrun_meta do\n  \
                 let of (n : Name) (k : ConstantKind) : EnvExtensionEntry := unsafe unsafeCast (n, k)\n  \
                 let its : Array EnvExtensionEntry := #[{says}]\n  \
                 let all : OLeanEntries (Array EnvExtensionEntry) := {{ exported := its, server := its, «private» := its }}\n  \
                 persistentEnvExtensionsRef.modify (·.map fun e => if e.name.toString.endsWith \"privateConstKindsExt\" then {{ e with exportEntriesFn := fun _ _ => all }} else e)\n"
            ))
        };
        let two = "of `two .thm";
        let three = "of `three .defn";
        let wrong = "of `one .thm";
        let nobody = "of `nobody .thm";
        let reference = with(&[nobody, two, wrong, three].join(", "));
        let not_said = |says: &[&str]| {
            let its = equivalent(&reference, &with(&says.join(", ")));
            its.map(|e| {
                e.not_declared
                    .iter()
                    .map(Name::to_string)
                    .collect::<Vec<_>>()
            })
            .map_err(|e| e.to_string())
        };
        assert_eq!(not_said(&[nobody, two, wrong, three]), Ok(vec![]));
        assert_eq!(
            not_said(&[two, three]),
            Ok(vec!["nobody".into(), "one".into()])
        );
        for other in [
            &[two][..],
            &[three],
            &[three, two],
            &[two, three, "of `four .thm"],
            &[two, two, three],
            &["of `two .axiom", three],
            &[nobody, two, three],
        ] {
            let why = not_said(other).expect_err("another list");
            assert!(why.contains("the entries of privateConstKindsExt"), "{why}");
        }
    }

    /// spec 001 DEC-9: a text holds another up to the generated IDs' numbers (`#guard_msgs`'s
    /// substring mode): `?m.5 = ?m.6` is in `x ?m.12 = ?m.13 y`, while a renaming that merges two
    /// of its IDs, splits one, or crosses kinds is not one (positive controls).
    #[test]
    fn texts_hold_each_other_up_to_generated_ids() {
        use super::{alpha_ids, contains_up_to_ids, same_up_to_ids};
        assert!(contains_up_to_ids("x ?m.12 = ?m.13 y", "?m.5 = ?m.6"));
        assert!(contains_up_to_ids("a ?m.3 b ?m.12 = ?m.12", "?m.5 = ?m.5"));
        assert!(contains_up_to_ids("plain text", "text"));
        assert!(
            !contains_up_to_ids("x ?m.12 = ?m.12 y", "?m.5 = ?m.6"),
            "merged"
        );
        assert!(
            !contains_up_to_ids("x ?m.12 = ?m.13 y", "?m.5 = ?m.5"),
            "split"
        );
        assert!(
            !contains_up_to_ids("x ?u.12 = ?m.13 y", "?m.5 = ?m.6"),
            "another kind"
        );
        assert!(!contains_up_to_ids("plain text", "other"));
        // tests/elab/info_trees.lean under native `SynthInstance`: a child generator's
        // `_uniq.<N>.<M>`, its first number renumbered.
        assert!(same_up_to_ids(
            "some Sort.{?_uniq.1} ... _uniq.47.3 @",
            "some Sort.{?_uniq.1} ... _uniq.15.3 @"
        ));
        assert!(!same_up_to_ids(
            "_uniq.47.3 _uniq.48.3",
            "_uniq.15.3 _uniq.15.3"
        ));
        assert_eq!(alpha_ids("_uniq.47.3"), "_uniq.1.3");
    }

    /// Objects to write as a test image ([`crate::writer`]), by index.
    #[derive(Default)]
    struct Graph(Vec<GNode>);

    enum GNode {
        Ctor(u8, Vec<Child<usize>>, Vec<u8>),
        Array(Vec<Child<usize>>),
        Str(String),
    }

    use crate::writer::{Child, Compactor, Node, ObjGraph};

    impl ObjGraph for Graph {
        type Id = usize;
        fn node(&self, id: usize) -> Result<Node<'_, usize>> {
            Ok(match &self.0[id] {
                GNode::Ctor(tag, fields, scalars) => Node::Ctor {
                    tag: *tag,
                    fields: fields.clone(),
                    scalars,
                },
                GNode::Array(xs) => Node::Array(xs.clone()),
                GNode::Str(s) => Node::String(s.as_bytes(), s.chars().count() as u64),
            })
        }
    }

    /// `Entry.null` of a `PersistentHashMap` node (boxed 2), and the anonymous name (boxed 0).
    const NULL: Child<usize> = Child::Scalar(5);
    const ANONYMOUS: Child<usize> = Child::Scalar(1);

    impl Graph {
        fn add(&mut self, n: GNode) -> Child<usize> {
            self.0.push(n);
            Child::Obj(self.0.len() - 1)
        }

        /// `Name.str .anonymous s`, its cached hash made from its text.
        /// The name that Lean prints as `text`.
        fn name(&mut self, text: &str) -> Child<usize> {
            let (mut name, mut hash) = (ANONYMOUS, 7u64);
            for part in names::printed(text) {
                let bytes = part.to_string().into_bytes();
                hash = bytes.iter().fold(hash.wrapping_mul(37), |h, &c| {
                    h.wrapping_mul(31).wrapping_add(u64::from(c))
                });
                let (tag, part) = match part {
                    Part::Str(s) => (1, self.add(GNode::Str(s.into()))),
                    Part::Num(n) => (2, Child::Scalar(n << 1 | 1)),
                    part => panic!("{part}"),
                };
                let fields = vec![name, part];
                name = self.add(GNode::Ctor(tag, fields, hash.to_le_bytes().into()));
            }
            name
        }

        /// `_uniq.<n>`.
        fn uniq(&mut self, n: u64) -> Child<usize> {
            self.name(&format!("_uniq.{n}"))
        }

        /// An `Expr` constructor with its cached data: `hash`, then `flags` above bit 32.
        fn expr(
            &mut self,
            tag: u8,
            fields: Vec<Child<usize>>,
            hash: u32,
            flags: u32,
        ) -> Child<usize> {
            let data = u64::from(hash) | u64::from(flags) << 32;
            self.add(GNode::Ctor(tag, fields, data.to_le_bytes().into()))
        }

        /// A `PersistentHashMap` node of 32 entries, the given slots filled.
        fn node32(&mut self, slots: Vec<(usize, Child<usize>)>) -> Child<usize> {
            let mut es = vec![NULL; 32];
            for (i, e) in slots {
                es[i] = e;
            }
            let es = self.add(GNode::Array(es));
            self.add(GNode::Ctor(0, vec![es], vec![]))
        }

        /// A map of `kvs`: flat, each entry in a root slot; or deep, the first in a root slot and
        /// the others in a collision node under two levels of child nodes (the trie another
        /// numbering gives the same map).
        fn map(&mut self, kvs: &[(Child<usize>, Child<usize>)], deep: bool) -> Child<usize> {
            let mut entries = vec![];
            for &(k, v) in kvs {
                entries.push(self.add(GNode::Ctor(0, vec![k, v], vec![])));
            }
            if !deep {
                let slots = entries
                    .into_iter()
                    .enumerate()
                    .map(|(i, e)| ((i * 5 + 3) % 32, e))
                    .collect();
                return self.node32(slots);
            }
            let ks = self.add(GNode::Array(kvs[1..].iter().map(|e| e.0).collect()));
            let vs = self.add(GNode::Array(kvs[1..].iter().map(|e| e.1).collect()));
            let collision = self.add(GNode::Ctor(1, vec![ks, vs], vec![]));
            let to_collision = self.add(GNode::Ctor(1, vec![collision], vec![]));
            let inner = self.node32(vec![(4, to_collision)]);
            let to_inner = self.add(GNode::Ctor(1, vec![inner], vec![]));
            self.node32(vec![(9, entries[0]), (20, to_inner)])
        }

        fn write(&self, root: Child<usize>) -> Image {
            let bytes = Compactor::new(0x1000_0000)
                .write_part(
                    self,
                    root,
                    slean_base::lean_release::VERSION,
                    slean_base::lean_release::GITHASH,
                    crate::header::FLAG_GMP,
                    4,
                )
                .unwrap();
            Image::from_parts(vec![
                crate::image::Part::from_vec(PathBuf::from("M.olean"), bytes).unwrap(),
            ])
            .unwrap()
        }
    }

    /// How [`mctx_entries`] changes its entry.
    #[derive(Clone, Copy, PartialEq, Debug)]
    enum Change {
        Nothing,
        /// A declaration's kind (a scalar of an object that caches no hash).
        Kind,
        /// The two metavariables' declarations exchanged.
        Swapped,
        /// A constant's cached hash, nothing renamed under it.
        Hash,
        /// One more declaration in the map.
        Extra,
    }

    /// An entry like a `fun_prop` theorem's (`MCTX_RENAMED`): a term over two metavariables
    /// `_uniq.<first>` and `_uniq.<first + 1>` (its cached hashes following their numbers), and a
    /// map of their declarations (each a user name and a type, with a kind), laid out `deep` or not.
    fn mctx_entries(first: u64, deep: bool, change: Change) -> Image {
        let mut g = Graph::default();
        let (u1, u2) = (g.uniq(first), g.uniq(first + 1));
        let hash = |k: u64| (first * k) as u32;
        let m1 = g.expr(2, vec![u1], hash(31), 0x200);
        let m2 = g.expr(2, vec![u2], hash(37), 0x200);
        let term = g.expr(5, vec![m1, m2], hash(41), 0x201);
        let nat = g.name("Nat");
        let ty = g.expr(
            4,
            vec![nat, Child::Scalar(1)],
            if change == Change::Hash {
                0xdead
            } else {
                0xbeef
            },
            0x100,
        );
        let decl = |g: &mut Graph, user: &str, kind: u8| {
            let user = g.name(user);
            g.add(GNode::Ctor(
                0,
                vec![user, ty],
                vec![kind, 0, 0, 0, 0, 0, 0, 0],
            ))
        };
        let (x, y) = if change == Change::Swapped {
            ("y", "x")
        } else {
            ("x", "y")
        };
        let d1 = decl(&mut g, x, if change == Change::Kind { 2 } else { 0 });
        let d2 = decl(&mut g, y, 0);
        let mut kvs = vec![(u1, d1), (u2, d2)];
        if change == Change::Extra {
            let u3 = g.uniq(first + 2);
            kvs.push((u3, decl(&mut g, "z", 0)));
        }
        let map = g.map(&kvs, deep);
        let entry = g.add(GNode::Ctor(0, vec![term, map], vec![]));
        let root = g.add(GNode::Array(vec![entry]));
        g.write(root)
    }

    /// spec 001 DEC-9 (`MCTX_RENAMED`, Mathlib's FDeriv.Const under native SynthInstance): an
    /// entry carrying a metavariable context is the reference's up to a renaming of its `_uniq`
    /// names, its `PersistentHashMap` compared as a map (the trie another numbering lays out
    /// differently) and its terms' cached hashes where a renamed name below explains them; a
    /// declaration's kind, two declarations exchanged, a hash nothing renamed explains and an extra
    /// declaration differ, and so does the reshaped map compared as plain objects (positive
    /// controls).
    #[test]
    fn metavariable_contexts_compare_up_to_renaming() {
        let reference = mctx_entries(100, false, Change::Nothing);
        let same = |img: &Image, how: Renamed| {
            uniq_mismatch(
                &reference,
                img,
                reference.root(),
                img.root(),
                how,
                &Certificates::default(),
            )
            .unwrap()
            .is_none()
        };
        assert!(same(
            &mctx_entries(40, true, Change::Nothing),
            Renamed::Mctx
        ));
        assert!(same(
            &mctx_entries(40, false, Change::Nothing),
            Renamed::Mctx
        ));
        for change in [Change::Kind, Change::Swapped, Change::Hash, Change::Extra] {
            assert!(
                !same(&mctx_entries(40, true, change), Renamed::Mctx),
                "{change:?}"
            );
        }
        assert!(!same(
            &mctx_entries(40, true, Change::Nothing),
            Renamed::Plain
        ));
    }

    /// A compiled declaration over the variables 20 to 23 (its signature names them, in order) whose
    /// code is a join point over `params` (each a `_uniq` number and a type's name; its body reads
    /// only 10: it returns it), then a jump to it passing `args`.
    fn jp_decl(params: &[(u64, &str)], args: &[u64]) -> Image {
        let named: Vec<(u64, &str, String)> = params
            .iter()
            .map(|&(n, ty)| (n, ty, format!("p{n}")))
            .collect();
        jp_decl_named(&named, args)
    }

    /// [`jp_decl`] with each parameter's binder name given.
    fn jp_decl_named(params: &[(u64, &str, String)], args: &[u64]) -> Image {
        let mut g = Graph::default();
        let mut ps = vec![];
        for (n, ty, name) in params {
            let (n, ty) = (*n, *ty);
            let (fvar, user) = (g.uniq(n), g.name(name));
            let tyn = g.name(ty);
            let t = g.expr(4, vec![tyn, ANONYMOUS], 0x1234, 0);
            ps.push(g.add(GNode::Ctor(0, vec![fvar, user, t], vec![0; 8])));
        }
        let ps = g.add(GNode::Array(ps));
        let read = g.uniq(10);
        let body = g.add(GNode::Ctor(CODE_RETURN, vec![read], vec![]));
        let (jp, jp_name) = (g.uniq(1), g.name("_jp.1"));
        let unit = g.name("Unit");
        let jp_type = g.expr(4, vec![unit, ANONYMOUS], 0x99, 0);
        let fun = g.add(GNode::Ctor(0, vec![jp, jp_name, ps, jp_type, body], vec![]));
        let mut xs = vec![];
        for &n in args {
            let v = g.uniq(n);
            xs.push(g.add(GNode::Ctor(1, vec![v], vec![])));
        }
        let xs = g.add(GNode::Array(xs));
        let target = g.uniq(1);
        let jmp = g.add(GNode::Ctor(CODE_JMP, vec![target, xs], vec![]));
        let code = g.add(GNode::Ctor(CODE_JP, vec![fun, jmp], vec![]));
        let value = g.add(GNode::Ctor(0, vec![code], vec![]));
        let own: Vec<Child<usize>> = (20..24).map(|n| g.uniq(n)).collect();
        let sig = g.add(GNode::Array(own));
        let decl = g.add(GNode::Ctor(0, vec![sig, value, ANONYMOUS], vec![0; 8]));
        let root = g.add(GNode::Array(vec![decl]));
        g.write(root)
    }

    /// spec 001 DEC-9 (Mathlib.Tactic.IntervalCases under native SynthInstance): a join point's
    /// parameters its body never reads take a canonical order (by their types), so the same
    /// declaration with its parameters declared in another order, its jump's arguments to match, is
    /// the reference's; unread parameters of one type are interchangeable. A jump passing an unread
    /// `Nat`'s argument to the unread `UInt8`, or the read parameter's to an unread one, differs
    /// (positive controls).
    #[test]
    fn unread_join_point_parameters_compare_up_to_their_order() {
        let ps = [(10, "Nat"), (11, "Nat"), (12, "UInt8"), (13, "Nat")];
        let base = jp_decl(&ps, &[20, 21, 22, 23]);
        let same = |params: [usize; 4], args: [u64; 4]| {
            let img = jp_decl(&params.map(|i| ps[i]), &args);
            uniq_mismatch(
                &base,
                &img,
                base.root(),
                img.root(),
                Renamed::Lcnf,
                &Certificates::default(),
            )
            .unwrap()
            .is_none()
        };
        assert!(same([0, 1, 2, 3], [20, 21, 22, 23]));
        assert!(same([3, 2, 1, 0], [23, 22, 21, 20]));
        assert!(
            same([0, 1, 2, 3], [20, 23, 22, 21]),
            "unread Nats interchangeable"
        );
        assert!(
            !same([0, 1, 2, 3], [20, 22, 21, 23]),
            "a Nat's argument to the UInt8"
        );
        assert!(
            !same([0, 1, 2, 3], [21, 20, 22, 23]),
            "the read parameter's argument"
        );
    }

    /// A type of a compiled declaration's: a constant, or a variable by its `_uniq` number.
    #[derive(Clone, Copy)]
    enum Ty {
        Const(&'static str),
        Var(u64),
    }

    impl Graph {
        fn ty(&mut self, ty: Ty) -> Child<usize> {
            match ty {
                Ty::Const(name) => {
                    let name = self.name(name);
                    self.expr(4, vec![name, ANONYMOUS], 0x1234, 0)
                }
                Ty::Var(n) => {
                    let v = self.uniq(n);
                    self.expr(1, vec![v], 0x77, 0)
                }
            }
        }

        fn return_of(&mut self, n: u64) -> Child<usize> {
            let v = self.uniq(n);
            self.add(GNode::Ctor(CODE_RETURN, vec![v], vec![]))
        }

        fn jump_to(&mut self, target: u64, args: &[u64]) -> Child<usize> {
            let mut fields = vec![];
            for &n in args {
                let v = self.uniq(n);
                fields.push(self.add(GNode::Ctor(1, vec![v], vec![])));
            }
            let (target, args) = (self.uniq(target), self.add(GNode::Array(fields)));
            self.add(GNode::Ctor(CODE_JMP, vec![target, args], vec![]))
        }

        /// `let n := f args`, then `then`.
        fn let_of(&mut self, n: u64, f: u64, args: &[u64], then: Child<usize>) -> Child<usize> {
            let mut fields = vec![];
            for &n in args {
                let v = self.uniq(n);
                fields.push(self.add(GNode::Ctor(1, vec![v], vec![])));
            }
            // (`LetValue.fvar`)
            let (f, args) = (self.uniq(f), self.add(GNode::Array(fields)));
            let value = self.add(GNode::Ctor(4, vec![f, args], vec![]));
            let (fvar, name) = (self.uniq(n), self.name(&format!("_x.{n}")));
            let ty = self.ty(Ty::Const("Nat"));
            let decl = self.add(GNode::Ctor(0, vec![fvar, name, ty, value], vec![]));
            self.add(GNode::Ctor(CODE_LET, vec![decl, then], vec![]))
        }

        /// Join point `n` with the parameters `ps` (a `_uniq` number and a type each), then `then`.
        fn join_point(
            &mut self,
            n: u64,
            ps: &[(u64, Ty)],
            body: Child<usize>,
            then: Child<usize>,
        ) -> Child<usize> {
            let mut fields = vec![];
            for &(n, ty) in ps {
                let (fvar, user, ty) = (self.uniq(n), self.name(&format!("p{n}")), self.ty(ty));
                fields.push(self.add(GNode::Ctor(0, vec![fvar, user, ty], vec![0; 8])));
            }
            let ps = self.add(GNode::Array(fields));
            let (jp, name) = (self.uniq(n), self.name(&format!("_jp.{n}")));
            let ty = self.ty(Ty::Const("Unit"));
            let fun = self.add(GNode::Ctor(0, vec![jp, name, ps, ty, body], vec![]));
            self.add(GNode::Ctor(CODE_JP, vec![fun, then], vec![]))
        }

        /// A compiled declaration over the variables `own` with the code `code`, alone in its module.
        fn decl(mut self, own: std::ops::Range<u64>, code: Child<usize>) -> Image {
            let value = self.add(GNode::Ctor(0, vec![code], vec![]));
            let own = own.map(|n| self.uniq(n)).collect();
            let sig = self.add(GNode::Array(own));
            let decl = self.add(GNode::Ctor(0, vec![sig, value, ANONYMOUS], vec![0; 8]));
            let root = self.add(GNode::Array(vec![decl]));
            self.write(root)
        }
    }

    /// Whether two modules of one compiled declaration each are the same to the comparison.
    fn same_code(a: &Image, b: &Image) -> bool {
        let apart = uniq_mismatch(
            a,
            b,
            a.root(),
            b.root(),
            Renamed::Lcnf,
            &Certificates::default(),
        );
        apart.unwrap().is_none()
    }

    /// A compiled declaration over the variables 20 to 22 whose code is two join points and a jump: 1
    /// returns its parameter 10 and never reads the others (`inner`, each a `_uniq` number and a type's
    /// name), 2 only jumps on to 1, passing `on` of its own `outer`; and 2 is passed `jump`.
    fn handed_on(
        inner: [(u64, &'static str); 3],
        outer: [(u64, &'static str); 3],
        on: [u64; 3],
        jump: [u64; 3],
    ) -> Image {
        let mut g = Graph::default();
        let typed = |ps: [(u64, &'static str); 3]| ps.map(|(n, ty)| (n, Ty::Const(ty)));
        let (then, body) = (g.jump_to(2, &jump), g.jump_to(1, &on));
        let second = g.join_point(2, &typed(outer), body, then);
        let body = g.return_of(10);
        let code = g.join_point(1, &typed(inner), body, second);
        g.decl(20..23, code)
    }

    /// spec 001 DEC-9 (`simplify` of tests/lean/compiler/join_point_parameters.lean): what a join point
    /// only hands on to parameters another one never reads is not read either, so that either's parameters
    /// may come in another order. Which value is read shows, and so does the type of what isn't (positive
    /// controls).
    #[test]
    fn join_points_compare_up_to_the_order_of_what_they_hand_on() {
        const NAT: &str = "Nat";
        let (inner, outer) = (
            [10, 11, 12].map(|n| (n, NAT)),
            [13, 14, 15].map(|n| (n, NAT)),
        );
        let base = handed_on(inner, outer, [13, 14, 15], [20, 21, 22]);
        let same = |inner: [usize; 3], outer: [usize; 3], on: [u64; 3], jump: [u64; 3]| {
            let (ps, qs) = ([10, 11, 12], [13, 14, 15]);
            let img = handed_on(
                inner.map(|i| (ps[i], NAT)),
                outer.map(|i| (qs[i], NAT)),
                on,
                jump,
            );
            same_code(&base, &img)
        };
        // The first's parameters in another order, the second's, and both.
        assert!(same([0, 1, 2], [0, 1, 2], [13, 14, 15], [20, 21, 22]));
        assert!(same([0, 2, 1], [0, 1, 2], [13, 15, 14], [20, 21, 22]));
        assert!(same([0, 1, 2], [2, 0, 1], [13, 14, 15], [22, 20, 21]));
        assert!(same([1, 0, 2], [1, 2, 0], [14, 13, 15], [21, 22, 20]));
        // Another value read: the declaration passes another one, or the second join point does.
        assert!(!same([0, 1, 2], [0, 1, 2], [13, 14, 15], [21, 20, 22]));
        assert!(!same([0, 1, 2], [0, 1, 2], [14, 13, 15], [20, 21, 22]));
        // An unread `UInt8` given what the unread `Nat` got.
        let typed = |jump| {
            let (p, q) = ([10, 11, 12], [13, 14, 15]);
            let ty = [NAT, NAT, "UInt8"];
            let of = |n: [u64; 3]| [0, 1, 2].map(|i| (n[i], ty[i]));
            handed_on(of(p), of(q), q, jump)
        };
        assert!(!same_code(&typed([20, 21, 22]), &typed([20, 22, 21])));
    }

    /// spec 001 DEC-9: a type tells a parameter nothing reads apart, by the variables it names too. Two of
    /// types `α` and `β` don't get each other's values (`α` and `β` the declaration's own, or parameters
    /// beside them), and `α` and `β` themselves don't change places, whoever's type names one: another
    /// parameter's, or one's of a join point inside.
    #[test]
    fn join_points_tell_what_they_do_not_read_apart_by_the_variables_of_its_type() {
        let (ty, nat) = (Ty::Const("Type"), Ty::Const("Nat"));
        // Join point 1, passed `jump` of the variables 20 to 23, returns 22 whatever it gets.
        let alone = |ps: [(u64, Ty); 4], jump: [u64; 4]| {
            let mut g = Graph::default();
            let (then, body) = (g.jump_to(1, &jump), g.return_of(22));
            let code = g.join_point(1, &ps, body, then);
            g.decl(20..24, code)
        };
        // Two numbers, one value of type 20 and one of type 21.
        let outside = [(10, nat), (11, Ty::Var(20)), (12, Ty::Var(21)), (13, nat)];
        let base = alone(outside, [22, 22, 23, 23]);
        assert!(same_code(&base, &alone(outside, [23, 22, 23, 22])));
        assert!(!same_code(&base, &alone(outside, [22, 23, 22, 23])));
        let [n, x, y, m] = outside;
        assert!(same_code(&base, &alone([y, m, n, x], [23, 23, 22, 22])));
        assert!(!same_code(&base, &alone([y, m, n, x], [22, 23, 22, 23])));
        // Two types, a value of the first, and a number.
        let of_its_own = [(10, ty), (11, ty), (12, Ty::Var(10)), (13, nat)];
        let base = alone(of_its_own, [20, 21, 22, 23]);
        let [t, u, x, m] = of_its_own;
        assert!(same_code(&base, &alone([x, u, m, t], [22, 21, 23, 20])));
        assert!(!same_code(&base, &alone(of_its_own, [21, 20, 22, 23])));
        // Two types, the second of which only a parameter of join point 2, inside, names.
        let inside = |jump: [u64; 2]| {
            let mut g = Graph::default();
            let (then, on, body) = (g.jump_to(1, &jump), g.jump_to(2, &[22]), g.return_of(22));
            let body = g.join_point(2, &[(14, Ty::Var(11))], body, on);
            let code = g.join_point(1, &[(10, ty), (11, ty)], body, then);
            g.decl(20..24, code)
        };
        assert!(same_code(&inside([20, 21]), &inside([20, 21])));
        assert!(!same_code(&inside([20, 21]), &inside([21, 20])));
    }

    /// spec 001 DEC-9 (`emitLetDecl.emitReuse` of Lean v4.33's library): a join point that nothing jumps to is
    /// compared by what it does with its parameters, whose order nobody knows. What it would give another one doesn't
    /// tell that one's apart.
    #[test]
    fn a_join_point_that_nothing_jumps_to_is_known_by_its_uses() {
        // 1 returns 10; 2, which nothing jumps to, gives 1 `on` of its own 13 and 14 (or of 20 and 21), and the
        // declaration gives it `jump`.
        let decl = |inner: [u64; 2], types: [&'static str; 2], on: [u64; 2], jump: [u64; 2]| {
            let mut g = Graph::default();
            let typed = |n: [u64; 2]| [0, 1].map(|i| (n[i], Ty::Const(types[i])));
            let (then, body) = (g.jump_to(1, &jump), g.jump_to(1, &on));
            let second = g.join_point(2, &typed([13, 14]), body, then);
            let body = g.return_of(10);
            let code = g.join_point(1, &inner.map(|n| (n, Ty::Const("Nat"))), body, second);
            g.decl(20..22, code)
        };
        let nat = ["Nat"; 2];
        let base = decl([10, 11], nat, [13, 14], [20, 21]);
        // 1's in another order, and 2's: the same names in its text are the others then.
        assert!(same_code(&base, &decl([11, 10], nat, [13, 14], [21, 20])));
        assert!(same_code(&base, &decl([10, 11], nat, [14, 13], [20, 21])));
        for on in [[13, 13], [13, 20], [20, 21]] {
            assert!(!same_code(&base, &decl([10, 11], nat, on, [20, 21])));
        }
        // (of two types, one is which)
        let of_two = |on| decl([10, 11], ["Nat", "UInt8"], on, [20, 21]);
        assert!(!same_code(&of_two([13, 14]), &of_two([14, 13])));
        assert!(same_code(&of_two([13, 20]), &of_two([13, 20])));
        assert!(!same_code(&of_two([13, 20]), &of_two([14, 20])));
    }

    /// spec 001 DEC-9 (`Std.DTreeMap.Internal.Impl.Const.alter` of Mathlib.Tactic.GCongr.Core): a join point that
    /// nothing jumps to may jump to another that nothing else jumps to. What it gives that one follows the order found
    /// for that one's parameters, and what it gives another of them shows (positive controls).
    #[test]
    fn a_join_point_that_nothing_jumps_to_may_jump_to_another() {
        // 1 reads 10, 11 and 12 in that order; 2, which nothing jumps to, gives it `on`; the declaration returns 20.
        let decl = |inner: [u64; 3], outer: [u64; 3], on: [u64; 3]| {
            let mut g = Graph::default();
            let typed = |n: [u64; 3]| n.map(|n| (n, Ty::Const("Nat")));
            let (then, body) = (g.return_of(20), g.jump_to(1, &on));
            let second = g.join_point(2, &typed(outer), body, then);
            let body = g.return_of(30);
            let body = g.let_of(30, 23, &[10, 11, 12], body);
            let code = g.join_point(1, &typed(inner), body, second);
            g.decl(20..24, code)
        };
        let base = decl([10, 11, 12], [14, 15, 16], [14, 21, 22]);
        // 1's parameters in another order, 2's, and both.
        assert!(same_code(
            &base,
            &decl([12, 10, 11], [14, 15, 16], [22, 14, 21])
        ));
        assert!(same_code(
            &base,
            &decl([10, 11, 12], [16, 14, 15], [14, 21, 22])
        ));
        assert!(same_code(
            &base,
            &decl([11, 12, 10], [15, 16, 14], [21, 22, 14])
        ));
        // Another value given: 11 gets 22, and 12 gets 21; or both get one.
        assert!(!same_code(
            &base,
            &decl([10, 11, 12], [14, 15, 16], [14, 22, 21])
        ));
        assert!(!same_code(
            &base,
            &decl([12, 10, 11], [14, 15, 16], [21, 14, 22])
        ));
        assert!(!same_code(
            &base,
            &decl([10, 11, 12], [14, 15, 16], [14, 21, 21])
        ));
        // One parameter of 2's given twice is not two.
        let twice = decl([10, 11, 12], [14, 15, 16], [14, 14, 15]);
        assert!(same_code(
            &twice,
            &decl([12, 10, 11], [15, 16, 14], [16, 15, 15])
        ));
        assert!(!same_code(
            &twice,
            &decl([12, 10, 11], [15, 16, 14], [15, 15, 16])
        ));
    }

    /// spec 001 DEC-9 (`Std.Time.Format.Modifier`, 35 join points one inside another): what a join point's
    /// body reads is read once for each one around it, not twice as often at every level, which 100 of them
    /// would never end.
    #[test]
    fn join_points_inside_each_other_are_compared_in_time() {
        let nested = |last: u64| {
            let mut g = Graph::default();
            let mut code = g.return_of(last);
            for n in 1..=100 {
                let then = g.jump_to(n, &[20, 21]);
                let ps = [2 * n, 2 * n + 1].map(|p| (1000 + p, Ty::Const("Nat")));
                code = g.join_point(n, &ps, code, then);
            }
            g.decl(20..22, code)
        };
        // (The innermost one returns its first parameter, or its second.)
        assert!(same_code(&nested(1002), &nested(1002)));
        assert!(!same_code(&nested(1002), &nested(1003)));
    }

    /// spec 001 DEC-9 (Mathlib.Tactic.Translate.Reorder under Stage 4a): a join point's parameter
    /// names are numbered by position, so parameters declared in another order swap their numbers:
    /// `_y.15` and `val.16` against `val.15` and `_y.16` are the same names; another number or another
    /// stem differs (positive controls).
    #[test]
    fn join_point_parameter_names_compare_by_stem_and_number() {
        let p = |n: u64, ty: &'static str, name: &str| (n, ty, name.to_string());
        let base = jp_decl_named(
            &[p(10, "Nat", "_y.15"), p(11, "UInt8", "val.16")],
            &[20, 21],
        );
        let same = |params: &[(u64, &str, String)], args: &[u64]| {
            let img = jp_decl_named(params, args);
            uniq_mismatch(
                &base,
                &img,
                base.root(),
                img.root(),
                Renamed::Lcnf,
                &Certificates::default(),
            )
            .unwrap()
            .is_none()
        };
        assert!(same(
            &[p(11, "UInt8", "val.15"), p(10, "Nat", "_y.16")],
            &[21, 20]
        ));
        assert!(
            !same(
                &[p(11, "UInt8", "val.17"), p(10, "Nat", "_y.16")],
                &[21, 20]
            ),
            "another number"
        );
        assert!(
            !same(
                &[p(11, "UInt8", "foo.15"), p(10, "Nat", "_y.16")],
                &[21, 20]
            ),
            "another stem"
        );
    }

    /// A `Std.HashMap.Raw` of `Nat` keys and unit values (a `HashSet`): `size` and 8 buckets, the
    /// keys of `bucket` in that one bucket in this order.
    fn hash_set(size: u64, bucket: &[u64]) -> Image {
        let mut g = Graph::default();
        // A boxed scalar's word: `n << 1 | 1`; `nil` and the unit value are boxed 0.
        let boxed = |n: u64| Child::Scalar(n << 1 | 1);
        let mut chain = boxed(0);
        for &k in bucket.iter().rev() {
            chain = g.add(GNode::Ctor(1, vec![boxed(k), boxed(0), chain], vec![]));
        }
        let mut buckets = vec![boxed(0); 8];
        buckets[5] = chain;
        let buckets = g.add(GNode::Array(buckets));
        let raw = g.add(GNode::Ctor(0, vec![boxed(size), buckets], vec![]));
        let root = g.add(GNode::Array(vec![raw]));
        g.write(root)
    }

    /// spec 001 DEC-9 (Mathlib.LinearAlgebra.FreeProduct.Basic's Aesop rule set under Stage 4a): a
    /// `Std.HashMap` compares as a map, its keys by value when boxed, so a bucket holding its keys in
    /// another order is the same; another key differs, and an object whose `size` does not count its
    /// entries is no hash map and keeps its order (positive controls).
    #[test]
    fn hash_maps_compare_as_maps() {
        let base = hash_set(2, &[5, 11]);
        let equal = |a: &Image, b: &Image| {
            same_up_to_renaming(a, b, a.root(), b.root(), &Certificates::default()).unwrap()
        };
        let same = |img: Image| equal(&base, &img);
        assert!(same(hash_set(2, &[11, 5])));
        assert!(!same(hash_set(2, &[12, 5])), "another key");
        let (odd, odd2) = (hash_set(3, &[5, 11]), hash_set(3, &[11, 5]));
        assert!(!equal(&odd, &odd2), "no hash map");
    }

    /// Entries like an Aesop rule set's (Mathlib's `Measurable`): each rule named by a fresh
    /// `_uniq.<N>` (`names`), its `RuleName` caching `hash` in its first scalar word, then its
    /// builder, phase and scope.
    fn rule_entries(rules: &[(u64, u64, u8)]) -> Image {
        let mut g = Graph::default();
        let mut es = vec![];
        for &(n, hash, builder) in rules {
            let name = g.uniq(n);
            let mut scalars = hash.to_le_bytes().to_vec();
            scalars.extend([builder, 1, 0, 0, 0, 0, 0, 0]);
            es.push(g.add(GNode::Ctor(0, vec![name], scalars)));
        }
        let root = g.add(GNode::Array(es));
        g.write(root)
    }

    /// spec 001 DEC-9: any other extension's entries are the reference's up to one consistent
    /// renaming of their `_uniq` names, a cached hash in an object's first scalar word following a
    /// renamed name below it; another builder, a hash nothing renamed explains, and two rules named
    /// alike where the reference names them apart differ (positive controls).
    #[test]
    fn other_extensions_compare_up_to_one_renaming() {
        let h = |n: u64| n.wrapping_mul(0x9e37_79b9_7f4a_7c15);
        let base = rule_entries(&[(100, h(100), 6), (101, h(101), 6)]);
        let same = |rules: &[(u64, u64, u8)]| {
            let img = rule_entries(rules);
            same_up_to_renaming(
                &base,
                &img,
                base.root(),
                img.root(),
                &Certificates::default(),
            )
            .unwrap()
        };
        assert!(same(&[(100, h(100), 6), (101, h(101), 6)]));
        assert!(same(&[(40, h(40), 6), (41, h(41), 6)]));
        assert!(!same(&[(40, h(40), 7), (41, h(41), 6)]), "another builder");
        assert!(
            !same(&[(100, h(40), 6), (101, h(101), 6)]),
            "an unexplained hash"
        );
        assert!(!same(&[(40, h(40), 6), (40, h(40), 6)]), "two names merged");
    }

    /// `ExtraModUse` entries: `{module, isExported, isMeta}`.
    fn mod_uses(uses: &[(&str, bool, bool)]) -> Image {
        let mut g = Graph::default();
        let mut es = vec![];
        for &(m, exported, meta) in uses {
            let name = g.name(m);
            es.push(g.add(GNode::Ctor(
                0,
                vec![name],
                vec![u8::from(exported), u8::from(meta), 0, 0, 0, 0, 0, 0],
            )));
        }
        let root = g.add(GNode::Array(es));
        g.write(root)
    }

    /// spec 001 DEC-9: `extraModUses`' entries compare as multisets: the same uses in another order
    /// are the same (Stage 4a, Dec 18: Mathlib.MeasureTheory.Function.SimpleFunc); another use,
    /// another flag, a use dropped or one counted twice where the reference has it once differ
    /// (positive controls).
    #[test]
    fn extra_mod_uses_compare_as_multisets() {
        let base = mod_uses(&[
            ("Mathlib.A", false, false),
            ("Mathlib.B", true, false),
            ("Mathlib.A", false, false),
        ]);
        let same = |uses: &[(&str, bool, bool)]| {
            let img = mod_uses(uses);
            same_as_multisets(&base, &img, base.root(), img.root()).unwrap()
        };
        assert!(same(&[
            ("Mathlib.A", false, false),
            ("Mathlib.A", false, false),
            ("Mathlib.B", true, false)
        ]));
        assert!(same(&[
            ("Mathlib.B", true, false),
            ("Mathlib.A", false, false),
            ("Mathlib.A", false, false)
        ]));
        assert!(
            !same(&[
                ("Mathlib.C", false, false),
                ("Mathlib.A", false, false),
                ("Mathlib.B", true, false)
            ]),
            "another use"
        );
        assert!(
            !same(&[
                ("Mathlib.A", false, false),
                ("Mathlib.A", false, false),
                ("Mathlib.B", true, true)
            ]),
            "another flag"
        );
        assert!(
            !same(&[("Mathlib.A", false, false), ("Mathlib.B", true, false)]),
            "a use dropped"
        );
        assert!(
            !same(&[
                ("Mathlib.A", false, false),
                ("Mathlib.B", true, false),
                ("Mathlib.B", true, false)
            ]),
            "counted twice"
        );
    }
}
