//! Lean/Hygiene.lean: `getSanitizeNames`, and the names hygienic identifiers print as
//! (`sanitizeName`, `sanitizeSyntax`) with their spelling (`x✝`, `x✝¹`, `x✝⁻¹`, or
//! `x._inaccessible.1` without unicode).

use lean_obj::{LArray, LString, Nat, Obj, Value};
use lean_types::init::prelude::{Name, NameApi, NameView, Syntax, SyntaxApi, SyntaxView};
use lean_types::lean::data::kv_map::{DataValue, DataValueView};
use lean_types::lean::data::options::{Options, OptionsApi};
use lean_types::lean::hygiene::{NameSanitizerState, NameSanitizerStateApi};
use lean_types::lean_std::data::tree_map::basic::TreeMap;
use lean_types::{Prod, ProdApi};
use slean_rt::containers::TreeMapExt;
use slean_rt::containers::name::quick_cmp;

/// `getSanitizeNames o`: `pp.sanitizeNames.get o`, `true` by default.
#[lean_obj::lean_export("Lean.getSanitizeNames", boxed)]
pub fn get_sanitize_names(o: &Options) -> bool {
    let k = Name::str(
        Name::str(Name::anonymous(), LString::new("pp")),
        LString::new("sanitizeNames"),
    );
    match TreeMap::<Name, DataValue>::cast_ref(o.map())
        .get(quick_cmp, &k)
        .map(|v| v.view())
    {
        Some(DataValueView::OfBool { v }) => v,
        _ => true,
    }
}

// ----- sanitizeName / sanitizeSyntax -----

fn sup(n: &Nat) -> String {
    slean_init::core_data::init::data::repr::nat_to_superscript_string(n.clone())
        .as_str()
        .to_string()
}
/// `Name.appendAfter n suffix`; a name with macro scopes goes through Init's `modifyBase`.
fn append_after(n: &Name, suffix: &str) -> Name {
    if slean_init::core_data::init::prelude::name_has_macro_scopes(n) {
        return slean_init::core_data::init::meta::defs::name_append_after(
            n.clone(),
            LString::new(suffix),
        );
    }
    match n.view() {
        NameView::Str { pre, str } => Name::str(
            pre.clone(),
            LString::new(&format!("{}{suffix}", str.as_str())),
        ),
        _ => Name::str(n.clone(), LString::new(suffix)),
    }
}
/// `mkInaccessibleUserNameAux unicode name idx`.
fn mk_aux(unicode: bool, name: &Name, idx: &Nat) -> Name {
    if unicode {
        if *idx == Nat::small(0) {
            append_after(name, "✝")
        } else {
            append_after(name, &format!("✝{}", sup(idx)))
        }
    } else {
        let inacc = Name::num(
            Name::str(Name::anonymous(), LString::new("_inaccessible")),
            idx.clone(),
        );
        slean_init::core_data::init::prelude::name_append(name.clone(), inacc)
    }
}
/// `mkInaccessibleUserName unicode n`.
fn mk_inaccessible(unicode: bool, n: &Name) -> Name {
    let NameView::Num { pre: p, i: idx } = n.view() else {
        return n.clone();
    };
    match p.view() {
        NameView::Str { .. } => mk_aux(unicode, p, idx),
        NameView::Anonymous => mk_aux(unicode, &Name::anonymous(), idx),
        _ => {
            let inner = mk_inaccessible(unicode, p);
            if unicode {
                append_after(&inner, &format!("⁻{}", sup(idx)))
            } else {
                Name::num(inner, idx.clone())
            }
        }
    }
}

type StemMap = TreeMap<Name, Obj>;
/// The state's fields while a call runs.
struct St {
    options: Options,
    stem2idx: StemMap,
    user2san: StemMap,
}
impl St {
    fn of(s: NameSanitizerState) -> St {
        St {
            options: s.options().clone(),
            stem2idx: StemMap::from_obj(s.name_stem2_idx().clone()),
            user2san: StemMap::from_obj(s.user_name2_sanitized().clone()),
        }
    }
    fn into_state(self) -> NameSanitizerState {
        NameSanitizerState::mk(
            self.options,
            self.stem2idx.into_obj(),
            self.user2san.into_obj(),
        )
    }
}
fn unicode(o: &Options) -> bool {
    crate::data::data::options::get_bool(
        o,
        &crate::data::vocab::closed::mk_name("format.unicode"),
        true,
    )
}
/// `mkFreshInaccessibleUserName userName idx`: the first spelling not used as a stem.
fn fresh(user_name: &Name, idx: Nat, s: &mut St) -> Name {
    let uni = unicode(&s.options);
    let mut idx = idx;
    loop {
        let new = mk_inaccessible(uni, &Name::num(user_name.clone(), idx.clone()));
        if s.stem2idx.contains(quick_cmp, &new) {
            idx = idx.add(&Nat::small(1));
            continue;
        }
        let next = idx.add(&Nat::small(1));
        s.stem2idx = std::mem::replace(&mut s.stem2idx, StemMap::empty()).insert(
            quick_cmp,
            user_name.clone(),
            next.into_obj(),
        );
        return new;
    }
}
/// `sanitizeName userName`.
fn sanitize(user_name: &Name, s: &mut St) -> Name {
    let stem = slean_init::core_data::init::prelude::name_erase_macro_scopes(user_name);
    let idx = s
        .stem2idx
        .get(quick_cmp, &stem)
        .map_or(Nat::small(0), |o| Nat::cast_ref(o).clone());
    let san = fresh(&stem, idx, s);
    s.user2san = std::mem::replace(&mut s.user2san, StemMap::empty()).insert(
        quick_cmp,
        user_name.clone(),
        san.clone().into_obj(),
    );
    san
}
/// `sanitizeName userName` (a `StateM NameSanitizerState` action).
#[lean_obj::lean_export("Lean.sanitizeName")]
pub fn sanitize_name(user_name: Name, s: NameSanitizerState) -> Obj {
    let mut st = St::of(s);
    let n = sanitize(&user_name, &mut st);
    Prod::new(n, st.into_state()).into_obj()
}
fn sanitize_syntax_aux(stx: &Syntax, s: &mut St) -> Syntax {
    match stx.view() {
        SyntaxView::Ident { val: n, .. } => {
            let n = match s.user2san.get(quick_cmp, n) {
                Some(n2) => Name::cast_ref(n2).clone(),
                None if slean_init::core_data::init::prelude::name_has_macro_scopes(n) => {
                    sanitize(n, s)
                }
                None => n.clone(),
            };
            Syntax::from_obj(
                slean_init::core_data::init::meta::defs::mk_ident_from(stx, n, false).into_obj(),
            )
        }
        SyntaxView::Node { info, kind, args } => {
            let mut out = Vec::with_capacity(args.len());
            for a in args.iter() {
                out.push(sanitize_syntax_aux(a, s));
            }
            Syntax::node(info.clone(), kind.clone(), LArray::from_vec(out))
        }
        _ => stx.clone(),
    }
}
/// `sanitizeSyntax stx`: every hygienic identifier renamed as `sanitizeName` does, when
/// `pp.sanitizeNames` is on.
#[lean_obj::lean_export("Lean.sanitizeSyntax")]
pub fn sanitize_syntax(stx: Syntax, s: NameSanitizerState) -> Obj {
    if !crate::data::data::options::get_bool(
        s.options(),
        &crate::data::vocab::closed::mk_name("pp.sanitizeNames"),
        true,
    ) {
        return Prod::new(stx, s).into_obj();
    }
    let mut st = St::of(s);
    let r = sanitize_syntax_aux(&stx, &mut st);
    Prod::new(r, st.into_state()).into_obj()
}

/// `Unhygienic.run x := (x ⟨Syntax.missing, firstFrontendMacroScope⟩).run'
/// (firstFrontendMacroScope + 1)` (Lean/Hygiene.lean): the action's value, read from a context
/// at the first frontend macro scope (1) and a counter starting past it.
#[lean_obj::lean_export("Lean.Unhygienic.run", erased = [0], red_arg(x1))]
pub fn unhygienic_run(x: Obj) -> Obj {
    use lean_types::lean::hygiene::{Context, ContextApi};
    let ctx = Context::mk(Syntax::missing(), Nat::from_u64(1));
    let r = <lean_obj::closure::Closure as Value>::cast_ref(&x)
        .apply2(ctx.into_obj(), Nat::from_u64(2).into_obj());
    r.ctor().expect("a `(value, state)` pair").field(0).clone()
}
