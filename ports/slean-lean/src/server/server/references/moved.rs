//! spec 043 FR12, FR2: the references of a text whose commands below an edit are an earlier version's, given back as they were: their places
//! are the earlier text's, and their variables have the numbers that they had behind the commands that the edit replaced. What Lean makes of all
//! commands' info trees at once has to be made of all of them here, too: a `variable`'s uses above and below the edit are one variable's, and a
//! theorem that takes more variables than before gets numbers that others below it had.

use super::*;
use lean_types::init::meta_types::NameGenerator;
use lean_types::lean::data::lsp::internal::RefIdentView;
use lean_types::lean::environment::LeanEnvironment;

/// Which numbers the variables below an edit have now. Each command goes on from the number that the one before it left.
pub struct Numbers {
    /// What stands before a number: the generator's prefix and a dot.
    prefix: Vec<u8>,
    /// The first number of the edited commands, and the first one below them, before and now.
    edited: Nat,
    was: Nat,
    now: Nat,
}

impl Numbers {
    /// By the generators of fresh names before the edited commands, and behind them as it was and is now. `None`: these don't count alike, or a
    /// program among the edited commands has set one back.
    pub fn new(generators: [&NameGenerator; 3]) -> Option<Numbers> {
        let prefix = generators[0].name_prefix();
        let alike = generators.iter().all(|g| g.name_prefix() == prefix);
        let mut prefix = name_to_string(prefix.clone(), true).as_bytes().to_vec();
        prefix.push(b'.');
        let [edited, was, now] = generators.map(|g| g.idx().clone());
        let go_on = edited <= was && edited <= now;
        (alike && go_on).then_some(Numbers {
            prefix,
            edited,
            was,
            now,
        })
    }

    /// What the variable `id` is called now. (A proof that's elaborated beside others has numbers below one of its command's: `_uniq.7.1`.)
    /// `None`: it's one of the commands that the edit replaced.
    pub fn now(&self, id: &LString) -> Option<LString> {
        let id_as_it_was = || Some(id.clone());
        let Some(rest) = id.as_bytes().strip_prefix(&self.prefix[..]) else {
            return id_as_it_was();
        };
        let digits = rest.iter().take_while(|c| c.is_ascii_digit()).count();
        let (number, below) = rest.split_at(digits);
        match Nat::from_decimal(number) {
            Some(number) if digits > 0 && number >= self.edited => {
                let from = (number >= self.was).then(|| number.sub(&self.was))?;
                let number = from.add(&self.now).to_string();
                let id = [&self.prefix, number.as_bytes(), below].concat();
                Some(LString::from_bytes(&id))
            }
            _ => id_as_it_was(),
        }
    }
}

/// The commands below the edit: the text that they were elaborated from, their info trees, and what became of both.
pub struct Below {
    pub text: FileMap,
    pub trees: LArray<InfoTree>,
    pub shift: crate::reuse::shift::Shift,
    /// Whether what they have of the edited commands' syntax, a `variable`'s, stands at the bytes where it stood.
    pub stays: bool,
    /// The environment behind the edited commands: where these's declarations are now.
    pub env: LeanEnvironment,
    /// `None`: every variable has the number that it had.
    pub numbers: Option<Numbers>,
}

impl Below {
    /// Where `r` is now, in `text`. `None`: that isn't known.
    fn place(&self, r: &Reference, text: &FileMap) -> Option<Range> {
        self.shift.lsp_range(r.range()).or_else(|| {
            let range = crate::elab::info_tree::util::range_q(r.info());
            let range = range.get().filter(|_| self.stays)?.clone();
            let place = crate::server::server::utils::syntax_range_to_lsp_range;
            Some(place(text.clone(), range))
        })
    }

    fn ident(&self, ident: &RefIdent) -> Option<RefIdent> {
        match (&self.numbers, ident.view()) {
            (Some(numbers), RefIdentView::Fvar { module_name, id }) => {
                Some(RefIdent::fvar(module_name.clone(), numbers.now(id)?))
            }
            _ => Some(ident.clone()),
        }
    }
}

/// `findModuleRefs` and `toLspModuleRefs` of the commands above `below`, whose info trees are the `trees` of `text`, and of those below. `None`:
/// something in these isn't known, a place in the edited commands or a variable of theirs.
pub fn module_refs_with(
    (text, trees): (FileMap, LArray<InfoTree>),
    below: Below,
    local_vars: bool,
) -> Option<Prod<LspModuleRefs, Decls>> {
    let refs = find_references(text.clone(), &trees);
    let mut refs: Vec<Reference> = refs.iter().cloned().collect();
    let mut aliases = combine::aliases(&trees);
    // The contexts of the references below the edit: each walk over info trees makes its own.
    let mut contexts = std::collections::HashSet::new();
    for r in find_references(below.text.clone(), &below.trees).iter() {
        contexts.insert(r.ci().as_obj().addr());
        let r = r.clone().with_ident(below.ident(r.ident())?);
        let place = below.place(&r, &text)?;
        refs.push(r.with_range(place));
    }
    for [id, base] in combine::aliases(&below.trees) {
        aliases.push([below.ident(&id)?, below.ident(&base)?]);
    }
    let combined = combine::combine_idents(&aliases, &LArray::from_vec(refs));
    let table = module_refs_of(&combine::dedup_references(&combined, false), local_vars);
    let parent = |r: &Reference| {
        let was = parent_decl_info(r)?;
        if !contexts.contains(&r.ci().as_obj().addr()) {
            return Some(was);
        }
        let of_the_edited = || decl_info(&below.env, r.ci().parent_decl_q().get()?);
        below.shift.decl_info(&was).or_else(of_the_edited)
    };
    Some(lsp_module_refs_by(table, &parent))
}
