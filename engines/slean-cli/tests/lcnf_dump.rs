//! spec 048 FR17: `SLEAN_LOG=lcnf-dump=<file>`, what the compiler's passes on pure code did, step by step.

use std::collections::BTreeSet;

const FILE: &str = "\
@[inline] def twice (f : Nat → Nat) (x : Nat) : Nat := f (f x)
def plusTwo (n : Nat) : Nat := twice (fun x => x + 1) n
class Shown (α : Type) where
  size : α → Nat
instance : Shown Nat := ⟨id⟩
@[specialize] def total {α : Type} [Shown α] : List α → Nat | [] => 0 | x :: xs => Shown.size x + total xs
def ofThree (n : Nat) : Nat := total [n, n, n]
";

/// The steps that slean writes of `FILE`, each a list of lines, a line a list of words. `test` names the directory: the tests run at once.
fn steps(test: &str) -> Option<Vec<Vec<Vec<String>>>> {
    let toolchain = slean_test_env::slean_toolchain()?;
    let dir = std::env::temp_dir().join(format!("slean-lcnf-{test}-{}", std::process::id()));
    std::fs::create_dir_all(&dir).unwrap();
    let (file, log) = (dir.join("A.lean"), dir.join("steps"));
    std::fs::write(&file, FILE).unwrap();
    let out = slean_test_env::slean_tool(&toolchain, "lean")
        .arg(&file)
        .env("SLEAN_LOG", format!("lcnf-dump={}", log.display()))
        .output()
        .unwrap();
    assert!(out.status.success(), "{out:?}");
    let text = std::fs::read_to_string(&log).unwrap();
    std::fs::remove_dir_all(&dir).unwrap();
    let words = |l: &str| l.split(' ').map(str::to_owned).collect();
    let step = |s: &str| s.lines().map(words).collect();
    Some(text.split("step\n").skip(1).map(step).collect())
}

/// The lines of `step` that begin with `word`, without it.
fn with<'a>(step: &'a [Vec<String>], word: &str) -> Vec<&'a [String]> {
    let lines = step.iter().filter(|l| l[0] == word);
    lines.map(|l| &l[1..]).collect()
}

/// The name with the number `n` in `step`.
fn name<'a>(step: &'a [Vec<String>], n: &str) -> &'a str {
    let names = with(step, "name");
    let of = names.iter().find(|l| l[0] == n);
    of.unwrap_or_else(|| panic!("no name {n}"))[1].as_str()
}

/// The variables that `code` declares.
fn declared(code: &[String]) -> Vec<&str> {
    let mut all = Vec::new();
    let many = |at: usize| (at + 1..).take(code[at].parse().unwrap());
    for (at, word) in code.iter().enumerate() {
        match word.as_str() {
            "fn" => all.extend(many(at + 1)),
            "let" => all.push(at + 1),
            "fun" | "jp" => all.extend(std::iter::once(at + 1).chain(many(at + 2))),
            "alt" => all.extend(many(at + 2)),
            _ => {}
        }
    }
    all.into_iter().map(|at| code[at].as_str()).collect()
}

/// The simplifier puts `twice` and the function given to it into `plusTwo`: the step has the code before and after, the body that was put
/// in, and what each of its variables is a copy of. A step that changed nothing has one line.
#[test]
fn a_step_has_all_that_it_goes_by() {
    let Some(steps) = steps("step") else {
        return;
    };
    let of = |s: &Vec<Vec<String>>, pass: &str, f: &str| {
        let line = [with(s, "change"), with(s, "same")].concat();
        with(s, "pass")[0][0] == pass && name(s, &line[0][0]) == f
    };
    let first = steps.iter().find(|s| of(s, "simp", "plusTwo")).unwrap();
    let change = with(first, "change")[0];
    assert_eq!(change[1], "base");
    let after = change.iter().rposition(|w| w == "fn").unwrap();
    let nums = |code: &[String]| code.iter().filter(|w| *w == "nat").count();
    assert_eq!((nums(&change[..after]), nums(&change[after..])), (1, 1));
    let put_in = with(first, "body");
    let put_in = put_in.iter().find(|b| name(first, &b[0]) == "twice");
    let of_body = declared(put_in.expect("`twice`'s body"));
    let copies = with(first, "copies")[0];
    let copied = copies[1..]
        .chunks(2)
        .filter(|c| of_body.contains(&c[1].as_str()));
    assert!(copied.count() >= 1, "{copies:?}");
    assert!(with(first, "did").iter().any(|d| d[0] == "put-in"));
    let names = with(first, "name");
    let twice = names.iter().find(|n| n[1] == "twice").unwrap();
    assert!(
        with(first, "arity")
            .iter()
            .any(|a| a[..] == [twice[0].clone(), "2".into()])
    );
    for s in steps.iter().filter(|s| !with(s, "same").is_empty()) {
        assert_eq!(s.len(), 3, "{s:?}");
    }
}

/// A copy of a function names what it's a copy of, with both bodies, and the type of an instance's variable has one constructor.
#[test]
fn a_copy_has_the_function_that_it_is_of() {
    let Some(steps) = steps("copy") else {
        return;
    };
    // (the simplifier goes over the copy itself then: of that one the step has the code before and after)
    let specialize = steps
        .iter()
        .filter(|s| with(s, "pass")[0][0] == "specialize");
    let specs = specialize.flat_map(|s| with(s, "spec").into_iter().map(move |l| (s, l)));
    let mut found = 0;
    for (s, l) in specs.filter(|(s, l)| name(s, &l[1]) == "total") {
        assert!(name(s, &l[0]).starts_with("total._at_.ofThree"));
        let bodies = with(s, "body");
        assert!(l.iter().all(|f| bodies.iter().any(|b| b[0] == *f)), "{s:?}");
        found += 1;
    }
    assert_ne!(found, 0);
    let only = steps
        .iter()
        .flat_map(|s| with(s, "mk").into_iter().map(move |l| name(s, &l[1])));
    assert!(only.into_iter().any(|ctor| ctor == "Shown.mk"));
}

/// What's said of a variable by its number is said of one alone: no number is declared twice, but by the code before and after.
#[test]
fn a_number_is_of_one_variable() {
    let Some(steps) = steps("number") else {
        return;
    };
    let mut bodies = 0;
    for s in &steps {
        let mut seen: BTreeSet<&str> = BTreeSet::new();
        for change in with(s, "change") {
            let after = change.iter().rposition(|w| w == "fn").unwrap();
            for code in [&change[..after], &change[after..]] {
                let all = declared(code);
                let each: BTreeSet<&str> = all.iter().copied().collect();
                assert_eq!(all.len(), each.len(), "{s:?}");
                seen.extend(each);
            }
        }
        for body in with(s, "body") {
            for x in declared(body) {
                assert!(seen.insert(x), "{x} twice: {s:?}");
            }
            bodies += 1;
        }
        for word in ["arrow", "mk", "inst", "former", "held", "held-after"] {
            for said in with(s, word) {
                assert!(seen.contains(said[0].as_str()), "{word} {said:?}: {s:?}");
            }
        }
    }
    assert!(bodies > 10, "{bodies}");
}
