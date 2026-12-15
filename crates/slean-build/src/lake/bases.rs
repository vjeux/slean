//! Fork-server bases (Space memory slean/in-process-lake-build-audit.md, Phase 2a): a warm `lean`
//! whose environment imported a list of modules serves a module whose import order starts with
//! exactly that list (its child extends the environment with the rest, as a fresh import of the
//! whole list would build it). For a plan, each root-package module's workspace imports in Lean's
//! order (`importModulesCore`: a post-order walk in header order; the toolchain's own modules
//! left out), the prefix of it made of dependency modules, and the bases that serve most of that
//! prefix work, chosen greedily. `SLEAN_LOG=import-bases=<file>` writes the report for a native
//! `lake build`'s plan.

use super::build::Plan;
use std::collections::HashMap;

/// Lean's import order of module `root`'s workspace imports (`root` itself left out).
pub fn import_order(plan: &Plan, root: usize) -> Vec<usize> {
    fn go(plan: &Plan, m: usize, seen: &mut [bool], out: &mut Vec<usize>) {
        for (_, r) in &plan.inputs[m].imports {
            if let Some(j) = *r
                && !seen[j]
            {
                seen[j] = true;
                go(plan, j, seen, out);
                out.push(j);
            }
        }
    }
    let mut seen = vec![false; plan.modules.len()];
    seen[root] = true;
    let mut out = Vec::new();
    go(plan, root, &mut seen, &mut out);
    out
}

/// A base: its modules (an import-order prefix) and how many root-package modules it serves.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Base<T> {
    pub modules: Vec<T>,
    pub serves: usize,
    /// The prefix imports it adds over the bases chosen before it.
    pub gain: usize,
}

/// Each root-package module's dependency prefix: the leading part of its import order made of
/// dependency modules.
pub fn dependency_prefixes(plan: &Plan) -> Vec<(usize, Vec<usize>)> {
    (0..plan.modules.len())
        .filter(|&i| plan.modules[i].pkg == 0)
        .map(|m| {
            let p = import_order(plan, m)
                .into_iter()
                .take_while(|&j| plan.modules[j].pkg != 0)
                .collect();
            (m, p)
        })
        .collect()
}

/// Up to `k` bases chosen greedily, each adding the most prefix imports served (a module is served
/// by the deepest chosen base on its path).
pub fn choose_bases<T: Clone + Eq + std::hash::Hash + Ord>(
    prefixes: &[Vec<T>],
    k: usize,
) -> Vec<Base<T>> {
    // The prefixes' trie: node 0 the empty prefix, each node after its parent.
    let mut parent: Vec<usize> = vec![0];
    let mut depth: Vec<usize> = vec![0];
    let mut symbol: Vec<Option<T>> = vec![None];
    let mut ends: Vec<usize> = vec![0];
    let mut child: HashMap<(usize, T), usize> = HashMap::new();
    for p in prefixes {
        let mut v = 0;
        for x in p {
            v = match child.get(&(v, x.clone())) {
                Some(&c) => c,
                None => {
                    let c = parent.len();
                    parent.push(v);
                    depth.push(depth[v] + 1);
                    symbol.push(Some(x.clone()));
                    ends.push(0);
                    child.insert((v, x.clone()), c);
                    c
                }
            };
        }
        ends[v] += 1;
    }
    let n = parent.len();
    // Each node's rank in the prefixes' order (a depth-first walk, children by symbol): equal
    // gains go to the first prefix in that order.
    let mut kids: Vec<Vec<usize>> = vec![Vec::new(); n];
    for v in 1..n {
        kids[parent[v]].push(v);
    }
    for ks in &mut kids {
        ks.sort_by(|a, b| symbol[*a].cmp(&symbol[*b]));
    }
    let mut rank = vec![0usize; n];
    let mut stack = vec![0];
    let mut next = 0;
    while let Some(v) = stack.pop() {
        rank[v] = next;
        next += 1;
        stack.extend(kids[v].iter().rev());
    }
    // How many prefixes pass through each node.
    let mut total = ends.clone();
    for v in (1..n).rev() {
        total[parent[v]] += total[v];
    }
    let mut chosen_node = vec![false; n];
    let mut chosen = Vec::new();
    for _ in 0..k {
        // `free`: the prefixes through a node with no chosen node below it on their path; a node's
        // gain is that many times its depth over its deepest chosen ancestor's.
        let mut free = ends.clone();
        for v in (1..n).rev() {
            if !chosen_node[v] {
                free[parent[v]] += free[v];
            }
        }
        let mut above = vec![0usize; n];
        let mut best: Option<(usize, usize)> = None;
        for v in 1..n {
            let p = parent[v];
            above[v] = if chosen_node[p] { depth[p] } else { above[p] };
            if chosen_node[v] {
                continue;
            }
            let gain = (depth[v] - above[v]) * free[v];
            if gain > 0 && best.is_none_or(|(b, g)| gain > g || (gain == g && rank[v] < rank[b])) {
                best = Some((v, gain));
            }
        }
        let Some((v, gain)) = best else {
            break;
        };
        chosen_node[v] = true;
        let mut modules = Vec::with_capacity(depth[v]);
        let mut u = v;
        while u != 0 {
            modules.push(symbol[u].clone().expect("a node below the root"));
            u = parent[u];
        }
        modules.reverse();
        chosen.push(Base {
            modules,
            serves: total[v],
            gain,
        });
    }
    chosen
}

/// The report `SLEAN_LOG=import-bases` writes for `plan`.
pub fn report(plan: &Plan, k: usize) -> String {
    let prefixes: Vec<Vec<usize>> = dependency_prefixes(plan)
        .into_iter()
        .map(|(_, p)| p)
        .collect();
    let total: usize = prefixes.iter().map(Vec::len).sum();
    let deps = plan.modules.iter().filter(|m| m.pkg != 0).count();
    let mut distinct: Vec<&Vec<usize>> = prefixes.iter().filter(|p| !p.is_empty()).collect();
    distinct.sort();
    distinct.dedup();
    let mut out = format!(
        "import-bases: {}: {} root modules, {deps} dependency modules; dependency-prefix imports over all root modules {total} (mean {:.0}); {} distinct prefixes, {} root modules with none\n",
        plan.ws.root().dir.display(),
        prefixes.len(),
        total as f64 / prefixes.len().max(1) as f64,
        distinct.len(),
        prefixes.iter().filter(|p| p.is_empty()).count()
    );
    let mut cumulative = 0;
    for (i, b) in choose_bases(&prefixes, k).iter().enumerate() {
        cumulative += b.gain;
        let last = b
            .modules
            .last()
            .map(|&j| plan.modules[j].name.to_string())
            .unwrap_or_default();
        out.push_str(&format!(
            "import-bases: base {}: {} modules (ends at {last}), serves {} root modules, +{} imports, {:.1}% cumulated\n",
            i + 1,
            b.modules.len(),
            b.serves,
            b.gain,
            100.0 * cumulative as f64 / total.max(1) as f64
        ));
    }
    out
}

#[cfg(test)]
mod tests {
    use super::*;

    /// spec 030 FR28: the greedy bases, the one
    /// serving the most prefix imports first; a module is served by the deepest chosen base on its
    /// path.
    #[test]
    fn bases_serve_shared_prefixes_first() {
        let prefixes = vec![
            vec![1, 2, 3],
            vec![1, 2, 3, 4],
            vec![1, 2, 3, 4],
            vec![5],
            vec![],
        ];
        let b = choose_bases(&prefixes, 3);
        // [1, 2, 3] serves three modules (9 imports), more than [1, 2, 3, 4] alone (2 × 4).
        assert_eq!(b[0].modules, vec![1, 2, 3]);
        assert_eq!((b[0].serves, b[0].gain), (3, 9));
        // Then [1, 2, 3, 4] adds one import for each of its two modules.
        assert_eq!(b[1].modules, vec![1, 2, 3, 4]);
        assert_eq!((b[1].serves, b[1].gain), (2, 2));
        assert_eq!(b[2].modules, vec![5]);
        assert_eq!(choose_bases(&prefixes, 9).len(), 3);
    }
}
