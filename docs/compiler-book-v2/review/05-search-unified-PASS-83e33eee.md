# Chapter 5 — final manuscript sign-off

Checked stock v4.36.0 `611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9` and slean `2eeb24446a0d3c615e3f5a52de9c7bfd017ff85b`. I reproduced the `Shape` B vs A selection, both nested list results, and both printed discrimination keys, and checked the `getMatchLoop` executable path (non-root star in slot zero before the exact child). The final chapter distinguishes insertion order at one leaf from traversal among different leaves and distinguishes stability of candidate sorting from search success. Synthesis keys, local/same-depth metavariables, bounded versus infinite goal spaces, simp work vs successful rewrites, solver timeout vs heartbeat count, the direction of the per-node-charging bound, missing slices and their cache key are now correctly scoped. The historical counts (2,405/16,575/2,884 at 20k and 5n/11n/54n vs 4n/7n/26n) match the cited records; I did not rerun these experiments.

The proof/SAT discussion keeps the appropriate defensive abstraction: stock soundness theorems are about the Lean definitions, the proof term can rely on native evaluation, and the corresponding Rust implementation is compared with but not proved by the stock checker. Optional trimming and the difference between a checked refutation, the first solver’s witness, and a cached prior runtime are stated. There are no instructions for constructing malformed input or reproducing an attack. Three figure briefs have meaningful count/order examples. All eight listing groups passed pinned source comparison; all 34 destinations/43 occurrences passed in `05-search-verified-83e33eee.json` with no structural or object-proof findings.

- index `83e33eee5be9cfe54e83537dfe93adcca692ca8c3e82211f74bf615d6ead8af0`
- 01-ties `e90de77ccdd40bc3ccf9ad3e3e9d7d851a936d9249a487e906f870db2b480880`
- 02-heartbeats `1a1d9af378c272be26f299e3ff6022dd4726aa778ebc03e0685618bde10bbf39`
- 03-library-search-indexes `2529998cafa4ca1f634676f7c23d5a95046df3dd9eb27c90e1668ecb98303fbb`
- 04-sat-pipeline `6d65871ac1ae462da1e45689f73a1d38425302a8101e61f4e97ef7e1c75c5dee`

The final heading and output-label synchronization is present. Literal title and section labels, timeless prose, paragraph checks, mechanisms and finishing trade-offs pass. This approves the manuscript only.

**Verdict: PASS**
