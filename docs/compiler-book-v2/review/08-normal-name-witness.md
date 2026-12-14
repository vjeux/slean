# A normal stock Name read at its preferred address and via fallback

`NatAddNormal.lean` (private referee evidence in `book-tools/.build/referee/`) constructs `Nat.add`, writes one data-only compacted region under key `NatAdd`, and twice reads that very same compiler-produced file with result type `Name`, keeping both results live. No file modifications, crafted data, plugin, or invalid access. The example is not an importable module.

```text
elan run leanprover/lean4:v4.36.0 lean -j1 --run book-tools/.build/referee/NatAddNormal.lean
stock v4.36, ordinary core Name: Nat.add; bytes=240; region sizes=240/240; file-mapped=true/false; two typed results=true; root hash=17073733886952259026; prefix hash=11442535297760353691; module key hash=14920412306791009563
```

Disk bytes before and after: `a501a8e39ae2b99bf5415cb228d77ec3d830a87a5dda016c32f8a6c2bd3cef02`. On this machine the first read obtained the preferred address; the second obtained the ordinary buffer. In both, the result printed as `Nat.add`. At stock `611c117bf`, `region_reader::read` translates the root into a return value on the slow path and `fix_constructor` assigns object-field values in the transient region. For this Name that is one non-immediate result plus three non-immediate object fields, not four changed words of the input file. This control checks normal loading and numerical provenance only; it is not a claim about untrusted inputs or proof correctness.
