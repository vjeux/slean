# Glossary

Terms used across the book, for Lean 4 v4.36.0 and slean. Each entry matches the definition given where the term first appears.

### ABA problem

A failure in which a check that compares only a value or an address concludes that nothing changed, although the thing it names changed and came back. With addresses, a freed block reused by a new object makes the new object look like the old one.

### allocator page

In slean's allocator, a 64 KiB part of a segment whose blocks all have one size class. It is a unit of the allocator, independent of the operating system's page size (4 KiB on the Linux x86-64 configuration this book measures).

### alpha-equivalence

Equality of terms up to the names of their bound variables. Lean represents bound variables by de Bruijn indices, and `Expr.eqv` decides alpha-equivalence while also ignoring binder annotations.

### and-inverter graph

A circuit built only from two-input AND gates and negations, written AIG. `bv_decide` bit-blasts a bit-vector goal into one before converting it to clauses.

### antiquotation

A hole in a syntax quotation, written `$x`, that splices in a syntax value at that point. Pattern-matching a quotation binds its antiquotations to the matched parts.

### assignment

The term a metavariable stands for once it is known, recorded in the metavariable context. Instantiating a term replaces each assigned metavariable with its assignment.

### atom

A syntax tree leaf that holds a token taken literally, such as `def`, `:=` or `+`, with its source information.

### bit-blasting

Translating an expression over fixed-width bit vectors into a boolean circuit, one variable per bit, so that a SAT solver can decide it.

### borrowed parameter

A parameter that a function only reads while it runs: the caller keeps its reference and the duty to release it. Lean source writes it `@&`, and the C header names it `b_lean_obj_arg`.

### boxed value

A value represented as one machine word of type `lean_object *`: either the address of a heap object or an immediate. Object fields, closure arguments and polymorphic arguments hold boxed values.

### `_boxed` entry point

A compiled variant of a function that takes every argument as an owned boxed value, unboxes scalar arguments, calls the original, releases the arguments the original borrows and boxes a scalar result. Closures point at it, because whoever applies a closure passes every argument owned and boxed.

### choice node

A syntax node of kind `choice` that holds two or more parses of the same input, produced when alternatives of a syntax category succeed with the same length and priority. The elaborator tries each reading.

### closure

A function value that pairs code with the values it captured. At run time it is a heap object with the tag `Closure` that holds the address of the function's code, the number of arguments the code expects, the number already fixed, and those fixed arguments. In the evaluation-based kernel (Chapter 6), a closure is a lambda's body paired with its evaluation environment.

### compacted region

A block of Lean objects written out contiguously, as in an `.olean` file, so that it can be mapped or loaded back as a whole. Its objects are persistent and go away only with the region.

### compare-and-swap

An atomic instruction that replaces a value in memory only if it still equals the value the thread expects, and otherwise reports the value it found.

Aliases: CAS

### computed field

A field of an inductive type's values that Lean computes when a value is built and stores in the object, such as the hash of a `Name`, so that reading it costs one load.

### `ConstantInfo`

The kernel's record of one declaration, with one constructor per kind: axiom, definition, theorem, opaque constant, quotient constant, inductive type, constructor or recursor.

### constructor

One of the ways to build a value of an inductive type, such as `List.cons`. In the ordinary boxed representation of a runtime-relevant inductive type, a constructor without object or scalar fields is an immediate, and any other is a heap object whose tag is the constructor's index; the compiler also erases proofs, unboxes some one-field wrappers, and gives built-in types such as `Nat` representations of their own.

### consumer node

In type class resolution, a partial application of an instance that waits for answers to its own subgoals before it can produce an answer.

### de Bruijn index

A number that identifies a bound variable by how many binders lie between the occurrence and the binder that introduces it, counting from 0 for the innermost.

### declaration

A named, typed constant in an environment: a definition, theorem, axiom, opaque constant, inductive type, constructor, recursor or quotient constant.

### default instance

An instance that the elaborator uses for a type class problem still unsolved after other progress stops, such as `Nat` for a numeral of unknown type.

### definitional equality

The equality Lean's type checker decides: two terms are definitionally equal when reduction, unfolding definitions and applying the other reduction rules bring them to the same form, or when a rule such as proof irrelevance or eta identifies them. Definitionally equal terms can replace each other without any proof.

### delaborator

The part of Lean's pretty printer that turns an elaborated term back into syntax, choosing names, notation and which implicit arguments to show.

### delayed assignment

An assignment that records a metavariable `?m` as standing for another pending metavariable `?n` with a list of free variables to abstract over; it takes effect once `?n` is fully solved.

### discrimination tree

A trie over terms flattened into sequences of keys, used to find the stored terms, such as instances or `simp` lemmas, that might match a given term; candidates are then checked by unification.

### e-graph

A data structure that represents many equal terms compactly, as classes of equal terms closed under congruence. `grind` keeps the terms and equalities it knows in one.

### E-matching

Finding instances of a lemma's pattern among the terms of an e-graph, up to the equalities the e-graph records.

### elaborator

The part of Lean that turns parsed syntax into fully explicit terms and declarations: it resolves names and notation, inserts implicit arguments, solves metavariables and runs tactics.

### environment

The declarations, and the state of environment extensions, that a Lean file can see: everything it imports plus everything it has added so far.

### environment extension

Per-environment state that commands add to and later commands read, such as the simp set, the instance table or notation. A persistent extension saves each module's entries and rebuilds its state from them when the module is imported.

### exclusive

Of an object: having a single-threaded reference count of exactly 1, so that an update may write into the object in place. The runtime's test is `lean_is_exclusive`; a multi-threaded object is never exclusive.

### `Expr`

The type of Lean's terms, with twelve constructors: bound and free variables, metavariables, sorts, constants, applications, `fun` and `∀` binders, `let`, literals, metadata and projections. Each node caches a hash and flags such as whether it contains free variables.

### `FileMap`

A source text together with the byte offset at which each of its lines starts, plus a final end-of-text entry. It converts a byte offset into a line and a column by binary search over these offsets, then a count of characters.

### formatter

The last stage of Lean's pretty printer, which turns syntax into a `Format` document of text, groups and line breaks. Lean derives a formatter for a parser built from combinators with registered formatters; other node kinds get hand-written ones.

### free variable

A variable of the surrounding context, represented as `fvar` with a unique identifier and declared, with its name and type, in a local context.

### `fun_cases`

A tactic that splits a goal into the cases of a function's definition, using the function's generated case-analysis principle. Given only the function, it chooses a call of that function from the goal and its hypotheses.

### generator node

In type class resolution, the node for one distinct subgoal, identified by its table key, that tries the matching instances one at a time in the order resolution assigns them.

### goal

A metavariable not yet filled in, together with its target type and the local context of hypotheses available for filling it. When the target type is a proposition, filling the goal means proving it.

### heap

In an allocator, the set of segments and pages that one thread allocates from. slean gives each thread its own heap; the heap of an exiting thread is abandoned, and a thread that later needs a heap can adopt it.

### heartbeat

One unit of Lean's per-thread work counter. Stock Lean charges one per small-object allocation, plus a few operations that allocate nothing, and checks the count against `maxHeartbeats`.

### higher-order pattern

A unification problem in which a metavariable is applied to distinct free variables, such as `?m x y`; it has at most one most general solution, obtained by abstracting those variables.

### huge page

A page of physical memory larger than the base page, mapped with a single translation entry: on the Linux x86-64 configuration this book measures, 2 MiB instead of 512 pages of 4 KiB. Linux can provide them as transparent huge pages, which a program requests with `madvise`, as well as through explicitly reserved pools.

### hygiene

The property of a macro system that identifiers introduced by a macro cannot capture, or be captured by, identifiers at the place where the macro is used. Lean implements it with macro scopes.

### hypothesis

A named local variable or fact in a goal's local context, such as `h : a = b`, available when proving the goal.

### ident

A syntax tree leaf that holds an identifier: its raw text, the name it denotes, its source information, and any global names pre-resolved for it by a quotation.

### immediate

A one-word value whose lowest bit is set to 1: a small value n, such as a natural number below 2⁶³ on a 64-bit (LP64) platform or the index of a constructor without fields, stored as `(n << 1) | 1`. It needs no heap object and has no reference count.

Aliases: boxed scalar

### import image

In slean, the finished environment of an import, saved as a compacted region that references the imported modules' regions and sealed under a per-user key, and mapped back by a later process whose imports, options, files and binary are identical.

### import level

How much of a module an import brings in under Lean's module system: `all`, `public`, `privateAll`, `private` or `none`. `public` and `privateAll` are incomparable; a module reached by several import paths takes the join of what the paths require, so one path requiring `public` and another `privateAll` give `all`.

### instance

A declaration that provides a value of a type class, such as `instAddNat : Add Nat`. Type class resolution finds instances to fill instance-implicit arguments.

### `instantiateMVars`

The function that replaces the assigned metavariables in a term with their assignments. It returns the term itself when there is nothing to replace; otherwise it may return an existing term as it is, such as an assignment that needs no further work, or build new parent nodes around the replaced parts while reusing unchanged subterms.

### join point

A local block of code inside a compiled function, with parameters, that the rest of the function jumps to with `goto` instead of calling a separate function. Lean's compiler uses join points for code shared by several branches.

### kernel

Lean's small trusted type checker. It independently checks each declaration submitted to it, such as each new declaration of the file being elaborated; importing a module reuses its compiled declarations without asking the kernel to check them again.

### leading parser

A parser in a syntax category that starts a construct, such as an identifier, a literal or `fun`. Pratt parsing runs one leading parser and then any number of trailing parsers.

### locally nameless

The representation of terms in which variables bound inside a term are de Bruijn indices and every other variable is a free variable, identified by a unique identifier and declared in the local context.

### longest match

The rule by which a syntax category chooses among its candidate parsers: all run from the same position, and the result that gets furthest wins, then success, then priority.

### loose bound variable

A bound variable index that points past the binders of the term it occurs in. Functions that work in a local context, such as `inferType`, expect terms without them.

### LRAT certificate

A proof that a set of clauses is unsatisfiable, written by a SAT solver as a sequence of derived clauses with hints, so that a small checker can confirm it without trusting the solver.

### macro

A rewrite of one syntax node into another, registered for a node kind and applied before elaboration. Expansion repeats until no macro applies.

### macro scope

A number attached to the identifiers that one macro expansion introduces. With a single scope, it is encoded into the name as `x._@.<module>.<uniq>._hygCtx._hyg.<scope>`; names can also carry several scopes. Names with different scopes never match each other.

### `maxHeartbeats`

The option that bounds the heartbeats one command may charge, counted in thousands. Its default of 200,000 allows 200 million heartbeats, and 0 removes the limit.

### metavariable

A placeholder, written `?m`, for a term that is not known yet, with its own type and local context. Elaboration and tactics fill it in by assigning it.

### `ModuleData`

The compiled content of one part of a module, as stored in one of its files, such as the `.olean`: its imports, its constants and their names, auxiliary constant names, and each environment extension's entries.

### motive

The function that describes how a goal depends on the value being eliminated, in an elimination such as `subst` or an application of a recursor. Eliminating the value means applying the motive to its replacement.

### multi-threaded count

A negative reference count, −n for n owners outside the sticky band, which the runtime updates with atomic instructions because more than one thread can see the object. `lean_mark_mt` converts a value's single-threaded counts before the value crosses threads.

### notation

A command that declares new syntax together with its meaning, such as `infixl:65 " + " => HAdd.hAdd`. It expands into a `syntax` declaration, a macro and an unexpander for the pretty printer.

### object header

The first 8 bytes of every Lean heap object: the 32-bit reference count `m_rc`, the 16-bit size field `m_cs_sz`, the byte `m_other` and the tag byte `m_tag`.

### occurs check

The test that refuses to assign a metavariable a term that contains the metavariable itself, as in `?m =?= Nat.succ ?m`.

### `.olean` file

The compiled form of a Lean module: its declarations and environment-extension data, stored as a compacted region that importing modules map or load.

### owned parameter

A parameter for which the function receives one reference and must eventually release it, store it or pass it on. The C header names it `lean_obj_arg`, a standard object argument.

### parenthesizer

The stage of Lean's pretty printer that inserts the parentheses that precedence requires, so that the printed text parses back to the same tree. Lean derives one for a parser built from combinators with registered parenthesizers; other node kinds get hand-written ones.

### parser combinator

A function that builds a parser from other parsers, such as sequencing `p >> q`, the alternative `p <|> q` or `many p`. Lean's grammar is written entirely with combinators.

### parser extension

The part of the environment that holds the grammar: the token table, the node kinds, and the syntax categories with their parsers. Imports and `syntax` commands add entries to it.

### `ParserDescr`

A data structure that describes a parser as a tree of combinator names, symbols and category references. `syntax` commands produce one, and `compileParserDescr` turns it into a parser.

### persistent

Of an object: having the reference count 0. A persistent object is never counted and never freed on its own; the objects of a compacted region are persistent.

### postponement

The elaborator's deferral of a subterm it cannot elaborate yet, for example because its expected type is still unknown: it creates a synthetic metavariable and resumes the subterm later.

### Pratt parser

A top-down operator precedence parser, after Vaughan Pratt: it parses one leading construct and then extends it with trailing operators while their precedence allows. Lean parses every syntax category this way.

### precedence

A number that controls grouping: a parser at precedence p runs only where the context accepts p, and records p for the operator that follows. Lean names conventional levels such as `min` (10) and `max` (1024); contexts below `min` exist, and the top of a term is parsed at 0.

### proof irrelevance

The rule that any two proofs of the same proposition are definitionally equal, even when they do not reduce to the same term. The type checker can therefore compare the types of two proofs instead of their bodies.

### purge

Returning the physical memory of free allocator pages to the operating system while the range stays mapped, done on Linux with `madvise(MADV_DONTNEED)`. A purged page faults back in, zero-filled, when it is next touched.

### quotation

A syntax literal, written `` `(…) ``, that builds a syntax tree in a macro or metaprogram. Its identifiers receive the current macro scope and the global names they resolve to at the quotation's site.

### recursor

The elimination principle Lean generates for each inductive type, such as `Nat.rec`: the primitive way to define a function by cases and structural recursion on that type. Definitions written with pattern matching and recursion are compiled to the kernel through recursors and related constructions.

### reference count

The number of owners of an object, stored in its header's `m_rc`. A positive count is single-threaded, 0 means persistent, and an ordinary negative count −n records n owners of a multi-threaded object; counts in the sticky band, the most negative values, no longer record an owner count.

### region archive

In slean, one file per library directory that holds every region file under it at page-aligned offsets, with each source file's identity, so that an import maps regions from one open file. An entry whose source file has changed is read from the file instead.

### reset and reuse

A compiler optimization: when a function consumes an exclusive constructor object and builds one of the same size, the compiled code writes the new fields into the old object instead of freeing it and allocating another.

### resident set size

The physical memory a process holds at a given moment. Its peak is a high-water mark, not current use.

Aliases: RSS

### root

A reference held outside the heap, such as a local variable, as opposed to a heap edge, a reference stored in an object's field.

### segment

In slean's allocator, a 4 MiB mapping aligned to 4 MiB and divided into 64 allocator pages, with the pages' bookkeeping at its start. Masking an address's low 22 bits finds its segment.

### size class

One of the block sizes an allocator serves; a request is rounded up to its class. slean's allocator has 168 size classes, up to 32 KiB.

### `SMap`

Lean's two-stage map, used for the environment's constants: a hash map filled during import, then a persistent map on top of it for the declarations added afterwards.

### smart unfolding

Unfolding a function defined by structural recursion to its `match` rather than to the recursor applications it compiles to, through an auxiliary definition.

### `SourceInfo`

The position information of a syntax tree element: `original` for text read from the file, with its byte range and surrounding whitespace; `synthetic` for syntax built by a macro, with a range for messages; or none. Leaves carry it from the parser; nodes have one too, which the parser leaves empty.

### sticky band

The most negative reference counts, from `LEAN_RC_STICKY_DROP` down to `INT_MIN`, which no longer record an owner count. A decrement at or below `LEAN_RC_STICKY_DROP` never frees the object, and an increment at or below `LEAN_RC_STICKY` no longer changes the count; the two thresholds differ, so a count in the band can still move before it settles.

### `subst`

A tactic that eliminates a local variable using an equation between that variable and a term not containing it, replacing the variable by the term everywhere in the goal.

### sweep

In slean's allocator, a pass over a heap that collects the blocks other threads freed into it, returns empty pages to their segments, and moves entirely free segments to a pool shared by all heaps.

### syntax category

A family of parsers for one kind of construct, such as `term`, `command` or `tactic`, with tables of leading and trailing parsers indexed by their first token. Libraries can declare new categories.

### syntax node kind

The name that labels a syntax node, such as `Lean.Parser.Command.declaration` or `«term_+_»`. Macros and elaborators are registered by kind.

### syntax stack

The stack in the parser state onto which each parser pushes the syntax it builds; a node constructor pops its children from it.

### syntax tree

The parser's output, a value of type `Syntax`: nodes with a kind and children, atoms, identifiers, and `missing` where parsing failed.

### synthetic metavariable

A metavariable created for a pending problem, such as an instance argument or a postponed subterm, that a dedicated procedure solves rather than unification.

### tabled resolution

A search over rules that memoizes each subgoal with the answers found so far and the consumers waiting for more, so that a repeated subgoal is solved once and cycles among finitely many subgoals do not loop. It does not make a search that keeps generating new subgoals terminate. Lean's type class resolution works this way.

### tactic

A program that transforms proof goals, such as `intro`, `rw` or `simp`. A proof written `by …` runs tactics during elaboration to build a proof term.

### tag

The byte `m_tag` of an object header. Values 0 to 243 are constructor indices, and 244 to 254 name the runtime's built-in kinds, such as closures, arrays, strings, thunks and tasks.

### task

A computation that may run on another thread, a value of type `Task α`, created for example by `Task.spawn`. Its value becomes available once the computation finishes.

### thread-local storage

Memory of which each thread has its own copy. In the runtimes this book describes, each thread's heartbeat counter lives there, and slean keeps it next to the thread's allocator heap pointer.

Aliases: TLS

### thunk

A computation that runs at most once, when its value is first needed, and keeps the result, a value of type `Thunk α`.

### token cache

A one-entry cache in the parser state of the last token read, with its start and end positions, so that a token peeked at and then consumed is read only once.

### token table

A trie of every symbol and keyword the current grammar knows. The tokenizer takes the longest token that prefixes the input, unless a longer identifier starts there.

### trailing parser

A parser in a syntax category that continues a construct already parsed, such as `+ b` after `a`, or function application.

### transparency mode

The setting that decides which constants reduction may unfold, ordered `none`, `reducible`, `instances`, `implicit`, `default` and `all` in Lean v4.36.0.

### traverser

A zipper over a syntax tree: the current node plus the path of parents and child indices above it, so that a walk can move up and down and edit nodes in place.

### trie

A tree that stores keys by their units, one unit per edge, so that finding every stored key that prefixes an input takes one walk from the root. Lean's token table is a trie over the bytes of UTF-8 strings.

### type class resolution

The search that fills an instance-implicit argument by finding instances whose types match the required class application, trying instances and their own arguments recursively.

### unification

Solving an equation between terms by assigning metavariables so that both sides become definitionally equal; in Lean, part of `isDefEq`.

### universe level

The index of a sort in Lean's hierarchy of types: `Prop` is `Sort 0` and `Type u` is `Sort (u + 1)`. Levels are built from 0, successor, `max`, `imax` and level variables.

### UTF-16 position

A position counted the way the language server protocol counts: lines from 0, and columns in UTF-16 code units, so a character outside the Basic Multilingual Plane counts as two.

### weak head normal form

The form of a term reduced only until its head can reduce no further: a sort, a binder such as `fun` or `∀`, or an application whose head does not unfold. Checking definitional equality reduces terms to this form step by step.

Aliases: WHNF
