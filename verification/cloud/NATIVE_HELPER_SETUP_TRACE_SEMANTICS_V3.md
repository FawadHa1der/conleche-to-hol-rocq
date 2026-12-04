# Pure selected helper setup and trace semantics — V3

This increment implements conditional, in-memory semantic checks for the
frozen helper source scope. It does not read build outputs, authenticate a
default/stage audit, inspect a capability, instantiate an artifact registry,
or start a process/lock. All actual prerequisite and runtime anchors remain
null. `full_port_complete=false`.

`native_helper_semantics_core_v2.py` implements the selected fast-header
grammar, typed hashes, Name comparison, exact JSON types and ordered trace
trees. `native_helper_setup_trace_semantics_v3.py` derives setup values and
saved module/C-object/executable metadata expectations. Neither accepts an
expected dependency hash, arbitrary hash/provenance callback, supplied trace
leaf, or output-selected context.

The constructor takes explicit owned package/config/source buffers, fixed
targets, hypothetical canonical package roots, optional artifact-byte buffers,
and separately typed ToolFacts/capabilities. It copies these values, builds the
frozen V2 source Catalog, and reruns the independently reviewed singleton
context resolver. It does not accept a caller's context ledger as authority.
Inputs still require independent external authentication before any actual
use. Fixture acceptance is not source/build provenance.

## Implemented interfaces

| Interface | Conditional result |
|---|---|
| `Semantics.derive_setup(module_key)` | Exact JSON value from the source-derived context and flagged import graph; no artifact bytes, capability or ToolFacts required. |
| `Semantics.check_setup(module_key, raw_json)` | Strict JSON equality against that derived value, including omitted optional keys and primitive Bool/Nat/String distinctions. |
| `Semantics.derive_trace(kind, key)` | Ordered dependency tree for `module`, exported C `object`, or a fixed selected `executable`; all artifact leaves are recomputed from source-addressed owned bytes. |
| `Semantics.derive_outputs(kind, key)` | Recomputed descriptor set/order from own output bytes; module output shape requires an explicit complete primitive-Boolean capability map whose values agree across this one selected runtime. |
| `Semantics.check_trace(kind, key, raw_json)` | Exact current nonsynthetic metadata shape, derived root hash, exact serialized input tree and byte-backed descriptors. Logs are retained but never accepted as warnings or build success. |

The source-context calculation proved no precompilation/shared/plugin/library
extra-dependency route is reached by the fixed 560/442 helper closure. This
increment consequently rejects such routes, custom compiler/link arguments,
postponed compilation and nondefault backends. Setup `dynlibs` and `plugins`
are therefore exactly empty; an inserted eager Lake plugin is rejected rather
than treated as an untraced escape. General plugin/shared-library and deferred
IR validators from the broader design remain unimplemented. They are not
needed for these particular fixed targets.

## Import, setup and trace rules

The header parser retains every ordered import's exported/meta/all flags.
Absent `prelude`, both implicit Init records are kept, and both are exported.
Ordinary module imports are not exported; legacy imports are. Nested ordinary
comments and line comments are handled, while doc comments stop the header.
The admitted identifiers are the pinned source catalog's ASCII string Name
components. Escaped/Unicode module names, ambiguous keyword-prefix forms,
unsupported whitespace and malformed imports fail closed; this is explicitly
a restricted translation, not a claim to parse all Lean syntax.

The setup walk retains separate all-import and meta-reachable visited sets,
preserves direct all-import paths against demotion, and uses the pinned module
system's nested artifact path arrays. The transitive enqueue closure retains the
original root module's `nonModule` value through every traversed child; it does
not recompute that parameter from a child header. `imports` is omitted, not null;
`package` is present for these nonbootstrap packages. Options preserve exact
typed values and source override precedence.

Import hash recurrences preserve duplicate header occurrences, empty groups,
ordered local imports and source-defined `withoutInputs` collapsing. Options
fold in Name.quickCmp order, including hash ties resolved structurally.
Pure String/Bool/Name/Option hashes include the correct outer mix; specialized
Array hashing folds element pure hashes from 1723. Each `addPureTrace` caption
is exactly `caption + ": " + toString(value)`. Bool, Name, Option String and
Array String rendering follows the selected `ToString` dictionaries: e.g.
`isModule: true`, `Module.name: A.Root`, `Package.id?: (some Pkg)`,
`Module.leanArgs: #[]`, and
`traceArgs: #[-O3, -DNDEBUG, -DLEAN_EXPORTING]`. String array values are not
quoted by this dictionary. Option rendering uses the exact four-character
`Char.isWhitespace` test and source-defined parenthesis heuristic. Captions
are compared in serialized input trees but are not mixed into dependency
hashes; correcting captions does not change those hashes. The existing 23 independent
C++-source-derived byte-hash vectors are retained as fixtures; none is a native
Lean execution result. The core retains a large-Nat Name collision fixture to
exercise the structural comparator after equal cached hashes.

Native object derivation retains both Lean leaves and the ambient nil wrapper.
The selected Linux no-export linkInfo alias still resolves to exported C
objects with `-DLEAN_EXPORTING`. Executable objects are root first and then
source-derived ordered, deduplicated transitive imports. Returned artifact
content leaves do not substitute their producer's dependency hash. The checker
does not, by itself, recursively accept every producer metadata record: a
future complete audit must call these checks over the independently established
whole artifact/facet graph and preserve source/tool/phase identities.

## Exact path strings are source projections

The root parameters are explicitly hypothetical until future authenticated
stage/CLI/cwd evidence supplies them. They are not filled from observed setup
or trace JSON. Under the fixed CLI form, `mkLoadConfig` resolves `wsDir`, while
root `pkgDir` defaults to `wsDir / "."`. Materialized Git dependencies instead
run `resolvePath?` on their package directories. `FilePath.normalize` retains
`.` components and `FilePath.join` concatenates them.

For a hypothetical root `/hypothetical/p`, default root-module source captions
are `/hypothetical/p/./././A.lean`; root artifact/setup paths are
`/hypothetical/p/./.lake/build/...`. A canonical dependency directory `d`
produces default source captions `d/././B.lean` and artifacts `d/.lake/build/...`.
A library's explicit `tests` or vendor source directory replaces its final
default `.` join. These display strings are derived separately from the
canonical, source-addressed keys used to retrieve owned byte buffers.

No observed setup string is normalized into a match. Exact projected strings
are compared. This source relation is not a filesystem alias, realpath, inode,
symlink-safety or current-directory authentication claim. Additional FilePath,
CLI, loader/materializer and path-helper source bytes are pinned in the
companion additional-source index.

## Unimplemented authority and runtime boundaries

`ToolFacts` holds a githash matching the selected commit and explicitly supplied
`versionStringCore`/target values. Opaque runtime getters are not invoked or
inferred from distribution labels. No ToolFacts means trace derivation fails;
no capability map means module output-shape validation fails. Synthetic facts
used by tests are not actual observations. A future caller must authenticate
them independently against the pinned full tool distribution and raw evidence.

The pure checks do not establish artifact provenance, compiler correctness,
code/data/ISA correspondence, memory-time semantics, inventory completeness,
unknown-file exclusion, final filesystem closure, worker/runner identity,
process/resource policy, completed default/stage/predecessor audits, source
immutability across a real build, or warning disposition. BuildTrace mtimes
are deliberately absent from this hash/input model; actual freshness and
filesystem identity checks remain separate. Arbitrary fixture bytes can have
consistent descriptors, which is why these checks cannot be build acceptance.

No dispatcher, worker, actual auditor or resource profile is implemented here.
All prior frozen artifact/context/design sources and the rejected semantics
V1 candidate remain byte-identical. Core V1 is preserved unchanged; V3 uses separately named corrected core V2. Any
source-corpus projection uses explicit hypothetical paths, no ToolFacts,
no artifact bytes and no capabilities, and is reported only as a source model.

## Preserved V1 rejection and bounded correction

The independent V1 review identified two substantive source-model defects:
its setup traversal used the current child's module status instead of the
captured root status, and its pure trace captions omitted rendered values.
All 21 original author fixtures passed despite these errors. V1 is preserved
as rejected evidence and must not be used for actual acceptance.

V2 changes only those setup/caption rules, adds the required typed rendering
helper, and rejects mixed capability Booleans across packages using one
selected runtime. The hash primitives, source context resolver, facet grouping,
source-addressed byte leaves, path projections and output descriptor rules
remain unchanged. Independent literal-caption oracles and both mixed
legacy/module traversal cases are added; 25 guarded author fixtures include
the 23 preserved source-derived byte-hash vectors. No fixture executes Lean,
Clang, Lake, a proof tool, a real lock or an artifact registry. Guards prohibit
filesystem/process/lock/registry access after retained source-buffer setup.

Additional pinned sources cover `addPureTrace`, the transitive traversal,
`ToString` Bool/String/Option/Array/Name, and `Char.isWhitespace` in both selected
versions. Capability values are still hypothetical inputs in fixtures, not
actual observations. All actual roots, capabilities, artifact registry,
default/stage audit anchors and runtime acceptance remain null/false.

## Preserved V2 rejection and header subset correction

V2 fixed the two V1 setup/trace defects, but independent review found two
accepted-wrong header cases in its reused core V1. The exact fast parser's
whitespace excludes vertical tab and form feed, whereas core V1 consumed
them. Also, fast whitespace skips the first ordinary comment body character
before nested-comment scanning, so the unusual immediate `/-/` opener can
cause a different header than generic nesting. The source/Catalog agreement
check cannot catch these cases because both old parsers shared the behavior.

V3 uses a separately named core V2. It rejects VT/FF at header whitespace
boundaries, and explicitly rejects `/-/` when entering an ordinary top-level
header comment. Normal nested comments and arbitrary characters inside line
or ordinary comment bodies retain their behavior. These are documented
fail-closed subset restrictions, not a claim to translate every fast-parser
input. No hash/Name/JSON/trace primitive changes. Semantics V3 otherwise only
redirects its core import from frozen semantics V2.

There are 27 guarded author fixtures, including eight VT/FF header positions,
accepted comment-body controls, the exact immediate-opener counterexample,
the earlier mixed import/caption regressions and 23 retained source-derived
hash vectors. Frozen V1 and V2 candidates and their diagnostic evidence remain
unchanged. No actual source-corpus projection or runtime semantic check has
been performed by this increment.
