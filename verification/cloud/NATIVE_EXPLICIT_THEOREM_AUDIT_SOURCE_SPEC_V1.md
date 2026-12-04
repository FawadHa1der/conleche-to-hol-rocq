# External nightly theorem and compiled-trust audit: source specification V1

**Disposition: source specification and uncompiled alias candidate only.** No Lean process, kernel judgment, module loader, compiler, proof job, native provider observation, or actual audit has run for this packet. This is not an audit implementation or launch authorization. `full_port_complete=false`; original requirement D (both successful default audits) remains unmet. The retained default ConAgua Challenge failures are not waived by this separate explicit-target workflow.

## Authority and finite scope

This specification refines the frozen explicit-target workflow V1, its independent review `c2e8b6a694639b72f3916b28c5769064631f311a05837df4cf1a5a20193a2e07`, and root design review `d7d9922000fcbf2881297fb3335eb851fb660a75934f37076765de8f46897993`. It fixes statements, a structural interchange grammar, required independent graph calculations, selected API bindings, a CLI template, and unresolved compiled-trust obligations. It neither stages nor modifies either project. All paths mentioned as future run inputs are requirements, not current observations.

The exact main source is retained twice in the full project census, with identical SHA-256 `92929b2954450df89c868ece10a7d66b14c8b50582cf69108dc0e1d7b56e689b`. The complete census, including its 3,209 source/config snapshots, is rehashed by the packet's repository-only checker. A selective list of changed modules is not a replacement for that census.

Selected Lean/Lake authority is deliberately split:

* The 29 newly copied Lean source files and previously retained observer source snapshots are distributed source bytes authenticated against the retained nightly installation inventory, expected commit `c260aee449e6bda694d253413ba713249803b4cb`. They are not a separately verified Git checkout. Acquisitions record regular no-follow identities before and after each narrow copy and readback. No binary or library was read.
* The two C++ CLI sources, `src/shell/lean.cpp` and its explicitly identified helper `src/util/shell.cpp`, have a separate public Git authority. The retained exact commit object, each tree object along the path, and each blob are independently hash-recomputed. Root tree is `22859efb9ae2fc92162eb7f0f14bb3fbc22f6788`; helper blob is `c44fb301e6096637554fc8615bcf065c3884ecf6`. A private bare filtered shallow repository was used, with no checkout, credentials, hooks, global/system Git config, or upstream execution. Managed proxy/trust-store variables were retained on the successful retry; only names, never values, are recorded. The first DNS failure and a local helper-script NameError before any Git call remain preserved.
* Neither source authority authenticates the currently selected executable, loaded library, compiler flags, object/IR/olean provider, loader selection, or runtime behavior. Those gates stay open.

`source-anchors.json` binds exact bytes and line spans for each API claim below. It is an index into source, not a claim that the APIs were successfully called.

## Independently typed statements

The external file `NativeExplicitAuditV1.lean` has eleven fixed direct imports and deliberately has **no `module` header**. Its own namespace is `ConLeche.NativeExplicitAuditV1`. It states both propositions independently, preserving universe `w`, `V : Type w`, the `SetTheory V` instance, `pins : List NatOpPinSet`, every remaining argument and premise, the `.verified` mode, and the original result. The proofs are explicit applications:

```
@ConLeche.model_exists.{w} V inst pins ds env accepted
@ConLeche.no_False_declaration.{w} V inst pins chunks h
```

The model theorem has six binders in this order: `V`, the instance, `pins`, `ds`, `env`, `accepted`. Its result is `Nonempty (Model V env)`. The second theorem has five: `V`, the instance, `pins`, `chunks`, `h : jsonWithTheoremFalse chunks`. Its existential error result retains the full `builtinPreludeE`, `parseChunks`, `preparePrelude`, and `checkDecls .verified pins` program. No application may specialize a universe, infer away the instance, supply a fixed pin set, discharge a premise, or merely check the original theorem's name.

The original and alias names form the exact four-root list:

1. `ConLeche.model_exists`
2. `ConLeche.no_False_declaration`
3. `ConLeche.NativeExplicitAuditV1.model_exists_checked`
4. `ConLeche.NativeExplicitAuditV1.no_False_declaration_checked`

All four must resolve to `.thmInfo` with accessible proof values in `env.checked.get`. An axiom stub, opaque substitute, absent proof, missing name, elaboration error, or skipped root fails. `NativeExplicitAuditV1.lean` currently contains the aliases and fixed import frame only: **it has no emitter and cannot produce a successful audit transcript.** A later emitter is a separately frozen implementation requiring review and testing before any actual invocation.

For each pair, retain the raw `levelParams`, raw type, raw proof and original source statement bytes. Record three different comparisons, never conflate them:

* Raw structural identity preserves binder display names and exact universe parameter names. It may be false because the candidate names the instance `inst` while the original does not.
* Alpha-only type identity binds universe parameters by their ordered positions and erases only `lam`, `forallE`, and `letE` display names. It preserves arity, binder visibility, de Bruijn indices, level constructors, all constant identities, applications, let `nondep`, literals, projections, and all metadata. It performs no reduction, proof irrelevance, metadata stripping, or replacement of definitions. This comparison must be true. Unexpected metadata or implicit elaboration differences block this version and require explicit source review; they are not silently normalized away.
* Kernel judgments are separate observations. Check each proof term with `Lean.Kernel.check env {} proof`, require `.ok inferredType`, retain the inferred type, then require `.ok true` from `Lean.Kernel.isDefEq env {} inferredType declaredType`. Also check each declared type is well-typed and the original/alias types are definitionally equal after the explicitly recorded universe alignment. This is not achieved by pretty printing, pointer equality, or a hash. These extern-backed calls themselves depend on the still-open native provider gate.

Additionally require the alias proof's exact application spine after its six/five lambdas: the respective original constant at `Level.param w` with arguments `bvar 5 .. bvar 0` or `bvar 4 .. bvar 0`. Preserve the lambda domain/binder information and verify it against the independently declared type. No other leaf proof, inferred theorem statement, `sorryAx`, or alternate theorem is admissible. A different elaborated shape requires a new reviewed candidate, not a fallback success branch.

## Closed raw structural schema

`structural-grammar-v1.json` and the pure `source_spec_model.py` fix the constructor grammar. They are source-spec fixtures, not a Lean serializer or proof checker. Constructors are arrays with an exact string tag and exact arity. Structures are objects with exactly the named keys. Unknown keys, unknown constructors, duplicate JSON keys, nonfinite numbers, malformed UTF-8, unpaired surrogates, dropped fields, truncation, and trailing records are rejected. Every Nat, Int and UInt32 is a canonical ASCII decimal **string**, never a JSON float or machine-sized count; UInt32 additionally has its exact range. Booleans must be JSON booleans.

The semantic tree contains every selected source constructor:

* `Name`: anonymous, string component, numeric component. A pretty dotted name is display only; it cannot distinguish all structural names.
* `Level`: zero, succ, max, imax, param, mvar. Bound universe parameters retain ordered declarations; accepted closed declarations have no level metavariable or unbound parameter.
* `Expr`: bvar, fvar, mvar, sort, const with its ordered universe arguments, app, lam, forallE, letE including `nondep`, lit, mdata, proj including structure type and field index. Accepted closed declarations have no free variable, expression metavariable, or loose bound variable. Constants' universe application arities must match the referenced declaration. No hash, cached Expr.Data field, pointer, or `toString` substitutes for recursive constructor traversal.
* Literal: natVal and strVal. BinderInfo: default, implicit, strictImplicit, instImplicit.
* MData is the **ordered** KVMap.entries list, preserving duplicate entries if present. DataValue covers ofString, ofBool, ofName, ofNat, ofInt, ofSyntax. Syntax includes missing/node/atom/ident, exact SourceInfo, pre-resolved names, and the entire underlying Substring.Raw string plus byte positions. SourceInfo preserves original leading/trailing substrings, positions, and synthetic canonical flag. Syntax names are recorded but are not falsely treated as kernel constant references.
* ConstantInfo covers all eight cases: axiomInfo, defnInfo, thmInfo, opaqueInfo, quotInfo, inductInfo, ctorInfo, recInfo. Common fields are name, ordered levelParams, and type. Every case-specific field in `Declaration.lean` is included: proof/value, reducibility hint, safety or isUnsafe, mutual `all`, inductive counts/ctors/flags, constructor induct/cidx/counts, recursor counts/rules/k/isUnsafe, and quotient kind. Recursor rules include ctor, nfields and rhs. Generated/cached runtime fields of Name/Level/Expr are not part of this logical-constructor schema; their compiled implementations belong to the separate trust inventory.

The interchange is a record stream to avoid requiring one giant output allocation. Each line is valid UTF-8 JSON followed by LF, with duplicate-key rejection, no prefix/suffix logging mixed into it, and no unknown record kind. A later implementation must bind its exact canonical encoder before freeze; canonical form is UTF-8, no BOM, no insignificant whitespace, lexicographically sorted object keys by Unicode scalar order, schema-ordered arrays, JSON standard escapes with non-control scalars emitted directly. Its exact byte hash and record count are calculated independently by the supervising evidence collector, not trusted solely from the emitter. This version's Python encoder is a fixture reference for that format.

The future raw stream has this closed ordered shape:

1. One `header`: `schema="native_explicit_theorem_audit_raw_v1"`, `kind="header"`, frozen candidate/emitter and run-contract SHA-256, invocation nonce, exact four roots as Names, exact selected tool/source authorities, `mainModule`, and `universePolicy="ordered-alpha-only"`. Run identities are observed and crosschecked against the outer contract, not self-authenticated by echoing expected values.
2. One `constant` per complete checked environment entry: kind, strictly increasing stream index as Nat string, complete ConstantInfo, module-origin record (exact module index/name or explicit local), and source/provider identity reference. Use `env.checked.get.constants.toList` (SMap both stages), not `foldStage2`. Independently reject duplicate names, count discrepancies, missing providers, absent imported private companions, and incomplete graph closure. No theorem body may be represented by a cached axiom list.
3. Four `root` records in the exact list order: kind, root Name, declared type/proof references, universe bindings, raw equality result, alpha-only equality result, kernel check outcomes with raw inferred types, explicit alias-spine result or null for originals, stock axioms, independent uncached axioms, expanded structural dependency graph reference, and any errors. Every judgment is a tagged `ok`/`error` outcome, never a missing field defaulting to true.
4. One `compiledView` row for every constant in the same name order: kind, Name, safety, ordered extern entries, optional implementedBy, computedField tag, all matching csimp triples, raw regular/builtin initializer parameter options (including anonymous), derived IOUnit flags, and module origin. One separately ordered `compiledObligations` record binds the pending manifest of IR/native initializers, source/compiler evaluation, provider resolution, and replacement correspondence. An unknown obligation is explicitly open; getter absence is not completeness.
5. One `footer`: schema, kind, counts for all preceding row classes, exact-four-root completion bitmap, lists of errors and open gates, and `sourceAuditComplete` boolean. The boolean can be true only for a fully implemented source audit with all required rows/judgments present; it is not `proof_acceptance` or `full_port_complete`. Any open compiled/provider gate prevents compiled-trust acceptance. Clean process exit, collected stdout/stderr, and a final independent collector ACK over the complete byte stream are additionally required. A missing footer, early success-looking prefix, nonzero exit, or producer-reported success without ACK fails.

The stream object grammar, implementation of its Lean emitter, and full consumer remain **open implementation work**. The existing pure grammar validates structural values, not all these future transport record objects. That limitation is recorded in the machine-readable specification and prevents treating fixture success as an accepted audit.

## Independent proof-dependency and axiom audit

For each of the four roots, the axiom set must be exactly the three structural Names `propext`, `Classical.choice`, `Quot.sound`; require all three, no extras and no duplicates. Store the raw stock array order, then independently canonicalize the set for comparison. In particular, empty, partial, or `sorryAx`-containing lists fail.

`Lean.collectAxioms` is a required **crosscheck**, not the independent audit. Selected `CollectAxioms.lean` first consults imported exportedAxiomsExt metadata, and its fallback silently ignores a missing constant. `Expr.foldConsts` is itself an opaque function implemented by an unsafe pointer-set traversal. A new structural emitter must therefore pattern-match raw Expr constructors, and an external consumer must independently reconstruct edges from those serialized trees. Do not reuse a producer's edge list as the only source of dependencies.

Construct the uncached stock-semantics graph as follows. Traverse const names and proj typeNames; recursively traverse both app children, binder domain/body, all three let expressions, and the mdata expression. Bound variables, sorts, literal values, and metadata are serialized but add no stock fold-constant edge. For axiomInfo, include its name as an axiom and visit its type. For defnInfo/thmInfo/opaqueInfo visit type and value. For ctorInfo/recInfo visit type. For inductInfo visit type and every ctor. QuotInfo has no stock collector recursion. **Missing referenced constants fail**, unlike the stock function. Use a graph fixed point/visited set, not a recursive per-node axiom cache that can lose cycle information. Each root is solved over its complete reachable graph. Check all named roots exist before looking up cached results.

Also retain an expanded structural graph: all declaration types, values, mutual-group membership, inductive constructors, constructor parent, and recursor rule constructor/rhs references. Its purpose is to expose structure outside stock axiom traversal; its edges and reasons remain separate. Literal typing dependencies (Nat/String), universe arities, recursor validity and other kernel rules are recorded as required kernel/typechecker obligations, not falsely claimed to have been proved by a textual graph. Metadata names do not become logical axiom edges merely because they look like constants. An added or missing edge, unavailable raw body, differing stock/raw axiom set, or unsafe/partial declaration on a supposedly logical dependency path is a blocker until explained and reviewed.

Every graph node binds complete raw ConstantInfo and module/provider identity. The current source specification cannot assert that imported declarations have been freshly kernel-rechecked simply because CLI trust is zero: the importer and the proof checker are different mechanisms. Independently rechecking selected proof values against an authenticated environment is required; authenticating all imported primitive/axiom/inductive declarations and providers remains part of the full trust boundary.

## Compiled-trust inventory: separate acceptance

A three-axiom theorem report is not a correspondence proof for the compiled checker. Inventory the **whole imported environment plus external audit code**, then mark reachability separately for (a) the four logical roots, (b) the checker executable's compiled entrypoints, (c) audit/elaborator/compiler execution, and (d) initializers. A filtered logical dependency list cannot define the universe of potential compiled effects.

Selected getter bindings are precise but their scope must not be overstated:

| Mechanism | Source API/view | Required additional account |
| --- | --- | --- |
| unsafe/partial | ConstantInfo case safety/isUnsafe, `ConstantInfo.isUnsafe`, `isPartial` | Exact raw declarations and classification by reachability; no blanket safe-name allowlist. |
| implemented_by | `Lean.Compiler.getImplementedBy? env n` | Every source→replacement edge, ordered universe/type correspondence, transitive replacements and cycles, compiled callsites, representation assumptions and provider. Attribute validation checks type shape, not semantic equivalence. |
| extern | `Lean.getExternAttrData? env n` | Every ordered adhoc/inline/standard/opaque entry and backend; first-match selection, inline patterns and exact symbol/provider resolution. `isExternC` alone loses information. |
| computed_field | `Lean.Elab.ComputedFields.computedFieldAttr.hasTag env n` | Generated unsafe types/constructors/casesOn/projections, unsafeCast and all setImplementedBy mappings; tag presence alone is incomplete. |
| csimp | `(Lean.Compiler.CSimp.ext.getState env).map.toList` | Every from/to/theorem triple, exact theorem type/body/axioms and compiler phase/callsite where replacement applies; declaration order matters. Do not assume source equality implies installed replacement correctness. |
| initializers | `regularInitAttr.getParam?`, `builtinInitAttr.getParam?`, `isIOUnitRegularInitFn`, `isIOUnitBuiltinInitFn` | Preserve `some anonymous` distinctly from none, declaration/module order, IR-only/private entries, module initialization wrappers, native/IR provider and observed execution. |
| evaluation/loading | run_cmd/elabEvalCore, Eval, loadPlugin/loadDynlib, runInitAttrsForModules | All compile-time evaluation and plugin loading, generated temporary declarations, native_decide or similar proof-producing native reflection, dynamic loading and interpreter/native selection. |

**Initializer completeness remains open even after the getter view is emitted.** InitAttr's filterExport omits ordinary non-meta regular initializer entries from exported .olean metadata and records initialization in IR separately. `getInitFnNameFor?` and `hasInitAttr` return none/false for an anonymous IO Unit initializer. The future audit must authenticate the complete source/IR/native initialization manifest and its ordering by a separately reviewed method. This packet does not invent a complete runtime initializer-list API.

Likewise, a complete provider inventory needs full module private/IR closure, compiled symbols, interpreter/native selection, and observed loader providers. Unknown transformation mechanisms, unrecorded generated code, macros or tactics doing IO/evaluation, and unreviewed compiler/native primitives remain explicit blockers. A regex scan is only a candidate index and cannot establish absence or semantic coverage. The audit's own JSON formatting, constant enumeration, axiom crosscheck, kernel FFI and output functions are also compiled code subject to this account.

The five changed Main dependency sources and additional PtrEq module are included in `changed-dependency-source-facts.json`, with both version hashes and exact diffs:

* Kernel.Expr and Kernel.Name replace Init.Util import-all with the project's public PtrEq wrapper, and change pointer-equality callsites; Expr also changes withPtrEqDecEq arguments. Existing computed fields and csimp replacements remain relevant.
* Verify.Cached.DiscC3 adds `Expr.WScoped.of_not_hasFvar` to a finish invocation. Verify.Cached.KnotC adds the five projection lemmas/patterns for Ws facts. These are source changes, not observed successful nightly proof checks.
* Verify.Cached.ParInstall changes imports and pointer-equality calls. Unqualified names elsewhere may acquire different resolution through the changed imported wrapper; five changed texts do not exhaust affected compiled callsites.
* `ConLeche.Util.PtrEq` defines the generic safe logical wrapper `ConLeche.withPtrEq ... := k ()` with `implemented_by withPtrEqUnsafe`. Selected nightly Init.Util explicitly documents why a general safe wrapper is unsound for runtime equality when erased data such as `Prop` is present. The logical equality premise alone does not prove erased runtime representations imply logical equality. Each reachable specialization/callsite requires a concrete representation argument and compiled correspondence; comments asserting safety are not evidence of that result.

No source-only review here closes those representation/provider obligations. This is particularly material to the user's requested actual x64 correspondence, which remains separate from theorem statement checking.

## Exact imports and future CLI lane

The eleven direct imports are exactly the lines in `NativeExplicitAuditV1.lean`, in order. No broad `import Lean` is substituted. The non-module root requests full private imports: selected Environment import logic uses the non-module private global level across transitive references. This **expands** the provider/companion root closure; it does not avoid it. E7 is a separate audit-root projection, including all transitively required local and installed private/IR companions. E3–E6 build projections do not certify E7. The exact candidate hash/import list is handed to the projection author; future emitter changes that add imports require a new freeze and closure review.

The future direct selected-Lean invocation has this ordered template, with placeholders substituted from one root-approved run contract, not shell interpolation:

```
<absolute pinned nightly lean>
--trust=0
--threads=1
--root=<absolute fresh external audit directory>
-DElab.async=false
-Ddebug.skipKernelTC=false
-Dprofiler=false
-Dtrace.profiler=false
-Dtrace.profiler.serve=false
<absolute fresh external audit directory>/NativeExplicitAuditV1.lean
```

`--threads=1` requires the selected Linux build capability, which has not been observed in this task. Memory/heartbeat/time limits must be fixed in the later outer resource contract; this specification does not lower or replace existing proof-slot controls. Fixed arguments, exact environment (including search paths), current directory, config-free route if Lake env is separately used, observer ACK, executable/provider identities and all overrides must be authenticated before the run. The template is not itself a runnable permission.

Selected C++ shell source maps long options to Lean ShellOptions.process, enabling initializer execution before option processing. Selected Lean Shell source defaults output paths to none, but defaults trust to believer+1, hence explicit `--trust=0`. It merges `Internal.getOptionOverrides` into CLI options; the effective options must be observed and compared, never assumed from argv alone. `trace.profiler.output` must be absent, profiler/trace-profiler/serve false, Elab.async false, and debug.skipKernelTC false. Unknown or build-provided overrides block rather than silently weakening the contract. The exact `profiler`, `trace.profiler`, `trace.profiler.serve` Bool option declarations and `trace.profiler.output` String declaration are now bound to separately acquired Profile.lean and Trace.lean sources; debug.skipKernelTC is declared in the retained Environment.lean. An explicitly set empty output string is not accepted as absence: Frontend uses `get?` to select its writer. No successful CLI execution is claimed.

No output-producing CLI options are allowed: no `-o/--o`, `-i/--i`, `-c/--c`, `-b/--bc`, `--incr-save`, `--incr-load`, or `--incr-header-save`. Also disallow setup, plugin, load-dynlib, run, stdin, server/worker, dependency-only, print-prefix/libdir/version/help, profile/stats/debug and any extra positional argument. Forbid response/config/setup files and ad hoc option additions. Exact root/file bytes must be valid UTF-8, since Shell otherwise decodes source lossily. Assert the observed main module is `NativeExplicitAuditV1`, with no fallback `_stdin` identity.

These omissions select the source frontend path without its explicit olean/ilean/C/LLVM/incremental writers. They do **not** assert that imported initializers, macros or run_cmd have no IO effects. `run_cmd` compiles/evaluates an action and may generate in-memory IR. C++ enables initialization before dispatch. Actual no-artifact behavior therefore additionally requires an authenticated before/after write/membership audit over protected package/toolchain/build trees, a fresh external source directory and controlled evidence output sinks. No write to an upstream package or its existing build outputs is allowed; unauthorized writes or incomplete observation fail. Stdout/stderr are captured by the outer collector. The emitter may not open output files, spawn commands, mutate environment/options/search paths, load new modules/plugins, or produce artifacts. Those are implementation requirements, not established behavior of this alias-only candidate.

## Required next reviews and unresolved gates

The source-spec checker only rehashes retained repository inputs, verifies acquisition tree/blob evidence, checks exact candidate statements/imports, and runs synthetic grammar/graph/alias counterexamples. It never invokes Lean or accesses live prefixes. It must label every result source-only.

Before any actual audit: independently review this packet; implement and review the emitter/closed transport consumer without weakening this specification; finish E7 full private module/provider closure; authenticate actual selected tools/options/libraries and all staged artifacts; close initializer/evaluation/replacement/PtrEq correspondence obligations or retain them explicitly unresolved; obtain root's fresh serial/resource/launch clearance; then run, collect and independently audit evidence. Source pins, fixtures, aliases, axiom labels or a clean exit alone cannot satisfy these gates. All original project end-to-end Rocq/HOL/x64 requirements and the final audit remain in force.
