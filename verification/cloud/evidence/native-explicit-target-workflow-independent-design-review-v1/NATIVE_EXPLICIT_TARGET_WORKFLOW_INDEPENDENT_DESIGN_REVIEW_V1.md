# Independent review of the explicit-target native design V1

**Disposition: the bounded design and retained-source census are clear for root design review.** No design-scope blocker was found. This does not clear implementation, a launch, the old default prerequisite, proof acceptance, native acceptance, or full-port completion. The next proposed scope is pure source projection and an exact external theorem-audit specification, subject to root authorization.

The reviewed design is `native-explicit-target-workflow-design-v1.json` at `df26a4aaaacf3660f2f39cd2fa1edf5d2992b304f7ab504c09214b659e78853e`, with its document at `b4450677cae7230363dcdd00889c2ef37acc4215d5d482332ef415565724b12e` and manifest at `b47ce7146cd963972698a46ccd9599b9e44764c7ccad136acae82da158688841`. It implements the *design scope* of root direction `9e97afd464413ebc71a505ac117c8106212501910d1029521033bd5a7c94bbfe`; it preserves the observer V2 root review `636f9dfbb2fa825cb9f1be654a83d79299b692671400495e290e07acb5c3c68a` as a source input with its old prerequisite intact.

## Independently checked retained sources

The reviewer read repository files only. No current upstream tree, native prefix, built object, runtime process, archive payload, proof tool, lock, or native command was inspected or executed. The author's capture and design-assembly entry points were not run.

The source checker authenticated all 3,227 members of the core census manifest, all six design-manifest members, the author's 3,254 retained-input rows, and the independently used review inputs: 3,263 distinct files in total. Every checked file was rehashed and had its identity rechecked after the calculations. Exact census directory membership and absence of aliases were checked. The retained source selection equals the two frozen inventories' complete `.lean` set plus each top-level `lakefile.toml`: 3,209 snapshots, 60,307,599 bytes.

A separately written Python token cursor reconstructed every admitted literal header from the full source bytes. It matched all selected import names, order, exported/meta/all flags, module/prelude flags, character and byte endpoints, ordinary import views, and raw header hashes. This is an independent implementation of the admitted subset, **not execution of the actual Lean parser**. Three positive boundary fixtures and twelve negative grammar fixtures passed. These fixtures exercise this source checker only, not future workflow auditors.

| Retained project | Lean headers | Module headers | Prelude headers | Explicit import occurrences | Bytes including TOML |
|---|---:|---:|---:|---:|---:|
| Standalone con-leche | 915 | 631 | 10 | 3,205 | 12,906,144 |
| con-agua, including vendored sources | 2,292 | 2,120 | 0 | 20,613 | 47,401,455 |

All 3,207 headers passed. No admitted literal import names `ConLeche.Challenge`. The selected implicit `Init` entries remain distinct by their meta flag; only the ordinary graph view removes the second implicit entry. Documentation-comment and body boundaries remain explicit. This says nothing about body-defined dynamic imports, macros, installed artifacts, plugins, or other build facets.

An independent source-by-source TOML ownership reconstruction selected the later matching library, retained source directories and explicit globs, added only the selected executable synthetic roots, and used a separate iterative direct-import traversal. Every resulting ownership/import graph and every complete source-ledger row matched the frozen candidate.

| Project | Existing helper closure | Main closure | Intersection | Project union |
|---|---:|---:|---:|---:|
| Standalone | 560 | 535 | 535 | 560 |
| Nightly project | 425 | 536 | 45 | 916 |

The 17 Kraken rows match historical projection metadata; their current sources/providers were not acquired or authenticated by this review. The candidate sum 933 is therefore a source-count boundary, not an expanded context/facet registry or an installed/native dependency closure. The older 442-context/270-object projection is not promoted to the new scope. No new registry was constructed.

## Targets, facets, staging, and authority

The ordered nightly vector preserves the exact previous twelve CLI names, appending `ConLeche.MainTheorem`. All previous target kind/source/hash records remain unchanged: eight modules and four executables. The standalone vector remains the `ConLecheTests` library. The nightly Main source is from `vendor/con-leche`; `ConRon.Dump.Pins` remains from `vendor/con-ron`. The library/module IR versus executable distinction is retained. The original defaultTargets remain byte-exact in both snapshots.

The design requires a fresh, separately named source-only stage and separate schema lineage, authenticated against the original three source inventories/commits. It disallows old compiled/cache/trace/setup/warning artifacts, shared hardlinks, silent source/tool acquisition fallback, and fabricated old success records. An accepted fresh-stage receipt becomes historical after authorized writes; later transitions compare their accepted predecessor post-state rather than misapplying the initial empty-build predicate. This resolves the predecessor-state issue at design level without supplying an implementation.

The failed default remains failed. Old D still requires its original success evidence and remains unsatisfied. The source-only new stage is an additional route; it does not weaken D, alter an old observer's prerequisite, or reclassify a failed default. All actual stage paths, tools, provider maps, capability observations, complete registries, audit source, requests and receipts remain null.

The required future fixed point includes ordered singleton contexts, source-root ownership, imported flags/options, synthetic executable contexts, exact reached facets and producers, native/tool providers, directory membership, sidecars, expected input trees, and literal versus canonical paths. Both hypothetical LLVM branches must be computed without claiming either is observed. The C-object backend does not eliminate the separate LLVM-capable IR output branch. Unknown shared/plugin/precompile/needs/deferred-compilation routes must block until modeled; `checker_s` reachability must be rederived for the new scope. A lack of literal Challenge imports does not prove that no reached library facet includes Challenge.

The observer obligations retain all forty raw names, twenty-four Env.vars assignments, four strict cache-name absences, unset/empty separation, two actual lanes and ACK discipline. The new observer must bind the new stage and recompute nonlocal name vectors. Actual runtime getters, primitive capabilities, search order, complete provider identity and ELF/process-map evidence remain future obligations. Neither a source pin nor a supplied expected value is an observation. The current review did not close any runtime/provider gate.

Serial phase separation, per-command receipts, unchanged shared-runner policy, proposed rather than approved envelopes, before/after closure, and a final filesystem-only observation after all callbacks are explicit. The final observation is finite persistent-mutation detection, not an atomic-snapshot or OS-isolation theorem. These are requirements to implement and test later, not properties of a currently accepted worker.

## Exact nightly theorem and trust boundary

The standalone and vendored Main source bytes are equal at `92929b2954450df89c868ece10a7d66b14c8b50582cf69108dc0e1d7b56e689b`. The reviewer independently retained both exact statement spans and checked the standalone axiom guards for the expected list. The public statements preserve universe `w`, arbitrary `V : Type w`, `SetTheory V`, every `pins : List NatOpPinSet`, and the exact acceptance equation or JSON-template/parse/prepare/verified chain. The no-False corollary is about its particular template and pure chain; it is not generalized to arbitrary encodings or every native execution.

Equal Main text does not establish equal nightly dependencies. The independent comparison found precisely these five changed shared source modules: `ConLeche.Kernel.Expr`, `ConLeche.Kernel.Name`, `ConLeche.Verify.Cached.DiscC3`, `ConLeche.Verify.Cached.KnotC`, and `ConLeche.Verify.Cached.ParInstall`; the vendored closure additionally contains `ConLeche.Util.PtrEq`. The review does not establish their compiled semantic equivalence.

The future external audit must elaborate independently typed aliases that reference the originals, retain structural universe/type/proof-dependency records for both originals and aliases, and establish exactly `[propext, Classical.choice, Quot.sound]` afresh in the nightly environment. The original source guard supplies an expectation, not a nightly axiom result. Missing, extra or duplicate records, `sorryAx`, weakened statements, and unbound types/universes must fail.

Compiled trust remains a separate obligation: unsafe/extern/provider paths, `implemented_by`, `computed_field`, `csimp` and its justifications, initializers/dynamic loading, and relevant compiler-side proof evaluation must be inventoried and semantically reviewed. The exact scanner/API, structural serialization, permitted exceptions, audit imports, command behavior and output registry are not yet supplied. A grep result, allowlist digest or `#print axioms` alone cannot satisfy this gate. No actual theorem or axiom check was run in this review.

## Next bounded scope and remaining gates

The design is internally consistent at its expressly bounded milestone. Root may separately authorize:

1. Pure expanded singleton-context/facet/dependency projection and complete expected artifact recipes for both hypothetical capability branches, with explicit unresolved installed/Kraken/native-provider obligations and fresh source acquisition requirements where the retained inputs are insufficient.
2. Exact external audit-source, structural type/axiom/dependency serialization and selected-source CLI/output specification, preserving both theorem statements and the separate compiled-trust inventory.

This review grants neither authorization. It recommends no stager, observer, worker or completed-auditor implementation yet. The new registry, dynamic/facet/provider closure, audit specification, source/runtime authentication, serial resources, actual builds/freshness, theorem/trust audit, and final full-state audit remain open. Future pure projection must not invent provider bytes, runtime ToolFacts, a capability Boolean, or current Kraken authentication.

All existing failed-default evidence and old controls remain unchanged. All original Rocq/HOL/x64 correspondence, physical reset, allocation/termination and final-audit requirements remain on the full-goal map. `full_port_complete=false` throughout.
