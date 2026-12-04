# Source-only route after prospective static32, corrected ownership

The next intact historical block is **static_next32: 32 exact sources and 134
exports**, extending the mathematical prefix from 242 to 274 only if static32
first passes its actual replay, v3 completed-result audit, independent review
and evidence preservation. No next producer is prepared or authorized here.
Every future result hash, ledger hash, runtime definition count and timeout is
unset. The actual accepted prefix at preparation remains 210.

The pinned design is `hol-after-242-reconstruction-design-v2.json`, SHA256
`ad15d1583836d15071e0f84239e412e02d4fd4c77c9a8ced213d4d96589e90bd`.
Its source-only generator pins 164 inputs, rehashes every remaining mathematical
source, checks historical selection/export correspondence and reconstructs the
recorded dependency order. It forbids native-build reads, subprocesses and
proof locks. It does not run any producer, compiler or proof tool.

The v1 design, generator and consistency record remain preserved with their
export-ownership bug: stage1's unqualified ledger names were omitted from the
`Source_success_refinement` source row. This v2 mapping derives each owner from
the pinned historical producer's explicit source-array selection. Six producers
explicitly prepend their source module qualifier; stage1 instead sets
`actual_exports = Source_success_refinement.source_success_refinement_theorems`.
V2 preserves all ten stage1 names without adding a prefix, while separately
recording the owning module, exact source binding, original ledger index and
conclusion hash.

Every one of the seven cohort ledgers must now partition exactly into its
source rows. The generator compares the source-array order to the historical
producer and ledger, and compares every ledger name/conclusion pair against the
pinned baseline export catalog. All seven historical producer source files
were also byte-compared with task starting commit
`385e64f150e4ddb0a415c9cd060a5988fcdbda72`. The mapping covers
134/166/171/21/11/3/**10** exports, totaling 516, with 506 qualified names and ten
unqualified stage1 names. Fourteen pure tests include the original empty-stage1
regression and missing, duplicate, reordered, reassigned, reformatted or changed
conclusion cases. These are source/metadata checks, not fresh theorem proofs.

| Historical block | Sources | Exact historical exports | Mathematical prefix if accepted |
|---|---:|---:|---:|
| static_next32 | 32 | 134 | 274 |
| static_third32 | 32 | 166 | 306 |
| static_fourth32 | 32 | 171 | 338 |
| promise_protocol | 1 | 21 | 339 |
| promise_force | 1 | 11 | 340 |
| promise_force_cache | 1 | 3 | 341 |
| dynamic_restore_stage1 | 1 | 10 | 342 |

These are 100 remaining sources and 516 historical expected exports. The map
records every source hash, compiled filename, ordered cohort, required runtime
initializers, relocation globals, literal source opens, exact export name and
conclusion hash, and the authoritative export ledger. The three promise source
variants remain the selected direct protocol/abandoned-force/typed-cache files;
similarly named alternatives are not substituted.

For the next block, all recorded runtime and literal-open dependencies fit the
prospective 242-unit prefix plus earlier units in the selected order. The first
source, `Source_telescope_context`, is already a one-source closure over that
prefix and has three expected exports. Keeping the complete 32-source block
retains the historical 134-export audit and avoids repeatedly replaying the
same long prefix. Its analogous driver would have 38 commands: 35 compilations
(32 mathematical units and three controls), link, object inspection and replay.
Its time budget must be derived from the eventual actual static32 timing.

Compiler-interface closure is a separate unresolved check. All next 96 static
sources have recovered historical full compiler-open lists. The proposed fresh
scopes retain available names in that original order, omitting between 103 and
334 unavailable original support names for the immediate next block. The map
records those omitted names explicitly. It does not claim that source opens and
runtime descriptors capture every OCaml signature dependency. Fresh compilation
must produce coherent interfaces and verify actual CMI/CMO import CRCs; any
needed additional interface support needs separate source review and must not
be silently initialized in the proof runtime.

Historical registry 446 is **342 mathematical units + 55 toolchain/core units +
49 lifecycle/audit units**. The latter comprise 15 admission controllers, 15
servers, 16 export auditors, a core auditor, a stage1 prestate and a session
entry. Standalone Linux replay replaces the persistent Mac session/servers and
host admission mechanism; it does not recreate their process identities.
The design has an explicit pending correspondence row for every old control.
The actual Linux registry and its correspondence remain unset. Replaying all
342 mathematical units alone cannot establish registry 446 correspondence.

Stage2 remains gated on that full baseline correspondence. Its exact historical
load order contains 31 mathematical sources and four controls; the map checks
their recorded dependencies against the completed 342-source baseline and prior
stage2 sources. It preserves the 146 export names and quotation-table hash, 37
declaration bindings, 46 registration witnesses and three new type names.
The historical compiler recipe selected 682 interfaces, including 27 exact
declared original signatures and three unknown self-CRC entries. Those counts
describe the historical generation. A fresh Linux generation must infer and
audit its own interface closure rather than relabel historical CMIs as fresh
evidence. No additional old object initializer is authorized.

Every cohort must retain exact statements, empty export hypotheses/free
variables, the source axiom boundary, measured generated definitions, ordered
prior definitions/rewrites, registry preservation, complete source/object/receipt
and raw-resource evidence, and same-process prefix replay. Stage2's generated
definition delta must be measured; 37 source declaration bindings are not that
delta. Registry 481, stage3, GraphRecKit/general inductive and definition-fold
integration, native/x64 correspondence, and the final port audit remain open.
`full_port_complete=false`; this design has no readiness or acceptance claim.
