# Capture and writer runtime reader/authority inventory

Scope: the frozen captureV8 source ffc406b3 and writerV5 source de5a0601,
plus reviewed V13 downstream transformer3a25e4cc, fragments98e7307e and retained
summary loader47848025. Concrete V13 operational sources have not been emitted.
This inventory describes conserved predicates and explicit reviewed changes; it
is not a finalU selection, a physical observation or a permission to drop leaves.

| Predicate / call site | Runtime bytes or authority | Consequence for closure |
| --- | --- | --- |
| Capture `source_review`, lines114–117; main174–175 | Loads root capture review and MAT root review as authenticated bootstrap JSON. The predicate checks issuer/root/pass/falseproof and inclusion of explicitly supplied pins in `checked_files`. | This local predicate does not iterate/hash every `checked_files` member. The V13 transformer adds summary source and policy to the explicit capture-review pin subset. Other readers can impose stronger closure. |
| Capture main169–179 | Authenticated capture source, root request, capture root review, MAT root review, concrete binding, and exact MAT source. | These are bootstrap reads. Capture's own concrete source/review/request and the final binding arise afterS_C and cannot be inserted retroactively into their own binding without a cycle. Their laterU obligations come from the capsule/role contracts and other concrete readers. |
| Capture `preflight`125–133 and both full pass loops186/194 | Iterates every `binding.input_refs` pair with per-leaf identity/hash checks, exact expectedN/P and unchanged caps. | AllS_C leaves are real required physical input reads. No provenance label can exclude any selected leaf. |
| Capture `full_prepare`136–152, replaced by reviewed fragment | Compiles exact MAT bytes and calls its realprepare. V13 validates the returned Memory/pins/buffer object identity and historical summary against completeS_C plus generatedH. | Exact current physical source/base obligations imposed by MAT/helper/provider remain additional authorities. New summary source and policy must exist as retained physical pins/buffers. No arbitrary censuses or fake buffers satisfy the loader. |
| Writer `source_review`119–122 and main223–224 | Authenticates exact writer root and MAT root review; checks an explicit required subset of their checked maps. V13 additionally requires summary source/policy in the writer-root subset. | Local source clearance is subset membership, not automatic recursive expansion. However the capsule issuer's existing fixed `include_review` on writer/capture/MAT-related roots may force whole maps regardless. |
| Writer `derive_final_map`143–157 | Requires the11 named capsule descriptors to be inU; requires writer source, writer root review, MAT source and MAT root review to be inU. Requires report.checked_files exactlyU plusK and K/R absent fromU. | The complete writer map is exactlyU+K+R. No arbitrary extra writer-time source/control leaf is silently appended. All originalS_C pairs must still agree (main232). |
| Writer main221–234 and `validate_attestations`166–179 | Authenticated root request, capsule, report, original preparation, original binding, preparation acceptance and boundary acceptance; three named preparation references must occur in preparation acceptance.checked_files. | These bootstrap/control reads are explicitly scoped. Writer request, gate, boundary acceptance and future issuance are forbidden in the closed physical map by main227. The three-reference membership test does not itself expand the entire preparation acceptance map; the capsule issuer's separate include_review does. |
| Writer main237–244 and second pass249–255 | Every final pin gets its actual first/second physical read; originalP is checked against the retained subset. | Every requiredU/K/R physical byte contributes to phase accounting. Bootstrap copies and parsed JSON objects need separate accounting; they are not removed by map equality. |
| Writer reviewed `compare_prepared`/materialize integration | Independently validates originalprepare-only versus expandedprepare+validate summaries against authenticated per-path sizes; supplies the same returned tuple to materialize and validates the nested checked_boundary summary. | Summary/policy sources are retained physical dependencies. Generic authoring/fixture/report artifacts are not required by this predicate merely because they document its source. Their selection still depends on other named reader or map authority. |

The source-generation APIs `build_role` and `build_control` consume reviewed
baseline/components/parameter metadata and emit source bytes. Their generation
reports, origins maps, tests, diagnostics and source-check inventories are not
implicitly followed by the listed local runtime predicates. A descriptor nested
in a narrative/source contract is not a recursive map authority. This fact alone
is insufficient to omit an artifact: finalMAT/helper `source_closure` and
`validate_inputs`, boundary `source_clearance`, REQUIRED_CONTROL_PINS and the
capsule issuer's existing fixed checked-map expansions must also be satisfied.

Root must choose each final extra control/ref/map from the complete reader and
authority inventory. Evidence remains preserved on disk and inGit even when it
has no runtime-reader obligation. No cap, predicate, original checked-map union
or required represented obligation is relaxed here. The actual finalclosure,
count, bytes and phase feasibility remain pending.
