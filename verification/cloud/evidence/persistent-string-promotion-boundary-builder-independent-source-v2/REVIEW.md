# Independent V2 boundary materializer source review

No blocking source finding remains for
`c0a124febe5343c087ab963fe3804a7c720226b9bbc939aad1f52aa576892d9b`.
The frozen V1 source and independent review remain unchanged. This review covers
the narrow V2 successor; it does not validate actual input bytes or issue a gate.

The complete V1-to-V2 production delta was read. Exactly 25 existing definitions
remain AST-identical, including Memory, RetainedSnapshot, archive representation,
all prior source/recipe predicates and final materialization. Three functions
change: the exact portable collection path selects root-launch-v2; preparation
requires retained precommand controls; decoder validation also checks those
controls against activation time and orders the archive before the refusal.
The two additions are pure precommand contract and authenticated-memory wrappers.
The only changed top-level assignment selects three V2 outer references and one
new source/control whitelist. All other assignments, imports and the docstring
remain unchanged. Removing only these specified edits yields the whole V1 module
AST exactly. The V1 review's full V6/auditor/V8 composition findings carry forward.

The new wrapper hashes the exact source whitelist and requires its root failure
disposition and all eleven listed control leaves in the finite supplied map.
The frozen whitelist selects root disposition SHA
`0d51437458dcaac9fc725394d619c015a733748625338677c6e8bb7ab2ee7e67`.
Its declaration must retain the direct exit-1 terminal, no session, no child,
no decoder, no receipt, no scan, unchanged archive history and fresh-admission
requirement. The failed V1 collection cannot be inserted as a command-history job.
Both boundary preparation and the V2 activation must postdate the disposition;
the selected archive must finish before it. This preserves failure evidence
separately from command receipts and does not manufacture a new leader or session.

The new outer, template and peer pins agree with the V2 source packet. An additional
source comparison found that the outer itself changes only SELF and REVIEW
assignments among the same 63 module AST nodes. The unchanged predicates retain
the exact 12-field activation and complete 11-field collected-terminal protocol.
Worker/factory/root source reviews, V6/V8 helper sources, runtime output paths,
8192-input/256-MiB-leaf/2-GiB-total limits and mandatory whole-byte requirements
remain unchanged. The failed V1 activation/request are selected as preserved
controls, never reused as the V2 operation's activation/request.

All 217 author cases reproduced. Four suite outputs are byte-identical; the memory
suite has the already documented unordered closed-field case row ordering, with
all 65 unique named cases and every other value identical. No source fixture or
frozen author record was changed. This successor audit adds 88 checks: 37 true-byte
precommand wrapper cases, 35 complete collection/composition cases, and 16 exact
AST-conservation cases. The 37-case suite uses only fictional buffers and explicitly
rebinds the whitelist source descriptor for the fixture; all production predicates
remain unchanged. It checks every mandatory leaf individually, root bytes, closed
schemas, literal boolean flags, chronology and refusal to create a history job.
The collection fixture changes only its source path, source digest and collection
path from the sealed V1 fixture. Both adaptations are explicit.

The AST peer's first attempt failed because its pure-call allowlist omitted the
new helper's deliberate call to precommand_failure_contract. Only that checker
expectation changed; the failed source, traceback and complete tool return remain
preserved. Main V2 reproduction and both behavioral suites passed on their first
attempts. V1's source and checker failures remain preserved through its sealed
review and manifest. These are source/component checks, not complete end-to-end
boundary acceptance.

Only finite source packet files, source dependencies and source-only review/test
evidence were read. The whitelist's paths were inspected as labels and never
dereferenced. The actual root failure record, its eleven runtime controls, archive
or part bytes, current process/resource state, locks, compilers and Git were not
accessed. Root must still capture and authenticate the full actual map, run full
preparation, obtain independent actual boundary review and fresh absence, issue
the one-shot gate and collect the unchanged actual guard/outer results. Total
actual input-map feasibility and physical identity remain unestablished here.

`source_review_passed=true`, `execution_authorization=false`,
`actual_boundary_validated=false`, `proof_acceptance=false`, and
`full_port_complete=false`.
