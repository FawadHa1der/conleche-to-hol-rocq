# Held source API, selected revision 09

Selected source: `provider.draft09.py`, SHA256
`b55630fa703309092b4cbbbf21e90287d89aca7ac570bfb652ac7fe0e5095ce3`.
Fixed policy: `fixed-policy-v4.json`, SHA256
`de41922a25350051238bf6a196da734f0f357e28d9cc8497442f0bb1d24b4d43`.
Streaming verifier remains the frozen `4885f3d5528ffae7a1d2df19ec4b14270977c63fe1e24911ee72ba8f35127f48` source.
This packet is source only. No actual archive, part, native payload, proof,
compiler, provider factory, or fixed historical post replay was executed.

## Construction and phases

Execute the pinned provider source in a separate retained namespace. Call
`create_owner(physical_pins, physical_buffers)`, then
`make_provider(owner, verifier_source_bytes)`. The factory checks exact policy
and verifier source hashes. Buffers must be immutable bytes, cover the complete
physical map, and match every pin. Both omitted logical whole paths must be
absent. Existing caps remain 16,384 files, 256 MiB per leaf, and 2 GiB aggregate.
All required physical baseline entries remain required. No filesystem identity
observation is inferred from these supplied bytes.

`provider.begin_phase(tag)` permits `materializer.prepare` or `guard.validate`
first. Only completed `materializer.prepare` may be followed by
`materializer.validate`. Each phase authenticates the ordered parts and complete
length/digest of both fixed HOL whole representations without concatenation.
Phase entries are retained; there is no reset or disposal API.

`provider.assert_same_physical_map(pins, buffers)` verifies the original complete
map and identical byte objects. It returns a small retained metadata record,
at most four times per owner. MAT must pass the same Memory, owner, provider,
and original namespace through its prepared context. It must construct its exact
new history before owner creation. A second prepare/factory/budget over the same
live buffers is not an allowed integration. The caller marks factory-started
before attempting construction, so a failed construction cannot be retried with
a new namespace on the same retained Inputs.

## Historical maps

`provider.open_g7_map(tag, source_ref, complete_logical_map)` admits only the seven
policy tags, source records, complete maps and derived union authority. It compares
the map with authenticated source metadata before any canonical encoding. It
verifies the complete single-envelope G7 gzip/tar inventory before any digest
witness. No selected member bytes are cached or returned.

`provider.open_whole_map(tag, source_ref, complete_logical_map)` admits exactly:

* `helper.bundle_checks.guard_validate_peer`: the pinned 992-entry map, every phase.
* `mat.portable_decoder_job.recipe_inputs`: the pinned 20-entry map, prepare only.

Both scope types expose read-only `represented_refs`. `scope.file(path, sha)`
returns the checked SHA string, never bytes or a newly allocated per-leaf witness
graph. Every represented pair must be visited exactly once. `scope.finish()`
returns a single retained compact coverage record; policy SHA, exact source/map
digest, represented-pair digest/count, and the fixed per-path policy together
preserve all logical provenance. Reopening a completed tag within a phase rejects.
Only one live map scope exists. Fixed post replay cannot overlap it.

Only a whole-map scope has `scope.reader(physical_reader)`. A file reader produces
a view with `.file`; a BoundOnly reader produces a view without `.file` and with
`.bind/.json`, preserving the caller's interface selection. Unexpected modes
reject. Non-whole calls authenticate the supplied pin and delegate the original
physical method, preserving its observation bookkeeping and flags. `.lines`
delegates exactly one argument, matching the audited Inputs/Retained interface.
Whole `.file` returns SHA. Whole `.bind` requires explicit `retain=False` and
`gate=False` (omitted gate defaults false), returns None, and never caches bytes.
Whole raw/read/doc/json/lines and retained/gate binds reject. This is a scoped
historical view, not a wrapper around arbitrary current Snapshot/Memory use.

## Fixed replay and outputs

`provider.fixed_post_replay(capsule, physical_captured_refs, logical_captured_refs)`
is the only operation that reconstructs a whole byte string. It admits the exact
1163-entry historical map, deriving it from the pinned capture plan/review and
observation before canonical encoding. The physical map omits only the fixed
failed HOL whole. It authenticates exact parts, performs one `b''.join`, and runs
unchanged pinned post validator `35d7fcf77065485df9bb0fdafe6b265b5a1253331096b0da6e79168e147227c3`
on real reconstructed bytes in a private captured map. It requires the exact
retained historical result `a2cf6cad1f91908104ee8d43ad27fb2a245491eccb5b8380c2a77ac5e8d24ac6`
(canonical SHA `ce9374554f58a840e342fb620c974c232879e6bc9d5b0d3c1cea150eb0a98892`).
It returns that JSON-only result unchanged. One post replay is allowed per phase.
No arbitrary callback can be supplied through the public real-policy factories.

On normal return the sole private captured whole entry is removed, local aliases
are cleared, and the derived reservation is released. Returned metadata stays
retained and charged. On an exception, failed return validation, or unexpected
byte alias, the shared owner is poisoned and retains the same whole, captured
map/namespace and work/derived reservation. A retained traceback cannot create an
unaccounted release. Further operations and replacement providers reject. No
refcount, garbage collection, or destructor timing is used for acceptance.

`provider.finish_phase()` requires all seven G7 map tags, fixed post replay, both
whole representation authentications, and the phase's exact HOL map tags. It
returns `provider.summary()`. Summary schema is
`promotion_v13_historical_representation_summary_v1`, with exactly:
`schema, policy_sha256, g7_archive_verified, phases, accounting,
current_filesystem_identity, usable_as_origin, proof_acceptance, full_port_complete`.
Each phase has `maps, whole_maps, whole_refs, post_result_sha256, completed`.
Phase and map tags and whole paths are sorted. Phase history never resets. Logical
witnesses are independent of stage-specific physical maps; consumers compare
logical fields and separately validate the exact physical accounting for each
stage. Flags concerning current identity, origin and proof remain false.

Owner accounting schema is `promotion_v13_shared_operation_budget_accounting_v1`.
Fields are `schema, physical_file_count, physical_bytes, index_reserved_bytes,
operation_work_reserved_bytes, derived_whole_reserved_bytes, charged_bytes,
retained_metadata_export_count, retained_accounting_export_count, poisoned,
active_operation, active_scope, active_phase, completed_phases,
current_filesystem_identity_claimed, proof_acceptance, full_port_complete`.
Accounting outputs remain inspectable after poison, within their finite limit.

## Allocation scope and limits

The owner reserves 16 MiB for persistent indexes and 48 MiB for one active work
operation. It accounts physical bytes plus those reservations plus at most one
derived whole before allocation. Construction preflight precedes policy decode
and copied indexes. Index measurement counts traversal set/stack resize space,
the allocated id integers, physical byte headers, retained verifier functions,
code and local class methods. Only already charged physical payload lengths are
excluded from index sizing. Source-bound standard library runtime and the
surrounding caller's allocations are separate phase obligations.

Constructor/factory checks leave 3 MiB of measured permanent headroom. A live G7
scope is bounded to 1 MiB including conservative seen-set growth; the persistent
verification report is bounded to 256 KiB. Scope creation checks remaining
persistent capacity before work release. Scope finalization runs under charged
work. The accepted inventory's measured Python object graph and traversal checks
remain within the work reservation; the full actual archive was not decoded here.

At most eight JSON metadata exports (post results and summaries) are retained.
Each has a 128 KiB conservative encoding limit and a 2 MiB Python graph limit.
Before cloning, measured owned indexes leave 2 MiB for the export and 1 MiB for
finite accounting outputs. At most 128 accounting outputs of at most 8192 owned
bytes each are retained, and at most four identity-check records. Returned
per-file values are already-owned SHA strings. These finite, retained outputs
cover the audited call sequence; the component is not an arbitrary-caller heap
sandbox. External mutation/retention of caller-owned input objects and unrelated
caller allocations are not represented as new physical observations or hidden
within provider accounting.

The caller must separately charge its prepared-context reference overhead, up to
1,179,744 bytes, plus all capture buffers, metadata/encoding/journal phases and
new physical control files. Capture's first-pass chunk/join peak includes the
145,236,068-byte largest physical leaf. Final physical selection, complete
simultaneous phase bounds, integration source review, and root clearance remain
required. The earlier 96 MiB planning forecast is not a bound. This packet does
not establish final physical feasibility or authorize any actual run.
