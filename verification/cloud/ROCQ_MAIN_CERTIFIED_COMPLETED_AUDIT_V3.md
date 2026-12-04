# Completed certified Main extension auditor v3

`review_rocq_main_certified_v3.py` audits only the frozen consumer d7396223 and
issuer f8ecf4fd. It is a separate read-only implementation of the frozen
70293727 design. Source clearance does not authorize an actual certificate,
launch, reuse or acceptance. No actual completed certified extension exists in
this source preparation. The historical Main job and all previous files remain
outside these synthetic tests.

The entry point `verify_completed` requires explicit paths and independent
lowercase SHA256 anchors for the completed result, identity, request,
certificate, reviewed launch and consumer source review. Result, identity and
request must retain their original colocated filenames. The source review must
be the exact root review 8dde18fb; that record grants source clearance only and
has `execution_authorization=false`. These anchors are never discovered by
hashing whichever records happen to exist. The returned anchors are the initial
validated caller values. CLI output is stdout; the auditor creates no file.

The supported launch record is a separately reviewed future contract, not a
record produced by the auditor. Its exact schema is
`rocq_certified_main_extension_reviewed_launch_v3`, with exactly these fields:

- `command_argv`: `python3`, the absolute canonical d739 producer path, then
  explicit pairs for `--certificate`, `--certificate-sha256`, `--plan`,
  `--plan-sha256`, `--source-pins`, `--source-pins-sha256`, `--prefix`, `--build`,
  and zero or more `--source-root` pairs. Scalar duplicates, unknown options,
  optional resource overrides and alternate executables are rejected.
- `consumer`, `issuer`, `source_review`, `certificate`, `plan`, `source_pins`:
  exact `{path, sha256}` references. Consumer and issuer are pinned canonical
  files; all other refs equal the independently anchored request/review.
- `prefix`, `build`, `source_root`: exact request strings/list, preserving
  lexical root spelling. Paths are absolute; the destination has no ancestor
  alias, overlap with any required generation/input, or supported relocation.
- `resource_contract`: the exact frozen v3 wrapper around the Main profile.
- `execution_authorization=true`, `proof_acceptance=false`,
  `full_port_complete=false` as primitive booleans. A future coordinator must
  actually review and authorize the concrete launch before creating that
  record. Temporary fixtures only create explicitly named synthetic launch
  files under their own temporary directories.

Every completed result/identity/request/index/plan/copy/marker is reconstructed
with an exact schema and primitive types. The auditor does not import or call
the d739 producer. It uses pinned pure graph, hash, raw-receipt, source-policy
and issuer validation helpers. It never calls preparation, copying, issuance,
runner execution, a compiler, kernel or lock, and does not monkeypatch helpers.

Two complete reconstruction passes use the same retained `Observation`. Each
pass validates the whole issuer certificate and all original generations,
including both ultimate compiler histories, current external Main sources,
the saved independent Main audit, bounded acceptance, terminal/group records,
the origin launch and concrete consumer authorization. The returned certified
origin and all reconstructed new records must compare exactly across passes;
the second pass cannot replace the first baseline.

The complete source plan/pins and actual coqdep sort/adjacency determine the
transitive reusable closure. New sources require exact external/staged bytes;
copied objects and every destination prerequisite must equal their certified
objects. Every new module requires its exact compiler receipt. Copy records
retain the complete certified module lineage, including the original compiler,
partial copy/kernel and Main copy/kernel when applicable. All original
generations remain present; this is not a portable certificate or relocation
adapter.

The command order is exactly sort, adjacency, each nonreused compile in actual
dependency order, and one full recursive kernel over every target. Even an
all-reused closure requires the new kernel receipt and all four empty assumption
categories. Ordinary Main compiles use 12 GiB/300 s; kernel 16 GiB/3,600 s;
dependency commands 1 GiB/120 s; reserve 7 GiB. Historical exact-source exceptions
remain those of the frozen profile. Receipt policy, cwd, argv, runner/tool hash,
inputs and outputs are independently reconstructed. Full raw request,
admission, final-memory, samples and log bytes are retained, using the reviewed
raw-receipt semantics. This preserves resource evidence; it does not strengthen
the runner's sampling into an allocation reservation/hard cgroup limit, or
invent missing original configurable-CLI resource authorization.

The final kernel raw files inhabit the same retained observer as all prior
command records, sources/objects/markers/copies, controls and snapshots. It
retains exact attempt sets and raw file sets; new owned leaves are regular
single-link files with fixed identity. Snapshot paths are regenerated from
original metadata, with an exact directory/file tree including empty
directories. Original aliases, complete byte inventories and current source
roots are rechecked. The entry guard rejects unsupported toolchain topology
before inventory reads; normal prefix/ancestor/scan-root aliases and inventoried
file aliases retain the issuer's semantics. Nested directory aliases, dangling
aliases and special nodes are refused.

After both passes, the original complete library bytes, code pins and the same
retained observer are rechecked. The final callback is the metadata-only
supported-prefix type and exact membership check against the *original
certificate's* library keys. No fresh replacement membership baseline is
established. Only plain report construction follows it. These are finite
observations, not an atomic filesystem snapshot or adversarial mutation lock;
mutation after the final observation is not excluded.

The report contains retained anchors, original certificate/lineages, exact
resource policies, complete metadata/artifact/path maps and owned-file
identities. It explicitly reports `compiler_or_kernel_executed=false`,
`usable_as_origin=false`, `proof_acceptance=false`, `full_port_complete=false`
and `outer_process_exit_status=null`. It attests neither a new outer exit nor
mathematical correspondence and cannot become another origin. Generalized
chaining, resume, relocation and skipped future kernels remain unsupported.

The author suite has 52 isolated cases across
`test_review_rocq_main_certified_v3.py` and
`test_review_rocq_main_certified_v3_extra.py`. Fixture construction uses fake
objects/receipts only. During the audit a harness blocks writes, producer or
issuer mutation paths, process creation and locks, and asserts environment/cwd
unchanged. A persistent audit hook refuses actual `/workspace/.proof-native`
reads. Deliberate race injections use saved write primitives confined to that
test's temporary directory. All current/prior files remain frozen; synthetic
results are not proof evidence. Terminal suite outcomes and exact source hashes
are recorded separately rather than inferred from this document.
