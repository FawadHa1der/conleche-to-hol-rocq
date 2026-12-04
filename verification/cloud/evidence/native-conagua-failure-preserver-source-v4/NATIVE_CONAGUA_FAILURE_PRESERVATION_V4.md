# Failure-only ConAgua preservation V4

V4 adds one centralized, fail-closed source-path policy to the frozen V3
preserver. The V3 source, tests, scope, root rejection and peer reproductions
remain unchanged. V4 is source/fake preparation only: no actual request, tree
walk, archive, resource admission, native/proof process, lock or commit occurred.

The V3 root rejection is
`native-conagua-failure-preserver-root-source-disposition-v3.json`, SHA256
`ec60654f795bab673b0a259bf406425ff7741f74ca47b7a748b9f506e59afe43`;
the peer rejection is
`native-conagua-failure-preserver-independent-source-rejection-v3.json`, SHA256
`57bb4d50684887fface4ce35833911d493c35f95e77dd41ad9f9c07cd9f49aaf`.
Both found that generic extra controls could copy individual files from a tool
distribution or another native generation while the manifest denied that scope.

## Central policy before reads

`source_scope` is pure lexical validation: it does not stat, resolve, open or
copy a path. The input observer calls it before checking ancestry or opening
any reference. Thus it covers the request itself, every terminal reference,
launch plan and nested plan/review reference, fixed-control map, launch and
receipt input maps, root diagnosis references/snapshots and extra controls.
Input rechecks, inventory registration and original archive payload reads use
the same policy. A digest or a map entry cannot extend the policy.

Directory ancestry is then checked from the filesystem root inward. Each
ancestor must be a real directory with its retained identity before anything
below it is inspected. This prevents even descendant metadata access through
an unapproved directory alias. The existing regular-leaf, exact Python alias,
hardlink ownership and checked-parent-descriptor write rules remain in force.

The only allowed original trees are:

- `/workspace/.proof-native/native-builds/v1/con-agua`
- `/workspace/.proof-native/native-core-attempts/conagua-default-v1`
- `/workspace/.proof-native/native-core-jobs-v1/conagua/20261204T062720-214457ab7b844ec0a7f93e59cbbafd99`

The only additional original runtime log is the already approved exact file
`/workspace/.proof-native/cloud-bootstrap/native-conagua-default-v1.log`.
Its parent directory and other generation logs are not allowed.

The only installed-program exception is the fixed Python alias and canonical
target already pinned by the native plan, SHA256
`fa67443527ed9647f760d807e2a38f26340757123e643c4639cf273ed15d5ea7`:
`/opt/codex/runtimes/codex-primary-runtime/dependencies/python/bin/python3`
and its `python3.12` target. The complete link/target identity and byte checks
remain unchanged. There is no other runtime, tool-prefix or distribution
exception, even for a single explicitly hashed file.

Repository controls are restricted to:

1. Direct `verification/cloud` source/metadata files with supported suffixes
   `.py`, `.md`, `.json`, `.log`, `.txt`, `.lean`, `.trace`, `.ml`, `.sh`, `.diff`,
   `.patch`; the exact canonical V4 source is also explicitly bound.
2. Exact `verification/CLOUD_HANDOFF.json` and `verification/STATUS.md`.
3. Exact selected launch source, ConAgua/Kraken staging source inventories, and
   the original installation `receipt.json` plus `conagua-inventory.json.gz`
   under `native-toolchain-v1/install-20261203T230454Z-ud4m4adg`.
4. Supported source/metadata files beneath the explicitly named evidence
   directories listed in `EVIDENCE_CONTROL_DIRECTORIES`. These are this native
   attempt's launch/failure diagnosis, frozen worker, source/audit/rejection
   histories and the V4 source/review/request/launch directories. No general
   evidence-root or repository-root wildcard is used.
5. Only `artifacts.json.gz` and `samples.jsonl.gz` are allowed as compressed
   diagnostic controls inside the exact `native-conagua-default-failure-v1`
   directory. The exact installed-tool inventory noted above is a separately
   allowed metadata file. Arbitrary archives/binary artifacts in control
   directories are refused.

The V4 evidence directories available for future coordinator records include
`native-conagua-failure-preserver-source-v4`,
`native-conagua-failure-preserver-development-v4`,
`native-conagua-failure-preserver-independent-review-v4`,
`native-conagua-failure-preserver-root-review-v4`,
`native-conagua-failure-preservation-request-v4` and
`native-conagua-failure-preservation-launch-v4`. A new request can also be a
direct `verification/cloud/*.json` control. The code contains the complete
finite list, including retained historical source-review directories.

Git metadata is never allowed as a caller-supplied control. Local Git metadata
inside a selected original tree is only inventoried under the explicit
Git-metadata mode; it remains excluded from archive payload. No scope check
traverses external Git storage. Source inventories and opaque reference maps
can mention outside paths without causing those paths to be opened; actual
input registration always passes through the central policy.

These are filesystem-path scope rules, followed by retained identity and
content-hash checks. They do not claim to infer the historical provenance of
arbitrary bytes placed into an allowed source/metadata document by a caller.
The exact native failure anchors and source hashes remain independently pinned.

## Retained failure and archive contract

The approved V3 failure-only contract remains applicable, with separately named
V4 source and schemas. Use script `preserve_native_conagua_failure_v4.py` and
request schema `native_conagua_failed_attempt_preservation_request_v4`. The
authorization literal, twelve exact failed-generation anchors and required
false flags are unchanged. The fresh output directory is
`verification/cloud/evidence/native-conagua-default-failure-preservation-v4`.
The manifest schema is `native_conagua_failed_attempt_preservation_manifest_v4`;
split metadata and parts also use V4 names. No V3 output is resumed or rewritten.

The exact exit-1 outer/runner failure, failed phase and two admitted-declaration
warnings remain mandatory. Child build/freshness `[0, 0]` does not establish
accepted build integrity. The failed receipt has no successful output hash map
or final-memory file; none is fabricated. There is no successful native audit
branch, waiver, retry, source repair, certificate or reuse authorization.

The same-buffer JSON verifier, six-field leader/raw-stat checks, complete
artifact byte/stat correspondence, Git/payload inode separation, hardlink
topology, exclusive new writes and retained input/output observers remain.
The complete bounded single-member gzip CRC/ISIZE/EOF validator, physical tar
end/padding validator and embedded-inventory metadata checks are unchanged.
Numeric tar owners remain authoritative and owner names remain empty.

The original archive is retained; archives over 100,000,000 bytes get verified
parts no larger than 64 MiB, with exact concatenation and a local ignore rule
excluding only the whole archive. The four whole input-inventory passes,
archive-source read and repeated archive/part hashes retain the resource costs
documented in `NATIVE_CONAGUA_FAILURE_PRESERVATION_V3.md`. Actual disk/memory
admission and scheduling remain root's separate decision. No concurrency or
cache-reclaim assumption is made.

The final manifest still reports `selected_distribution_or_unrelated_generations_copied=false`;
V4 now enforces that source-path boundary before reading those files. The fields
`build_integrity_accepted`, `successful_native_audit_run`, `proof_acceptance`,
`full_port_complete` remain false. All finite-observation and later-consumer
reverification limitations from V3 remain explicit.

## Validation

The 80-case isolated suite retains all 64 V3 cases and adds sixteen source-scope
cases. Negative cases instrument file opens and metadata calls, proving that
forbidden paths were not touched through extra controls, root references,
diagnostic snapshots, launch reviews/plans, consistently rebound launch and
receipt input maps, top-level references, the request path, fixed controls and
inventory controls. Positive cases preserve approved metadata directories,
the exact outer-log exception and the known Python alias. Binary files in
control directories and directory-alias escapes are refused.

Two initial development outcomes are preserved under
`evidence/native-conagua-failure-preserver-development-v4/`: the inherited
synthetic worker initially lived outside the new allowed frozen-worker
directory, and the old deepest-first ancestor order reached a missing
descendant before rejecting the alias. The fixture was moved into the real
source-plan directory, and ancestry is now checked root-first. Neither run
performed any actual preservation or input-tree mutation.

Real process/network/lock operations and nonfixture byte/fd reads are blocked
in the tests. V4 preparation read only repository source/review files and
temporary synthetic fixtures, not the actual native trees, terminal records,
tool prefixes or process table. V3's separately authorized diagnostic reads
remain recorded in its preserved source packet and are not replayed here.
