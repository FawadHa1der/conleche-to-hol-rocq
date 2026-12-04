# ConAgua preservation V2: source-only correction

This separate script corrects the rejected V1 preserver. V1, its 18-test packet,
all 13 independent counterexamples and the seven-finding rejection remain
unchanged. Nothing in this packet records an actual ConAgua terminal outcome,
group scan, audit, preservation request or archive. No active/native/tool/proc
bytes were read, and no actual producer, auditor, process, lock or compiler was
invoked. Tests use temporary synthetic files only.

The V1 rejection is
`native-conagua-preserver-independent-source-rejection-v1.json`, SHA256
`c89cca28fb3b0d61ba27eeb6935f895f21c417be092c454b1b1b7a53d35bfe8d`;
its frozen evidence manifest is
`4fb8c95c4f986b1a5788c9ce2683eb1f881c1d2d6fd33594dea9a4a345a01c18`.

The three input trees remain fixed:

- `/workspace/.proof-native/native-builds/v1/con-agua` — source, Kraken,
  generated native artifacts, traces and warning stores.
- `/workspace/.proof-native/native-core-attempts/conagua-default-v1` — worker
  output, compiler wrapper, phase/artifact records, build and freshness logs.
- `/workspace/.proof-native/native-core-jobs-v1/conagua/20261204T062720-214457ab7b844ec0a7f93e59cbbafd99`
  — complete selected raw runner attempt.

Every local `.git` node is inventoried, including regular-file hashes and
metadata, but no Git payload is archived. External Git storage named by a
pointer or symlink is not traversed or copied. The pointer/link identity is
retained; a symlink's resolution is recorded without recursing into its target.
Source inventories, pinned commits and the independently completed strict audit
remain the provenance anchors. This is explicitly not a complete Git archive.

V2 rejects any inode shared between excluded Git bytes and payload, any regular
inode with an unlisted hardlink owner, and any payload symlink into excluded
Git. Repeated control references to the same canonical path count once.
Ordinary internal non-Git hardlinks remain supported only when every distinct
owner is inventoried. Tar readback checks the exact original device/inode
relation: the first member must be regular, and subsequent members must point
to that first member as hardlinks. Equal bytes alone cannot justify a hardlink.

All input and output directory ancestry must be real directories, bound by
device/inode/type/mode/owner. The output must be canonical, fresh and disjoint
from every input before any write. Parent directories are rechecked at write
boundaries. New files/directories are created relative to a checked directory
descriptor, using exclusive/no-follow file creation; chmod is applied to the
new file descriptor. A redirected pathname cannot make these writes operate on
an original source file. Directory aliases are unsupported and fail closed.

The only supported external control leaf alias is the already source-recorded
Python alias:

```text
/opt/codex/runtimes/codex-primary-runtime/dependencies/python/bin/python3
  -> /opt/codex/runtimes/codex-primary-runtime/dependencies/python/bin/python3.12
SHA256 fa67443527ed9647f760d807e2a38f26340757123e643c4639cf273ed15d5ea7
```

The alias path, link text, identity and exact resolution are retained; the
canonical target is separately hashed, inventoried and archived. Both are
checked again. Unknown control aliases, target aliases and directory aliases
fail. This exception comes from the frozen native command plan and root's
previously observed `remaining100-root-outer-launch-plan-v2.json` metadata;
V2 preparation did not inspect the actual Python installation.

Every JSON control is read once into a retained buffer, hashed against the
explicit expected digest and parsed from those same bytes. No terminal gate
reopens a path to obtain its parsed value. File descriptors and pre/post lstat
identities must agree. The input observer retains exact hashes and identities
through publication; later rechecks supplement the same-buffer binding. JSON
duplicate keys, nonfinite constants and exponent overflow are rejected.

The output observer similarly retains the archive, inventories, scope,
transport parts, split manifest, ignore file and final manifest. Its checks
cover exact output membership, exclusive regular leaves, bytes and identities.
The archive anchor is captured before readback and must remain unchanged after
readback; no newly computed replacement digest is inserted into the manifest.
All sidecars and parts remain in this same observer. The last observer check
occurs after input/provenance callbacks and final manifest creation. A return
value is emitted only after this last complete check, using the retained final
manifest anchor. A failed run can leave diagnostic outputs, including a
manifest candidate; no output file alone establishes successful execution.
The coordinator must collect the real exit and retain it with the archive.

The source-only tests include the exact 13 original attack mechanisms as
expected refusals, positive internal hardlinks/aliases, the specific Python
alias, whole archive readback, split reconstruction, synchronous/asynchronous
audit records, and mutations at readback, splitting and manifest-save
boundaries. Real process/network/lock operations and nonfixture byte reads are
blocked in the fixtures.

## Required future terminal request

Root must separately authorize actual preservation only after collecting native
session **2970**, observing its exact runner group absent, and collecting the
successful frozen strict audit. None of those future records is asserted to
exist by this source packet. The request is an explicitly hashed coordinator
attestation, not a server signature or independent proof.

The request has exactly these top-level keys:

| Key | Required value |
| --- | --- |
| `schema` | `native_conagua_terminal_preservation_request_v2` |
| `authorization` | `root_authorized_readonly_after_collected_terminal_group_absent_and_strict_audit` |
| `preserver_sha256` | Exact reviewed SHA256 of `preserve_native_conagua_v2.py` |
| `references` | Ten references below, each exactly `{path, sha256}` |
| `extra_controls` | Absolute canonical regular-file paths mapped to SHA256; the fixed Python alias is the only exception |
| `output_directory` | `/workspace/conleche-to-hol-rocq/verification/cloud/evidence/native-conagua-default-actual-preservation-v2` |
| `proof_acceptance` | `false` |
| `full_port_complete` | `false` |

The ten references are `outer_collection`, `outer_outcome`, `preflight`,
`group_absence`, `strict_audit`, `strict_audit_collection`, `receipt`, `phase`,
`artifacts`, and `outer_log`. Receipt/phase/artifact paths are fixed under the
three selected roots. Their digests must agree with the exact audit and actual
runner outputs. Raw attempt membership must equal the final receipt's evidence
set plus `receipt.json`; every raw file and both worker logs are bound.

The known producer schemas are mandatory:

- Outcome: `native_conagua_default_actual_outer_outcome_v1`.
- Preflight: `native_conagua_default_actual_launch_preflight_v1`.
- Planned native collection:
  `native_conagua_default_actual_outer_session_collection_v1`.
- Planned strict-audit collection:
  `native_conagua_default_strict_audit_outer_session_collection_v1`.
- Group observation: `native_conagua_post_terminal_group_absence_v1`.
- Strict report: `native_conagua_completed_phase_audit_v1` from frozen auditor
  `d6822f2384f38d50c82b0cfd4e1c4ac2da865e3a7f455fbb20d65b0cd226798c`.

Each collection includes `schema`, UTC `recorded_utc`, `tool`, `arguments`,
the exact returned `tool_result`, `session_id`, and both false flags. For
`write_stdin`, both top-level and `arguments.session_id` must be the same
positive primitive integer; the native collection must name 2970. For a
synchronously completed `exec_command`, `session_id` is null and arguments
must not supply a non-null session. Incidental tool result fields may remain;
the entire raw collection is hash-bound. Exit must be primitive integer zero,
and full stdout must parse as the exact outcome or audit report descriptor.
No prior HOL collection is interpreted as native evidence; optional prior
controls are retained only by their explicit hashes.

The strict-audit collection also records this exact argument vector, using the
native launch plan's already pinned Python path:

```text
PYTHON -I -B /workspace/conleche-to-hol-rocq/verification/cloud/review_native_conagua.py
  --receipt EXACT_FIXED_RECEIPT_PATH
  --receipt-sha256 EXACT_FINAL_RECEIPT_SHA256
  --report EXACT_NEW_REPORT_PATH
```

Root source-checked the auditor's `-I -B` support. This is a future required
invocation, not an operation performed by this preserver. Collection stdout
must bind the report's exact path and SHA256. Warning-review-pending status is
preserved as pending; it cannot become proof acceptance through archiving.

The group record has exactly `schema`, `receipt` (the exact reference),
`leader`, `started_utc`, `finished_utc`, `observations`, `members`, `errors`,
`disappeared`, and both false flags. The full leader has positive primitive
`pid`, `ppid`, `pgrp`, `start_ticks`, with `pid == pgrp`. Each observation has
exactly positive primitive `pid`, `pgrp`, `start_ticks`, a valid process `state`,
and raw `raw_stat`; the raw PID/state/group/start ticks must agree with the
structured fields. Duplicate observed PIDs/identities and duplicate or
overlapping disappeared PIDs fail. Members/errors must be empty and no
observation may belong to the original group. UTC scan times must follow the
collected outcome's finished timestamp. This validates a coordinator's raw
observation record; the preserver does not inspect `/proc` or independently
establish that an enumeration was exhaustive.

Both receipt and phase require primitive integer schema 1, exact successful
producer statuses and false acceptance flags. The selected receipt leader must
equal the scan leader. Outer/preflight/audit schemas, primitive exit codes,
UTC timestamps and false scope flags are checked explicitly.

The original source inventories, worker/runner source, native launch/reviews,
auditor/common helper, installation receipt, compressed tool inventory, actual
receipt inputs and requested extra controls are included. The selected Lean
distribution is not recursively read or copied. Additional root/peer review,
audit execution and collection metadata should be supplied as `extra_controls`
when available before freeze. Later reviews bind the frozen archive one-way.

Actual invocation after separate root authorization:

```text
python3 -B verification/cloud/preserve_native_conagua_v2.py
  --specification ABSOLUTE_NEW_REQUEST_PATH
  --specification-sha256 EXACT_REVIEWED_REQUEST_SHA256
```

The preserver has no resume/overwrite behavior. Original artifacts and sources
are never edited or deleted. It streams a gzip/PAX archive and readback with
complete payload membership and metadata checks, then requires identical
before/after input inventories. Atime is excluded; unrelated ancestor directory
times/link counts are excluded while directory identity/type/owners remain
bound. Input-tree directory metadata remains exact.

Archives over **100,000,000 bytes** retain the original file and receive ordered
parts of at most **64 MiB**. Each part and the concatenation are verified against
the original retained archive anchor. A local `.gitignore` excludes only
`/whole-native-generation.tar.gz`; all parts and metadata remain committable.
Root separately handles actual disk admission.

These are finite byte/identity observations, not an atomic filesystem snapshot
or protection against mutation after the final observation. Every eventual
consumer must verify its own anchors. Preservation grants no fixture coverage,
ABI/ISA/native semantic correspondence, certificate, chaining authorization or
full-port completion. Both acceptance flags stay false.
