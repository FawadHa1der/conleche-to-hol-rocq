# Proposed V3 failure-only preservation contract

This is a proposal for root review before a failure gate is implemented. It
does not authorize an actual tree walk, archive, retry, source edit, successful
audit, helper build or acceptance. V1/V2 and both rejections remain frozen.
Only the explicitly authorized terminal JSON/log files and repository controls
were read to prepare this proposal; no native tree, selected tool distribution
or process table was traversed.

## Exact observed failure

Native outer session 2970 was collected with primitive exit 1. The two recorded
worker child commands (default build and no-build freshness) returned 0, but
the frozen worker refused the admitted declarations and its phase status is
`failed`. The canonical runner receipt says `command_failed`, exit 1, failure
`RuntimeError: nonzero command exit`. The phase error is exactly
`RuntimeError: Compiler reported an admitted declaration`.

The worker artifact inventory records two `declaration uses `sorry`` warnings
at `vendor/con-leche/ConLeche/Challenge.lean:123:8` and `:132:8`, both under
`project` / `lib/lean/ConLeche/Challenge.trace`. Root's bounded diagnostic record
identifies `ConLeche.model_exists` and `ConLeche.no_False_declaration`.
All 21 recorded warnings must be retained unchanged. The proposed archive
would not waive warnings or promote child exit 0 into accepted build integrity.

Observed anchors:

| Record | SHA256 |
| --- | --- |
| Canonical runner receipt | `db73551a6ff00bfbff6e8e2734f79fed2a57ddc6fd893de17de81b5638bd0d80` |
| Worker phase | `0213231f35d7459c94bc6052f27c7aab858fd2d8dc9323435568b167c85bf777` |
| Worker artifact inventory | `6c03be0f1e7f5e8e3e225d06730dd71994e88468de7374b10915890c0de814ae` |
| Outer collection | `b48ef569256b5a0029814e2210b58d51fae530c93afca8d392a753be98f277ff` |
| Outer outcome | `6c71e0846a9acb5e6f4aa5e3fce99ae9807d6f802764ea8e1330507ea22b9fa5` |
| Original launch preflight | `1920e985a6c4bd067f1716e8cd4cfc6800a181793d53269acad0753d87878714` |
| Post-terminal group absence | `82f959d6b8cdbb7a9dac65d6ce29f508e71cdf5496af543feb8e73b198996702` |
| Root failure observation | `26f8abadd4932a1b520dad5fb3c2e294abfc93c0f612a724ebbdce41425a1dbb` |
| Build log | `72f745e2edf9476006507133fa5bcbda511f7dda703f83dbef989ebdcfd6b383` |
| Freshness log | `ec1ea2e4c4922b391563147b7d63fd70b851d0aecc7a01b359b9c7c6ad5e167d` |
| Worker command log | `93946c84adafb35d119166f53ab86de19569acfbbf7b1ddfaf86085aed1294bd` |
| Outer wrapper log | `4282e5a9a14bae16a149c4e009dbcca104eb6570e368908a25d7a920be683cec` |

Unlike a successful receipt, this failed receipt has `expected_outputs` but no
`outputs` hash map and no `final-memory.json`. The failure gate must require
that exact shape; it must not fabricate missing fields or claim the runner
signed phase/artifact output hashes. Those files are separately anchored by the
coordinator, with the phase's artifact-inventory SHA checked against the exact
artifact reference. The final raw receipt binds precisely four evidence files:
`admission.json`, `command.log`, `request.json`, `samples.jsonl`.

## Proposed request and gate

Use a separately named script `preserve_native_conagua_failure_v3.py`, with
request schema `native_conagua_failed_attempt_preservation_request_v3` and
authorization literal
`root_authorized_readonly_failed_attempt_after_collected_exit1_and_group_absence`.
Top-level keys are exactly `schema`, `authorization`, `preserver_sha256`,
`references`, `extra_controls`, `output_directory`, `build_integrity_accepted`,
`successful_native_audit_run`, `proof_acceptance`, `full_port_complete`; the last
four fields must be primitive `false`.

`references` has exactly twelve `{path, sha256}` records: `outer_collection`,
`outer_outcome`, `preflight`, `group_absence`, `root_failure_observation`,
`receipt`, `phase`, `artifacts`, `outer_log`, `build_log`, `freshness_log`,
`worker_command_log`. There are no successful-audit/report/collection keys and
no fallback from a failed success-audit gate. The request must pin the exact
terminal anchors above, not an arbitrary failed generation. All JSON must be
hashed and parsed from the same retained buffers, and all original identities
and directory bindings must survive the final checks.

Validate the actual existing outer/preflight/collection schemas. Collection
session_id and arguments.session_id must both be primitive integer 2970; its
primitive exit must be 1 and full stdout must equal the separately anchored
outer outcome. Outcome exit is also primitive 1. The launch argv must equal
the frozen launch plan, preflight, collection/outcome and canonical runner
command contract. All acceptance flags remain false. Compare UTC timestamps
in order without replacing the original records.

Require the exact six-field frozen-runner leader:
`pid`, `state`, `ppid`, `pgrp`, `start_ticks`, `rss_bytes`. Identity fields are
positive primitive integers, RSS is a nonnegative primitive integer, state is
an allowed Linux process state, and `pid == pgrp`. Preserve exact leader
equality between receipt and group observation. Validate every raw process-stat
observation against pid/state/pgrp/start_ticks, duplicates and disappeared
identities; require no members/errors and a scan after the actual terminal.
The preserver validates the recorded coordinator observation without scanning
`/proc` or calling it an independently exhaustive process proof.

Require exact failed runner status/error/exit, exact failed worker phase/error,
and the two exact declared default-target child argv arrays with integer exits
`[0, 0]`. Check both log hashes and the failure command log against their
recorded anchors. Preserve the full raw resource policy, samples and summaries;
do not claim a successful independent native resource/build audit.

Validate the artifact inventory/phase/root-observation linkage and the two
exact admitted-warning records. Compare the root diagnostic's recorded warning
array and artifact owner counts with the pinned inventory. The full inventory
records 33,640 project files, 272 Kraken files, 1,366 warning-store files and
4,952,506,635 artifact bytes; these are recorded producer counts until actual
archive inventory/readback establishes preserved payload membership.

The anchored root failure observation is a diagnosis, not a successful native
audit. Preserve it and all eleven named diagnostic snapshots via their recorded
hashes as controls. The diagnostic original-source/trace hashes remain linked
to their original paths; no original source/trace is read during this proposal.
At authorized actual preservation, those originals will be covered by the full
source/build tree inventory and checked against the root references. Compressed
diagnostic snapshots are copied exactly as opaque controls, not substituted for
the canonical original phase/artifacts/evidence files.

## Archive scope and retained safeguards

The same exact three roots remain selected: staged ConAgua source/build tree,
`native-core-attempts/conagua-default-v1`, and the exact
`native-core-jobs-v1/conagua/20261204T062720-214457ab7b844ec0a7f93e59cbbafd99`
attempt. Preserve every artifact, wrapper, log, raw receipt and source byte
except the explicitly excluded Git metadata payload. Local Git hashes and
identities remain recorded; external Git storage is not traversed. Reject
payload/Git inode sharing, unlisted hardlink owners and payload aliases into
Git. Preserve exact internal hardlink topology, canonical real ancestry,
checked directory-descriptor writes and the single fixed Python alias.

Use a fresh exclusive output directory
`verification/cloud/evidence/native-conagua-default-failure-preservation-v3`.
No resume, original mutation, deletion, warning filter or source repair is
permitted. Copy exact frozen producer/runner/launch/source/tool-inventory
controls and the root diagnostic metadata; do not copy/read recursively the
selected Lean distribution or unrelated generations. Actual disk admission
remains root's separate responsibility.

Correct the V2 archive engine independently of the new failure gate:

- Require the complete single gzip member through checksum, ISIZE and EOF;
  reject truncated trailers, corrupt CRC/length, concatenated members and any
  additional compressed bytes.
- Consume every decompressed tar byte, including the complete final end blocks
  and only the writer's declared zero padding. Reject additional headers/data,
  malformed/incomplete records, nonzero padding or an unread trailer.
- Validate the embedded inventory sidecar's exact type, size, mode, uid, gid,
  mtime and byte hash using its retained output metadata.
- Keep decompression/validation streamed and memory-bounded, with explicit
  limits on metadata records; no in-memory multi-gigabyte tar or implicit
  second full decompressed archive.
- Retain the archive and every sidecar/part's hashes, exclusive ownership,
  identities and exact output membership through final publication. Return
  only retained anchors after the last check, never a freshly substituted hash.

Retain the original compressed archive. If it exceeds 100,000,000 bytes, split
into at most 64 MiB parts and verify exact ordered concatenation. Preserve the
split mapping and a `.gitignore` excluding only the whole compressed file.
Failures retain diagnostic archival output and never modify originals.

The resulting manifest schema must be
`native_conagua_failed_attempt_preservation_manifest_v3`, with status
`failed_attempt_preserved_raw_bytes_and_archive_integrity_verified` and the
four false acceptance/audit flags. It may certify only preservation/readback
of this failed attempt, not accepted build integrity, successful native audit,
axiom closure, fixture/ABI/ISA correspondence, certificate reuse or full-port
completion. Original failure status/error/warnings stay explicit.

Source clearance and isolated regression success do not authorize actual
preservation. Root reviews this contract first, then the concrete source and
peer tests, then separately grants the actual archive invocation.
