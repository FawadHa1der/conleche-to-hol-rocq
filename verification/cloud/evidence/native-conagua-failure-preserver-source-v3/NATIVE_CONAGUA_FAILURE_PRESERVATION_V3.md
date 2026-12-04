# Failure-only ConAgua preservation V3

This is the concrete source implementation of the separately reviewed proposal
`NATIVE_CONAGUA_FAILURE_PRESERVATION_CONTRACT_V3_PROPOSAL.md`, SHA256
`4988ac751a620fc4af199eae37bae7f435054e48600bd0bcdbd5f55d3466f082`.
Root authorized its source implementation in
`native-conagua-failure-preservation-root-contract-review-v3.json`, SHA256
`dc02488c2679aae4f0082cbebca4b29af7ef3d282d7f1f9373d5a66d44277e27`.
Actual preservation still requires independent source clearance, root source
clearance, measured resource/disk admission and explicit scheduling.

The exact twelve terminal/log anchors, failed-attempt request keys, false flags,
three original roots, fixed Python alias, Git exclusion and failure-only output
schema are specified in that proposal and implemented in
`preserve_native_conagua_failure_v3.py`. V1/V2 and their rejected evidence are
unchanged. No successful native audit is required or fabricated. A success
receipt, successful phase, successful-audit reference, altered failure reason,
output hash map inserted into the failed receipt, or fabricated final-memory
file is refused.

The current native receipt is explicitly `command_failed`, exit 1; the phase
is `failed` with `RuntimeError: Compiler reported an admitted declaration`.
The recorded build/freshness child exits `[0, 0]` remain separate facts. The
two exact vendor Challenge admitted-declaration warnings and the complete
warning array remain bound to the producer artifact inventory and root's
failure diagnosis. They are never converted to an accepted build.

The complete six-field leader exactly matches frozen `linux_job.py`:
`pid`, `state`, `ppid`, `pgrp`, `start_ticks`, `rss_bytes`. The identity fields
must be positive integers, RSS a nonnegative integer and state a supported
process state. Exact receipt/group-record equality and raw-stat observation
agreement remain mandatory. The script never scans `/proc`.

All input JSON is hashed and parsed from the same buffer, with retained
identities and ancestry. Failure receipt, raw request, launch argv, normalized
Python target input, producer/runner source hashes, policy, expected output
paths and both child command arrays are reconstructed. The failed receipt's
four raw evidence files are preserved; phase and artifact hashes are separately
coordinator-anchored because this receipt has no successful `outputs` map.

Before creating the new destination, V3 inventories all three selected trees
and all controls. It checks each recorded artifact's actual hash, size and
six-part producer stat identity against that inventory. This is a byte/identity
preservation check, not the successful native build auditor. Root diagnosis
references and all named diagnostic snapshots remain exact controls. The
selected tool distribution is not traversed or copied; its inventory and
installation receipt remain preserved references.

The fresh destination is
`verification/cloud/evidence/native-conagua-default-failure-preservation-v3`.
The script retains every original artifact and source unchanged. The only
payload exclusion is local Git metadata, whose identities/hashes are retained;
external Git storage is not traversed. Git/payload inode sharing, unlisted
hardlink owners and aliases into omitted Git fail. Repeated canonical control
paths count once, and genuine internal hardlink relationships remain exact.

All directory ancestry must be real and retain its identity. New writes use
checked directory descriptors, exclusive/no-follow creation and descriptor
chmod. Only the explicitly bound Python leaf alias is supported among control
aliases; its canonical target bytes and both identities are retained.

## Complete compressed and tar envelope

V3 writes a single level-1 gzip member with empty filename and mtime zero.
Readback requires its exact ten-byte writer header, uses a bounded zlib decoder
and reaches physical EOF. The decoder validates CRC32 and ISIZE. Truncated
trailers, invalid checksums/lengths, additional gzip members and every byte
after the first member are refused, including zero compressed suffixes.

An independent physical tar framing checker receives every decompressed byte,
including data already buffered beyond tarfile's logical end. It validates
header checksums and supported regular/directory/symlink/hardlink/PAX types,
member payload sizes and zero member padding. Per-file PAX metadata is limited
to 1 MiB, strictly parsed with supported unique keys and finite timestamps;
global/sparse/GNU extensions and malformed metadata are refused.

The physical checker requires two full zero end blocks and exactly the zero
padding produced by the writer's 10,240-byte record alignment. Missing padding,
extra zero records, nonzero suffixes, an appended tar payload and incomplete
records are refused. Physical payload-member count must match the exact
semantic member set. There is no in-memory multi-gigabyte tar or second full
decompressed archive.

The semantic pass verifies every expected payload's type, numeric uid/gid,
mode, mtime, size, symlink target, hash and original device/inode hardlink
relationship. The embedded inventory sidecar uses its own retained output
metadata and receives the same complete checks. Its former metadata exception
is removed. The writer clears uname/gname, and readback requires them empty,
so future name-based extraction cannot override the preserved numeric owners.

The same output observer retains the compressed archive, both inventories,
scope, split parts, split manifest, optional ignore file and final manifest.
It validates exclusive leaves, hashes, identities and complete output
membership after every remaining provenance callback, including after final
manifest creation. Only a retained validated final anchor is returned. A
failed execution can retain diagnostic outputs, including a manifest candidate;
no file alone establishes a successful archival execution. Root must collect
the actual outer exit separately.

Archives over 100,000,000 bytes retain the original compressed archive plus
ordered parts of at most 64 MiB. The original identity remains fixed, every
part is rehashed, and streamed concatenation must equal the whole archive.
The local `.gitignore` excludes only `/whole-native-generation.tar.gz`.

## Resource and observation limits

The original trees undergo four full inventory passes and one archive-source
read: approximately five times the original payload size, before additional
control checks. Current recorded native artifact payload is about 4.95 GB;
Git metadata, sources and logs add further input bytes. These are estimated
read counts, not an actual measured preservation run.

Output guards repeatedly hash the complete archive and prior split parts.
For compressed size C and K = ceil(C / 64 MiB), split-time output-check reads
grow approximately O(K*C), in addition to archive construction, readback,
part writing and final concatenation. This deliberate repeated coverage may
populate page cache and incur substantial I/O while another proof runs. It is
not permission to run concurrently with any proof/native job. Root separately
chooses measured admission and scheduling; no cache reclaim is assumed.

Payload processing is streamed. The gzip reader buffer is at most two 1 MiB
chunks; physical PAX metadata is bounded to 1 MiB. Inventories, expected
artifact maps and tar member bookkeeping scale with file count. The tests
measure the gzip-buffer bound on an 8 MiB synthetic compressible file; they do
not establish actual peak process RSS, page-cache pressure, archive size or
runtime for the real generation.

These are finite observations, not an atomic filesystem snapshot or a promise
against changes after the last observation. Later consumers must verify their
own hashes/identities. Both old failure statuses remain explicit in the final
manifest, and `build_integrity_accepted`, `successful_native_audit_run`,
`proof_acceptance`, `full_port_complete` are all false. There is no native
semantic, axiom-closure, fixture, ABI/ISA, certificate-reuse or full-port claim.

## Isolated validation and authorized reads

The test suite contains 64 cases: the adapted 43-case V2 suite (including all
13 original counterexample mechanisms), all five V2 findings with the real
six-field leader now a positive case, and further gzip/tar framing, artifact
identity, false-acceptance and publication-boundary cases. Fixtures block real
process/network/lock calls and restrict byte/fd reads to temporary synthetic
files and this new source. No actual preservation is invoked by these tests.

The first development run retained one fixture setup error and two outdated
assertion failures: the now-populated fixture evidence directory could not be
rmdir'ed for the alias test; ancestry was rejected earlier by the stricter
child argv gate; and an expected diagnostic message changed. Its source/test
snapshot and terminal record remain under
`evidence/native-conagua-failure-preserver-development-v3/`. Corrected fixtures
reach the intended guards. No production archive was involved.

For this preparation, root separately authorized read-only inspection of the
exact collected terminal JSON, phase/artifact JSON, named build/freshness/worker
and outer logs, and repository diagnostic/source controls. Those reads occurred
and are not described as fictitious or purely synthetic. No actual whole-tree
walk/archive, tool-prefix read, process-table read, proof job, source repair or
certificate issuance occurred. The final source packet distinguishes these
authorized diagnostic reads from the isolated test execution.
