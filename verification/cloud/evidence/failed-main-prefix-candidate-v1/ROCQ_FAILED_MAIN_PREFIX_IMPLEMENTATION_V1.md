# Separate failed-Main prefix candidate

This packet implements the source-only scope authorized by root design review
`b2f2fb8840e375c63d445103cf2e3f03eb8407935fe5200eb6d44581ff1e0824`.
It is pending independent/root source review. No actual build, prefix,
preparation, proof command, certificate or consumer was used or created.
Tests use isolated temporary fake files and block native paths, processes and
locks. Frozen historical helpers, sources, archives and success-only gates are
unchanged. `proof_acceptance`, `full_port_complete` and `usable_as_origin`
remain false.

The implementation is split into three files:

- `rocq_failed_main_prefix_common.py`: pure failed-1b44 origin, archive,
  dependency, two-kind lineage, fresh-copy, environment and receipt checks.
- `rocq_failed_main_prefix.py`: separate prepare/execute entrypoints. Prepare
  copies verified historical bytes into a fresh generation. Execute compiles
  nothing and runs exactly two dependency commands followed by a whole-subset
  recursive kernel. It does not invoke any existing successful-Main auditor or
  certificate issuer on the failed run.
- `review_rocq_failed_main_prefix.py`: read-only completed-result reconstruction
  from explicit result/request/preflight SHA256 anchors. It imports shared pure
  validators, not the execution entrypoints, and retains two passes and a
  combined final observer for all new kernel/dependency raw evidence.

The externally anchored origin specification has schema
`rocq_failed_main_prefix_origin_v1`, an absolute prefix, and exact bindings for
the failed result, identity, request, literal launch, outer exit-1 collection,
archive, archive manifest and before/after inventory. Its explicit boundary
lists completed names in actual sort order, the first failed name, complete
suffix, reused names and derived maximal frontier. All lists are reconstructed.
The reviewed actual boundary remains 1,713 of 1,722 modules, with 269 copied and
1,444 compiled histories and frontier `SourceParallelWorkerStopAvailability`.
Tiny explicitly anchored boundaries are used only in isolated fake fixtures.
This is not general success-result chaining or a relocation adapter.

Original staged sources and canonical controls must remain byte-identical;
archive metadata also binds their original file identity. Old working-tree
source paths in plan rows are historical labels: the archive's old repository
bytes are compared with old staged bytes and complete pins. Present working-tree
`.v` files are not substituted into historical receipt inputs. The repaired
QueueMutex source stays in place and is outside the copied subset. Original
fresh/partial269/Main generations remain required, with original paths and
complete compiler/copy/kernel histories retained.

Preparation writes immutable source/object copies, copy lineage records,
origin metadata snapshots, a complete copy/index manifest, subset plan,
environment manifest, request and preflight. Existing destinations and overlaps
with historical generations or the toolchain are refused. It returns only the
request/preflight hashes captured before validation. A failed preparation is
preserved and cannot be resumed.

Execute requires explicit reviewed request/preflight hashes, isolated Python
(`-I`), a dedicated single thread, no custom signal callbacks and the pinned
producer interpreter. It rejects active unsupported runtime/loader overrides,
replaces the entire process environment with the exact manifest and applies
absolute selected tools through the unchanged Linux runner. The initial
implementation supports only pinned native ELF tool files; unknown shebang or
launcher forms fail before proof execution. It does not assume actual tool
format without a later authorized preparation check.

The manifest's six runtime values equal the historical selected prefix. PATH
contains only its `bin`, locale/TZ are fixed, and HOME/TMPDIR are empty private
directories. Every new receipt binds the manifest and its own immutable
environment-application record. Post-call records bind actual receipt hashes
and unchanged environment checks. No nonexistent raw runner `env` attestation
is invented. Both dependency outputs are mandatory and checked before the
kernel starts. Policies are 1 GiB/120 seconds/7 GiB reserve for each dependency
command, then 16 GiB/3,600 seconds/7 GiB reserve for the kernel.

The new resource checker recomputes visible cgroup/host headroom, cap-plus-reserve
admission, summed owned-group RSS, sampled minimum/maximum values, primitive
process identities, recorded sample timing, final ancestry and OOM-counter
changes. It performs no live resource reads. The frozen runner still supplies
the actual process-group monitor. Recorded samples are not an allocation
reservation or proof that an unsampled peak could not occur. Original ancestor
policy authority is not retroactively strengthened.

The completed auditor requires the new result's exact schema and all three
passing command roles, full copied closure, empty unsafe categories, exact
receipt/input/environment links, unchanged originals, complete prefix bytes and
membership, and retained lexical aliases. Final source/provenance callbacks
precede the final combined evidence recheck and exact prefix-membership scan.
It reports the historical outer exit as 1 and leaves new outer exit and
post-exit group observation null. Root must collect those actual facts
separately. No producer PID, outer success or future consumer authority is
invented. Checks are finite observations, not an atomic filesystem snapshot.

Development diagnostics are preserved under
`evidence/failed-main-prefix-fixture-source-v1`,
`evidence/failed-main-prefix-common-source-v1`,
`evidence/failed-main-prefix-resources-source-v1`, and
`evidence/failed-main-prefix-producer-source-v1`. They include the initially
overbroad test read-only blocker, accepted boolean-PGRP counterexamples, and
the accepted late-preflight-anchor counterexample before their corrections.
Final frozen test results and exact candidate hashes are recorded separately.

Actual preparation/execution needs a later explicit root gate and a concrete
reviewed origin specification. Any future reusable-origin consumer is a
separate source-review task and is absent from this packet. The failed suffix,
whole worker/caller composition, fairness and native correspondence remain
outside this certificate's scope.
