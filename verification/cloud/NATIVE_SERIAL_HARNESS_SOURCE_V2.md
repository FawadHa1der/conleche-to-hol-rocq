This is a new source-only increment. It preserves the original recipe, pure
protocol and v1 runtime design unchanged. No native/Lean/compiler command,
fixture run, actual default-build auditor replay or proof lock was used to
prepare this increment.

Implemented, pending root review and eventual real validation:

- `native_followon_runtime_v1.py`: exact concrete single-job plan, fixed child
  argv/environment/resource shapes, canonical full runner argv/request and
  direct-parent lock identity, primitive file/path/snapshot checks, and visible
  descendant checks. Its pinned helpers execute the exact source bytes hashed.
- `native_fixture_outcome_v1.py`: one ELF child only. It records primitive exit,
  signal, deadline and timer action, stdout/stderr, input hashes and parent
  contract. It preserves successful nonzero child exits as data. Worker exit
  zero means raw recording only. Any eventual result requires the finalized
  unchanged `linux_job.py` receipt and a separate actual evidence audit.
- `native_followon_coordinator_v1.py`: prerequisite replay and eight-phase
  preflight design only. It requires both externally anchored completed build
  reports, checks their exact schemas/controls/targets/warnings and reruns the
  pinned read-only auditors against their canonical receipt anchors. Replayed
  audit dictionaries must equal the anchored reports. Missing con-agua stops
  before bulk replay, output creation or a child launch. No native phase
  dispatcher or fixture evidence auditor is implemented by this coordinator.
- `native_followon_classifier_v1.py`: pure stage-sensitive compiled/reference
  classification. It matches pinned `main.c`, `e2e.py` and `Ref.lean`, including
  `ok 1` having native exit **3**, not 1. Recognized printed verdicts must agree
  with actual primitive exits. Missing/stub/exhausted/unknown results, malformed
  observations, both-sided timeout/memout and externally supplied outer stops
  fail. The upstream generic-error/nonaccept case retains its weak diagnostic
  label with `native_error_claims_nothing=true`; it is not a logical rejection
  claim. All comparisons remain unauthenticated diagnostics.

The runner cleanup boundary is now based on its actual frozen code. After
leader exit, `linux_job.py` rejects **live** owned workers, but it can accept
zombie descendants and reap known adopted children in `finally`. Thus the new
raw worker cannot rely on runner success to prove that no extra process was
created. It scans the dedicated runner's visible descendants plus the owned
process group and rejects every observed extra process, including zombies or
adopted/escaped descendants. It holds its one child unreaped with `waitid` and
`WNOWAIT` through the final check, reaps it, and checks again. A future completed
phase audit must also reject extra sampled identities, cleanup/stop actions and
nonpassing outer receipts. These checks are sampled observations, not a hard
no-fork guarantee or OS isolation proof. The runner remains byte-identical.

Child timeout handling uses one pidfd-directed SIGKILL after the pinned child
deadline. It records the actual return code and requires `-SIGKILL`; a race with
normal completion fails instead of becoming an expected timeout. The runner
owns the separate outer wall/RSS/reserve policy and cleanup on worker failure.
An interrupted worker or outer stop cannot supply an accepted timeout result.
For expected-verdict fixtures, only the two recorded expected-124 IDs have a
10-second child timer; ordinary fixtures use 300 seconds, the expected-134 case
uses 900 seconds. Broader native/reference jobs use 60/120 seconds. Each proposed
outer profile adds 30 seconds, uses 8 GiB RSS and a 7 GiB reserve. These are
source-frozen proposals; root must review concrete resources and live admission
before launch. No RLIMIT_AS or runner containment changes are introduced.

Output handling rejects all unexpected root entries. The four environment
directories must retain their original identities and remain real, empty
directories. Log files remain bound to the original exclusive read/write file
descriptors given to the child: ordinary regular file, no symlink, one link,
same device/inode/full stat before and after capture, at most 16 MiB each. The
record uses the exact captured descriptor bytes, then rechecks named-path
hashes. Inputs are rehashed after the child. On failure, the worker records a
failed raw attempt where possible and leaves final owned-process cleanup to
the actual runner; the outer failure receipt remains authoritative.

A concrete single-job plan is not present yet. It must externally pin the
worker/runtime/protocol/runner/Python, both actual build audit reports, exact
artifact preflight, ELF and all dynamic dependencies, decompressed fixture,
all other inputs, one child argv/environment, fixed profile, fresh output and
runner-evidence destinations. The raw worker binds the external artifact
preflight hash but does not itself certify generation or semantic identity.
The coordinator's preflight does not cover later helper/generator/ELF/fixture
artifacts. Their producers, actual audits, serial dispatcher and final complete
result audit remain required before running or interpreting the full pipeline.

Synthetic validation uses only Python dictionaries and temporary nonfixture
files. Tests block real process launches, signals, wait/pidfd operations, lock
acquisition, process-table reads and actual prerequisite auditor calls, replacing
them only with explicit fakes. No successful synthetic result authenticates a
runner receipt, native artifact or fixture result. `ready`, execution authority,
actual fixture authentication, proof acceptance and `full_port_complete` remain
false.
