# Source-only staging launch candidate

This candidate prepares the existing reviewed source-staging chain. It cannot
launch: ConAgua's completed terminal/audit anchors are absent, three system
executable hashes and three origin Git-config hashes remain unbound, and fresh
destination/resource review has not occurred. No canonical runtime plan is
written. No stage/preflight/default audit, clone, tool probe or prefix scan runs.

The proposed run ID is `helper-source-stage-v1`. Frozen contract paths determine
the separate run, evidence and plan locations under
`/workspace/.proof-native/native-followon-builds/v1`,
`native-helper-staging-jobs-v1`, and `native-helper-staging-plans-v1`.
Their current absence is deliberately unobserved. The real preflight and worker
must reject existing or unsafe paths before staging; no resume/cleanup is planned.

`native_helper_staging_plan_builder_v1.py` is a pure assembler. It does not
import the I/O-bearing staging contract, preflight, worker or auditor. Its one
semantic dependency is the pinned pure prerequisite protocol, which a caller
must load from hash-checked retained bytes. The source-anchor record captures
the contract-derived 18 metadata inputs and their exact hashes. The completed
ConLeche audit and terminal are pinned; the recorded Python descriptor comes
from that already completed terminal, without measuring a current executable.

`candidate()` returns the concrete incomplete proposal, null runtime plan/argv
fields and explicit missing bindings. `assemble()` rejects missing descriptors,
changed report bytes, wrong audit schemas/targets/warning status, wrong system
paths, origin config paths and noncanonical default receipt locations. Given
complete explicit descriptor/raw-buffer bindings, it can return canonical plan
bytes, their SHA256 and exact preflight/runner arguments in memory. That result
still sets execution/resource/launchable/proof/full-port flags false. Pure
summary checks do not authenticate files, executables, aliases, live source
trees or audit chains. The actual frozen runtime replays both default audits
before creating staging outputs and checks source/tool identities again.

The ordinary staging contract still requires the historical V1 auditor source
as one of its exact input files. That file is never selected for an audit.
The separately reviewed V2 auditor (`f2c1c481...`) is bound in the outer candidate
and later must receive its exact fifth `--auditor-sha256` argument. Adding it to
the old worker's exact input map would violate that unchanged contract. The
completed-stage receipt and V2 audit command remain unresolved until a real
staging attempt finishes; no placeholder receipt or successful audit is invented.

The proposed profile is exactly the existing `stage_policy`: 2 GiB summed
process-group RSS, 1,800 seconds, seven GiB reserve, 0.1-second sampling and the
unchanged shared proof lock. Admission therefore requires at least nine GiB
effective headroom; live reserve and group-RSS checks remain authoritative.
There is no `RLIMIT_AS`. This proposal covers source staging only: nine serial
local Git clone/checkout/origin commands for three repositories, with independent
Git storage and no project build-artifact reuse. The fixed source inventories
contain 1,585 + 2,458 + 212 files. Hashing and default-audit replay are additional
work inside the guarded worker. Two GiB/30 minutes is an unmeasured bounded
proposal for this source/acquisition and verification work, not a proven fit
or permission to raise limits after failure. Root must review the complete
ConAgua/default evidence and resource plan before any real attempt.

Nine isolated author tests block real filesystem/process/lock operations after
retained test setup. A clearly labeled synthetic ConAgua summary exercises only
the pure schema gate and is never written as an actual audit or runtime plan.
The tests compare output to the exact frozen contract's pure schema, input-map
and argv functions; no top-level staging contract or prerequisite replay runs.

The next binding steps belong to root: obtain the completed ConAgua audit and
terminal, supply exact system executable/origin-config hashes, review runtime
alias and freshness checks, freeze the exact serialized plan at its canonical
path, and review the proposed resources/command. Only then can the existing
preflight run. A successful source stage would still require the V2 audit and
would not authorize helper builds, capabilities, a registry, fixtures, native
compiler/ISA correspondence, or full-port completion.
